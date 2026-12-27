import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s38883 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 98967321215016) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 792710508083281932) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076773038304280644) (lf 8560226107782356140102) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 647199) (lf 3424615) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 5534689831825006821388) (lf 14027448519) (lf 14027448519)) (lf 61030211084331)) (node (node (lf 810733705035423890) (lf 12080701492) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 797232803100295312) (lf 1144030866067587130) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65427317907527) (lf 7969786154746709934100) (lf 65427317907527) (lf 65427317907527)) (lf 16175194321)) (node (node (lf 14698373279) (lf 8486511163792654336024) (lf 14698373279) (lf 14698373279)) (node (lf 4094124061) (lf 128656551526476) (lf 4094124061) (lf 4094124061)) (node (lf 6510321749) (lf 7969885240535582031904) (lf 6510321749) (lf 6510321749)) (lf 3162371))) (node (node (node (lf 1409359877) (lf 3424585) (lf 1409359877) (lf 1409359877)) (node (lf 125356406538402) (lf 128654135607336) (lf 125356406538402) (lf 125356406538402)) (node (lf 99135754527527676485877828) (lf 936845487771353136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 65427854647335)) (node (node (lf 2214731789) (lf 3375473) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238059478307651596) (lf 8265096207105371308084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843385361) (lf 7231799293808627335180) (lf 62127843385361) (lf 62127843385361)) (lf 7315742821)) (node (node (lf 100615985504407) (lf 1053958870097805396) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 1080976068271767624) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 7674566193072293806102) (lf 122609976631447) (lf 122609976631447)) (lf 811091)) (node (node (lf 88521223348365) (lf 8043555121041219354652) (lf 88521223348365) (lf 88521223348365)) (node (lf 860289795624386718) (lf 131955623329876) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025162911) (lf 7969885243834116915238) (lf 123710025162911) (lf 123710025162911)) (lf 3162383))) (node (node (node (lf 79790579942186610048679940) (lf 3490133) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 139649520042028) (lf 127005875298467) (lf 127005875298467)) (node (lf 128657491853515) (lf 1071975466825269336) (lf 128657491853515) (lf 128657491853515)) (lf 135805189808295)) (node (node (lf 14027071633) (lf 3391869) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 8634103146174271488052) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 7231916387398939181068) (lf 6107603027) (lf 6107603027)) (lf 132507192090855)) (node (node (lf 48929945346057) (lf 15436144742) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 1053965465221333064) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 7674701301061115166742) (lf 53332287348809) (lf 53332287348809)) (lf 7986798647)) (node (node (lf 12819095703) (lf 954848888547246108) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 8855464095949909688410) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 7969849220534656024624) (lf 53332689952801) (lf 53332689952801)) (lf 3490077))) (node (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879653543) (lf 8855464070661142249516) (lf 11879653543) (lf 11879653543)) (node (lf 936861435992506508) (lf 8560081958509419560968) (lf 936861435992506508) (lf 936861435992506508)) (lf 57731139051561)) (node (node (lf 46732801122323) (lf 810733703893778460) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703017) (lf 8265096208204882935862) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726246480931749908) (lf 6125039689778361270292) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9372026984762365821102)) (node (node (lf 119307817394325) (lf 1144008873553002520) (lf 119307817394325) (lf 119307817394325)) (node (lf 434217) (lf 117661435084876) (lf 434217) (lf 434217)) (node (lf 123159866687640) (lf 7305703374689027883040) (lf 123159866687640) (lf 123159866687640)) (lf 761917)) (node (node (lf 123705863938193) (lf 8855419025868775440412) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 8855491123045232099428) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040483) (lf 7674737351848366751806) (lf 6913040483) (lf 6913040483)) (lf 3391789)))) (node (node (node (node (lf 155659) (lf 3408193) (lf 155659) (lf 155659)) (node (lf 11611218083) (lf 102265856147496) (lf 11611218083) (lf 11611218083)) (node (lf 48933166964745) (lf 936831193717538838) (lf 48933166964745) (lf 48933166964745)) (node (lf 13134604257418583777348) (lf 8781623065464292442182) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 1302673) (lf 3309929) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 963869282075738164) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 6493920523659648335884) (lf 14966972619) (lf 14966972619)) (lf 109412288176133265261609002)) (node (node (lf 954862087519273109) (lf 116557292929096) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1080961229026295952) (lf 119859250413626) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151126) (lf 8781532965983954173972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16175145137)) (node (node (lf 119859250970780) (lf 8855464059666025971736) (lf 119859250970780) (lf 119859250970780)) (node (lf 4094074925) (lf 117661971955796) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 8191291205416773091360) (lf 6241820701) (lf 6241820701)) (lf 3318163))) (node (node (node (lf 73735) (lf 3391821) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 7527082324569524437036) (lf 56627600613411) (lf 56627600613411)) (node (lf 50033081294923) (lf 1044931878425788464) (lf 50033081294923) (lf 50033081294923)) (lf 131407277777123)) (node (node (lf 5435957257) (lf 3482023) (lf 5435957257) (lf 5435957257)) (node (lf 11611234445) (lf 1144030865664933940) (lf 11611234445) (lf 11611234445)) (node (lf 123709085573325) (lf 8781325796003048243212) (lf 123709085573325) (lf 123709085573325)) (lf 7584194637)) (node (node (lf 6715326495144419672198) (lf 14362402902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187605) (lf 1008922871206674504) (lf 3557187605) (lf 3557187605)) (node (lf 135804653068439) (lf 8560036930209727168534) (lf 135804653068439) (lf 135804653068439)) (lf 2023651)) (node (node (lf 4228128799) (lf 7822230220953321111580) (lf 4228128799) (lf 4228128799)) (node (lf 1144019320927797406) (lf 125358687682646) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612319) (lf 7969786166841337839658) (lf 140202699612319) (lf 140202699612319)) (lf 3293455))) (node (node (node (lf 79791760605869320014209030) (lf 3424599) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 8633995055385167888428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 7969660047360073564168) (lf 44535388921869) (lf 44535388921869)) (lf 9076843046387410583718)) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 126455917625396) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 8781442889593360089100) (lf 14295916691) (lf 14295916691)) (lf 132507192058063)) (node (node (lf 5972893717) (lf 16107044871) (lf 5972893717) (lf 5972893717)) (node (lf 135802505322663) (lf 139653278367816) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332377) (lf 7674728322658879438870) (lf 53332287332377) (lf 53332287332377)) (lf 17114783927)) (node (node (lf 53328528793629) (lf 10469572636) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530505183301) (lf 128657491050586) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600452128) (lf 7674728336952530599984) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277089))) (node (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104984289447) (lf 128654404042796) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 8560172030501967134728) (lf 1695823) (lf 1695823)) (lf 13282128667113555558440)) (node (node (lf 46732801187861) (lf 1026906486007955484) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703085) (lf 119858981978166) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 7674566191972782178324) (lf 117112149942421) (lf 117112149942421)) (lf 62129856946257)) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1531963) (lf 119860458373196) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185298) (lf 7231979448788838760480) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 17114718431)) (node (node (lf 1008894837821505680) (lf 8634085118581622439964) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821732469624815622) (lf 128658296356966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913024035) (lf 7969885260326791331908) (lf 6913024035) (lf 6913024035)) (lf 3522861)))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 15369347235) (lf 8265096200508301541416) (lf 15369347235) (lf 15369347235)) (node (lf 44535120437257) (lf 972865488294707232) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 8560262142076933308496) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 3441003) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 7822338320538517733428) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040845519) (lf 7453151215494289850380) (lf 16040845519) (lf 16040845519)) (lf 131407411962027)) (node (node (lf 47832447000599) (lf 131948912115719) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 7969930269934786052116) (lf 119311441748119) (lf 119311441748119)) (lf 974965)) (node (node (lf 18143888187405) (lf 128653061865496) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341815) (lf 1144034166347350100) (lf 4228341815) (lf 4228341815)) (node (lf 53332690001999) (lf 8781623044573571514400) (lf 53332690001999) (lf 53332690001999)) (lf 3178761))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 8855247897879028072492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385855918090) (lf 972885279906660420) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131407277777095)) (node (node (lf 9731940489) (lf 3473779) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 8634058110177997701172) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670284) (lf 7305631306099873546252) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7315497005)) (node (node (lf 1253401) (lf 1053965467167572064) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 14227767368) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 7010555464011580047382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1859763)) (node (node (lf 6375858207) (lf 1144013271868014620) (lf 6375858207) (lf 6375858207)) (node (lf 4228259873) (lf 1144042962574721110) (lf 4228259873) (lf 4228259873)) (node (lf 8265145767599913156766) (lf 7674755355251759988778) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227927))) (node (node (node (lf 92368641532038) (lf 3391835) (lf 92368641532038) (lf 92368641532038)) (node (lf 57727649128487) (lf 8634031084182186917932) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947084) (lf 8559964864919107715080) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129454243941)) (node (node (lf 14161191059) (lf 702645113813434392) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 131953475846196) (lf 16040452267) (lf 16040452267)) (node (lf 981902380739747986) (lf 7674737324360576057356) (lf 981902380739747986) (lf 981902380739747986)) (lf 131407411994799)) (node (node (lf 5972893705) (lf 6862891440528599253016) (lf 5972893705) (lf 5972893705)) (node (lf 1107989974220161174) (lf 139653681070152) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691792317210438467608) (lf 7674755344256643710998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1144050110474928310)) (node (node (lf 6509830173) (lf 112160655638556) (lf 6509830173) (lf 6509830173)) (node (lf 97926681079912863791333380) (lf 125359358771296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179297) (lf 8781541988576371720240) (lf 123710025179297) (lf 123710025179297)) (lf 3260711))) (node (node (node (lf 112161729937549) (lf 3375461) (lf 112161729937549) (lf 112161729937549)) (node (lf 15637749897) (lf 17047060524) (lf 15637749897) (lf 15637749897)) (node (lf 7449747535) (lf 8560181037701221892104) (lf 7449747535) (lf 7449747535)) (lf 132506789404841)) (node (node (lf 117108257235091) (lf 963864887317676076) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494582086001678942224) (lf 126456051843126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 972894631594852500) (lf 8781370836397368541204) (lf 972894631594852500) (lf 972894631594852500)) (lf 62129454063665)) (node (node (lf 972865490711117960) (lf 139648177864728) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11585104751533025091626) (lf 8634085144969901506636) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14967070931) (lf 8191210140623480274976) (lf 14967070931) (lf 14967070931)) (lf 140204310388927)) (node (node (lf 2886000675) (lf 125354795368476) (lf 2886000675) (lf 2886000675)) (node (lf 117661570228358) (lf 1144046262451830890) (lf 117661570228358) (lf 117661570228358)) (node (lf 15772475619) (lf 8191291225207982391364) (lf 15772475619) (lf 15772475619)) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1335431) (lf 1335431)) (node (lf 15369412777) (lf 123156577386536) (lf 15369412777) (lf 15369412777)) (node (lf 57730333810761) (lf 891806192560029738) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273252903) (lf 8781695128555888640080) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 3260783) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 8855355988668131672116) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 8559955859918876213260) (lf 53331750395977) (lf 53331750395977)) (lf 130857656139946)) (node (node (lf 84023517546408279848181766) (lf 17046757448) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170915) (lf 17047175226) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 8781650059574266019860) (lf 135804250415303) (lf 135804250415303)) (lf 974947)) (node (node (lf 85837127663781805736230924) (lf 92369446043676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140200551866551) (lf 1144039663905570900) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195735) (lf 7231979452087373643814) (lf 123710025195735) (lf 123710025195735)) (lf 3326217))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 102266124582956) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314784459) (lf 972891876573773904) (lf 129207314784459) (lf 129207314784459)) (lf 131407143526567)) (node (node (lf 10805715081) (lf 3449251) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 8855446060660679245876) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 8781370831999322030092) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 110620845065368920025317422)) (node (node (lf 18143619768329) (lf 1080989263955099748) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691307031) (lf 139652338729032) (lf 3691307031) (lf 3691307031)) (node (lf 1777753) (lf 7969786155846221561878) (lf 1777753) (lf 1777753)) (lf 958549)) (node (node (lf 14966595743) (lf 8043618171436002656284) (lf 14966595743) (lf 14966595743)) (node (lf 401441) (lf 8634085152666482901082) (lf 401441) (lf 401441)) (node (lf 9371950412022486253726) (lf 8781587021274110623786) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3375389))) (node (node (node (lf 614411) (lf 3539291) (lf 614411) (lf 614411)) (node (lf 3288670217) (lf 119858310889516) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 7010510420318724866056) (lf 114912724082829) (lf 114912724082829)) (lf 62129454243881)) (node (node (lf 1466515) (lf 954846692946640920) (lf 1466515) (lf 1466515)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995510293) (lf 8191291194421656813580) (lf 51132995510293) (lf 51132995510293)) (lf 140203773452463)) (node (node (lf 88520954929289) (lf 85772107743256) (lf 88520954929289) (lf 88520954929289)) (node (lf 450613) (lf 8265096220299510841420) (lf 450613) (lf 450613)) (node (lf 123709622493337) (lf 7674611234566125731872) (lf 123709622493337) (lf 123709622493337)) (lf 1007725)) (node (node (lf 88521357631641) (lf 8265105201110486532124) (lf 88521357631641) (lf 88521357631641)) (node (lf 15302492357) (lf 131956428636256) (lf 15302492357) (lf 15302492357)) (node (lf 15101272225) (lf 8560262124484747264048) (lf 15101272225) (lf 15101272225)) (lf 3195179))) (node (node (node (lf 385041) (lf 3506533) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 8264979113515059462196) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 8560262102494514708488) (lf 6375989319) (lf 6375989319)) (lf 128108541542568)) (node (node (lf 99516339658901) (lf 981883683873701940) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390276241) (lf 17047142454) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232775721031) (lf 7010555462912068419604) (lf 52232775721031) (lf 52232775721031)) (lf 13577312604388730732592)) (node (node (lf 14698127507) (lf 117657945423896) (lf 14698127507) (lf 14698127507)) (node (lf 104466155454634) (lf 8855464088253328293964) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321755) (lf 7969876233336327274528) (lf 6510321755) (lf 6510321755)) (lf 2089201)) (node (node (lf 1400995) (lf 131951865233436) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 666609718516678668) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 8560262135479863541828) (lf 1876069) (lf 1876069)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 100066832859176) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 792710508485935116) (lf 57729796874311) (lf 57729796874311)) (node (lf 13134604257418583777378) (lf 8781587036667273412678) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 1144016572013559860) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 5903624713299868942348) (lf 14966989007) (lf 14966989007)) (lf 61030076801099)) (node (node (lf 954848893111279762) (lf 100064618414134) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1080961229026328744) (lf 117660227125306) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232641372183) (lf 8781442893991406600212) (lf 52232641372183) (lf 52232641372183)) (lf 16175194289)) (node (node (lf 14698373267) (lf 123155503644696) (lf 14698373267) (lf 14698373267)) (node (lf 499765) (lf 1144042961903632460) (lf 499765) (lf 499765)) (node (lf 6510321741) (lf 8191246169420499304480) (lf 6510321741) (lf 6510321741)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3490121) (lf 4630585349) (lf 4630585349)) (node (lf 125356406571170) (lf 131952670539816) (lf 125356406571170) (lf 125356406571170)) (node (lf 99135754527527676485877768) (lf 972874284387729456) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 108203214782563847118798918)) (node (node (lf 5435957261) (lf 3408241) (lf 5435957261) (lf 5435957261)) (node (lf 11068532865973856059404) (lf 8412670159695316156468) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 101553310987325458780586000) (lf 7305586270103599759372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7315742797)) (node (node (lf 118209782161559) (lf 14228185172) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824099) (lf 13690830920) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 7969714098252183502870) (lf 118211661586583) (lf 118211661586583)) (lf 811059)) (node (node (lf 87971467526284) (lf 8855211860285916020764) (lf 87971467526284) (lf 87971467526284)) (node (lf 1144019321196298414) (lf 17047388244) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 122610245099727) (lf 8560262118987189125158) (lf 122610245099727) (lf 122610245099727)) (lf 3211535))) (node (node (node (lf 79791760533807327459983364) (lf 3539285) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 8043699245025388494892) (lf 127005875364007) (lf 127005875364007)) (node (lf 128657491869899) (lf 5460866824533992112136) (lf 128657491869899) (lf 128657491869899)) (lf 9076870068535266394310)) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 8855464075059188760628) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 7305703363693911605260) (lf 6107619411) (lf 6107619411)) (lf 140203907735787)) (node (node (lf 5972893719) (lf 15435874315) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841239) (lf 15033172040) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348761) (lf 8560145016600784257046) (lf 53332287348761) (lf 53332287348761)) (lf 7986667575)) (node (node (lf 14966579351) (lf 981870486714122268) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 125358956118106) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 8191210149419573297200) (lf 53332287299617) (lf 53332287299617)) (lf 3522845))) (node (node (node (lf 81000834017446539126980612) (lf 3342687) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11342766217) (lf 125355869110316) (lf 11342766217) (lf 11342766217)) (node (lf 114362968260748) (lf 7305793433487435923464) (lf 114362968260748) (lf 114362968260748)) (lf 62129453998121)) (node (node (lf 29139004497941) (lf 85770967253020) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055115281) (lf 116560447045686) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400518164) (lf 6272613642368306118676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9372026984762097385646)) (node (node (lf 119307280490633) (lf 810731500642664472) (lf 119307280490633) (lf 119307280490633)) (node (lf 434201) (lf 8265123241897275113548) (lf 434201) (lf 434201)) (node (lf 123159866671256) (lf 7969786161343779700768) (lf 123159866671256) (lf 123159866671256)) (lf 14020074998952721350716)) (node (node (lf 123705863905425) (lf 119857237147676) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630687883331) (lf 128658162139236) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181475939) (lf 7969885257028256448574) (lf 7181475939) (lf 7181475939)) (lf 3440941)))) (node (node (node (node (lf 286731) (lf 3440961) (lf 286731) (lf 286731)) (node (lf 12148088995) (lf 963862685005971496) (lf 12148088995) (lf 12148088995)) (node (lf 57729259986953) (lf 972859990736568342) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369789637) (lf 8560289158177139441734) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433745) (lf 3342697) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 1008905279020531764) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 7010429357724455305228) (lf 16040714443) (lf 16040714443)) (lf 109412288176133265261412394)) (node (node (lf 1237015) (lf 117656804573256) (lf 1237015) (lf 1237015)) (node (lf 1080961228892078224) (lf 1144034164602519610) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511405016791359471638) (lf 7674737328758622568468) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 132506789224625)) (node (node (lf 119859250954386) (lf 125354526933016) (lf 119859250954386) (lf 119859250954386)) (node (lf 4094074909) (lf 8265123246295321624660) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 8781587015776552484896) (lf 6241755165) (lf 6241755165)) (lf 3350935))) (node (node (node (lf 188423) (lf 3457357) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 8043591158634331406380) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829174317131) (lf 1044931878828441648) (lf 58829174317131) (lf 58829174317131)) (lf 128108608643271)) (node (node (lf 3288604689) (lf 3506545) (lf 3288604689) (lf 3288604689)) (node (lf 11879686285) (lf 117659824472116) (lf 11879686285) (lf 11879686285)) (node (lf 132505178595533) (lf 6272613637970259607564) (lf 132505178595533) (lf 132505178595533)) (lf 7584194605)) (node (node (lf 7895918115861830975622) (lf 139652338728971) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363716799950764785684) (lf 1026937269984591944) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116066455) (lf 6494019608349008805910) (lf 135804116066455) (lf 135804116066455)) (lf 2023635)) (node (node (lf 6375612447) (lf 8264952078723155656732) (lf 6375612447) (lf 6375612447)) (node (lf 9371806279240076607646) (lf 1144039664039788630) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202699579599) (lf 7674728333653995716650) (lf 140202699579599) (lf 140202699579599)) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 3490135) (lf 92919001391241) (lf 92919001391241)) (node (lf 1384489) (lf 8855355984270085161004) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 5903633718300100444168) (lf 42336231399437) (lf 42336231399437)) (lf 9076870068535266164902)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 8855491096656953032756) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 7305793435686459179020) (lf 14698602707) (lf 14698602707)) (lf 132507192058031)) (node (node (lf 2214797321) (lf 16107233392) (lf 2214797321) (lf 2214797321)) (node (lf 135802505322647) (lf 1080990361923141704) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 8560172038198548529174) (lf 48933972287513) (lf 48933972287513)) (lf 16577781975)) (node (node (lf 2214830105) (lf 7822338307344378200092) (lf 2214830105) (lf 2214830105)) (node (lf 55531042054213) (lf 1144042962843156570) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944727638820388896) (lf 7969876242132420296752) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162407))) (node (node (node (lf 112711552966797) (lf 3473761) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104447402121) (lf 1144042959756148780) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465227) (lf 7674737322161552801800) (lf 5436465227) (lf 5436465227)) (lf 13282160193960348811304)) (node (node (lf 46732801122309) (lf 1053928083772227612) (lf 46732801122309) (lf 46732801122309)) (node (lf 62125695672337) (lf 8634085132875273601078) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 7969714097152671875092) (lf 119311307415701) (lf 119311307415701)) (lf 62129856913489)) (node (node (lf 972865490711134356) (lf 1008889885857742872) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576115755) (lf 1144034165810479180) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844770185290) (lf 7305766425083811184672) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 17114718399)) (node (node (lf 1008894837821472912) (lf 123155772080156) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217821735768226848774) (lf 131956831289446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023779) (lf 8560181070686570725444) (lf 15504023779) (lf 15504023779)) (lf 3178801)))) (node (node (node (node (lf 548899) (lf 3162439) (lf 548899) (lf 548899)) (node (lf 15369412771) (lf 116559507521576) (lf 15369412771) (lf 15369412771)) (node (lf 57730333745221) (lf 972865488697360416) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616163) (lf 8781623070961850581072) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1695879) (lf 3457387) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 8043699249423435006004) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8781650092566125297862) (lf 7674512144379207122956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 131407411765419)) (node (node (lf 84022336846697872777953286) (lf 589831) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 8191291198819703324692) (lf 122610110881991) (lf 122610110881991)) (lf 958563)) (node (node (lf 10478164998020239958036) (lf 1144042958413971480) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11732412989545260630046) (lf 123159530176596) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690001951) (lf 8781695102167609573408) (lf 53332690001951) (lf 53332690001951)) (lf 3227913))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 98967589650476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 1044942873944719428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407277777063)) (node (node (lf 10805715085) (lf 3506547) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 7674566187574735667212) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1957999)) (node (node (lf 18143619768341) (lf 15033491552) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405351) (lf 139652204494920) (lf 3691405351) (lf 3691405351)) (node (lf 9076770979996205891734) (lf 7231916392896497319958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1728691)) (node (node (lf 1319071) (lf 100066027552796) (lf 1319071) (lf 1319071)) (node (lf 499761) (lf 131955757547606) (lf 499761) (lf 499761)) (node (lf 9371954918371161194654) (lf 7969930282029413957674) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3277079))) (node (node (node (lf 92369178402950) (lf 3440987) (lf 92369178402950) (lf 92369178402950)) (node (lf 2751782921) (lf 116559775957036) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939107644646129676) (lf 7969714090555602108424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 57731273498697)) (node (node (lf 1237139) (lf 756688309341978648) (lf 1237139) (lf 1237139)) (node (lf 12819226791) (lf 1144046258827952180) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 7969885229540465754124) (lf 1744981) (lf 1744981)) (lf 140203773485263)) (node (node (lf 88520954929301) (lf 702645109585575960) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107986125593821334) (lf 16107044936) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509781) (lf 8191291199919214952470) (lf 123709622509781) (lf 123709622509781)) (lf 1007723)) (node (node (lf 6509830169) (lf 8043735265026314502172) (lf 6509830169) (lf 6509830169)) (node (lf 125908377247941) (lf 1144039664710877280) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025113761) (lf 7969930285327948841008) (lf 123710025113761) (lf 123710025113761)) (lf 3309863))) (node (node (node (lf 918828892453732493) (lf 3391845) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128104984289417) (lf 100067638165556) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302214727) (lf 7969930263337716285448) (lf 5302214727) (lf 5302214727)) (lf 132506789388457)) (node (node (lf 99516339626131) (lf 11543830572) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318524526761) (lf 128655075131446) (lf 97318524526761) (lf 97318524526761)) (node (lf 117112082825364) (lf 6494019607249497178132) (lf 117112082825364) (lf 117112082825364)) (lf 13577312605488510992464)) (node (node (lf 10671595667) (lf 112160387203096) (lf 10671595667) (lf 10671595667)) (node (lf 11585104750433446281258) (lf 123158993305676) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14967070923) (lf 8781505950983259668512) (lf 14967070923) (lf 14967070923)) (lf 140204310257855)) (node (node (lf 3422871587) (lf 1144039660147474460) (lf 3422871587) (lf 3422871587)) (node (lf 126457663250566) (lf 17047568490) (lf 126457663250566) (lf 126457663250566)) (node (lf 15504007331) (lf 8560226106682844512324) (lf 15504007331) (lf 15504007331)) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 15369412781) (lf 8486529186987256873000) (lf 15369412781) (lf 15369412781)) (node (lf 48933703852041) (lf 1071950177655177258) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808365607) (lf 8781695132953935151192) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 33538393350187) (lf 112162266251316) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843418185) (lf 8781316788803793485836) (lf 62127843418185) (lf 62127843418185)) (lf 130857655943338)) (node (node (lf 84023517546408279781031942) (lf 13691314252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 954875276826345544) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 6493974572352735019030) (lf 119311441649815) (lf 119311441649815)) (lf 1007715)) (node (node (lf 10805813397) (lf 6641602571436743295004) (lf 10805813397) (lf 10805813397)) (node (lf 140200551866543) (lf 126458065109076) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195727) (lf 7305766428382346068006) (lf 123710025195727) (lf 123710025195727)) (lf 3178765))) (node (node (node (lf 22541666164741) (lf 3391829) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005338443943) (lf 1026915279751938092) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 972891876976427088) (lf 129207314800843) (lf 129207314800843)) (lf 127008828350631)) (node (node (lf 11879456905) (lf 3187075) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898653840) (lf 6494019602851450667020) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 13503521126143666798638)) (node (node (lf 2214797335) (lf 15301640199) (lf 2214797335) (lf 2214797335)) (node (lf 34638307680279) (lf 1008926169741606984) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348821) (lf 8781442895090918227990) (lf 53332287348821) (lf 53332287348821)) (lf 958517)) (node (node (lf 1302679) (lf 8264979100320919928860) (lf 1302679) (lf 1302679)) (node (lf 1441185969645944864) (lf 123159932829786) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1843297) (lf 8781623050071129653290) (lf 1843297) (lf 1843297)) (lf 3391773))) (node (node (node (lf 1155085) (lf 3162463) (lf 1155085) (lf 1155085)) (node (lf 7046832169) (lf 8634085127377715462188) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 8560036922513145774088) (lf 112713566560397) (lf 112713566560397)) (lf 57731273269289)) (node (node (lf 1728659) (lf 963853892201398296) (lf 1728659) (lf 1728659)) (node (lf 1450033) (lf 963870381587365942) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 8781587004781436207116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372026984762366017742)) (node (node (lf 119307817394327) (lf 1144000077459849240) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691421721) (lf 8855392030659290234956) (lf 3691421721) (lf 3691421721)) (node (lf 123159866687700) (lf 8781415878990712094752) (lf 123159866687700) (lf 123159866687700)) (lf 1007677)) (node (node (lf 123705863954589) (lf 117658213859356) (lf 123705863954589) (lf 123705863954589)) (node (lf 15302557893) (lf 17047486560) (lf 15302557893) (lf 15302557893)) (node (lf 15101206689) (lf 8781623053369664536624) (lf 15101206689) (lf 15101206689)) (lf 3309867))) (node (node (node (lf 647185) (lf 3539301) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 8412553066105004310580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 8781623031379431981064) (lf 7449731143) (lf 7449731143)) (lf 131957033582760)) (node (node (lf 117108525703317) (lf 1008905281637974068) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833321) (lf 12482838586) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775720983) (lf 7231916391796985692180) (lf 52232775720983) (lf 52232775720983)) (lf 16175194345)) (node (node (lf 14698373277) (lf 1144031963297529880) (lf 14698373277) (lf 14698373277)) (node (lf 499771) (lf 125358016593996) (lf 499771) (lf 499771)) (node (lf 6241869909) (lf 8191237162221244547104) (lf 6241869909) (lf 6241869909)) (lf 2089185)) (node (node (lf 1466531) (lf 17046929436) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 666609718919331852) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930430972003) (lf 8781623064364780814404) (lf 59930430972003) (lf 59930430972003)) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 8264979106917989695528) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 891789700288266252) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604255219359170628) (lf 8191327255104513048646) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 81605370723245044590002182) (lf 3178857) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 918833285130944564) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 6124985642184786214924) (lf 16040730831) (lf 16040730831)) (lf 61030076604459)) (node (node (lf 954862087250813074) (lf 12214919222) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8855234388183685070992) (lf 8265123232001670463546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151174) (lf 7674701299961603538964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 132507191877809)) (node (node (lf 102265185861778) (lf 1144037460855750680) (lf 102265185861778) (lf 102265185861778)) (node (lf 499757) (lf 131955086458956) (lf 499757) (lf 499757)) (node (lf 6510321693) (lf 8781541979780278698016) (lf 6510321693) (lf 6510321693)) (lf 3195139))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 125356406571176) (lf 17047027752) (lf 125356406571176) (lf 125356406571176)) (node (lf 99135754527527676485861384) (lf 972874284790382640) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 108203214782563847118798886)) (node (node (lf 2214731785) (lf 3441009) (lf 2214731785) (lf 2214731785)) (node (lf 11068532865974057410572) (lf 8634031088580233429044) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 101553901283135817486237712) (lf 7453160222693544607756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7315742765)) (node (node (lf 118209782145171) (lf 1008923970718318603) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 139651667558472) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 8560009908611962896406) (lf 135804653068487) (lf 135804653068487)) (lf 679987)) (node (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 1144019321196298398) (lf 119861129461846) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202699612375) (lf 7010555475006696325162) (lf 140202699612375) (lf 140202699612375)) (lf 3244303))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 8265060173910305767468) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 5534689829625983565832) (lf 1679437) (lf 1679437)) (lf 9076870068535266394278)) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 7674638245168773726220) (lf 14430150867) (lf 14430150867)) (lf 132507192090831)) (node (node (lf 2214797333) (lf 1080992562489983082) (lf 2214797333) (lf 2214797333)) (node (lf 100617327796375) (lf 1080989262411497544) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 7305793441184017317910) (lf 48934106505241) (lf 48934106505241)) (lf 17114783975)) (node (node (lf 14966841503) (lf 1008892084880998428) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 1144039664308224090) (lf 46734412128323) (lf 46734412128323)) (node (lf 12986944728738600517712) (lf 8781505959779352690736) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178785))) (node (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637749927) (lf 126455380754476) (lf 15637749927) (lf 15637749927)) (node (lf 112713499443340) (lf 7674728314962298044424) (lf 112713499443340) (lf 112713499443340)) (lf 13282160193960349040712)) (node (node (lf 46731190542357) (lf 954848891969896476) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672361) (lf 8265105215404137693238) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 7231844334202947633172) (lf 119311307530437) (lf 119311307530437)) (lf 9372022478413690945710)) (node (node (lf 119307817394313) (lf 98966247473176) (lf 119307817394313) (lf 119307817394313)) (node (lf 335897) (lf 8486484170782192386124) (lf 335897) (lf 335897)) (node (lf 1794139) (lf 8191147090228696973344) (lf 1794139) (lf 1794139)) (lf 17114783983)) (node (node (lf 725166411895472272) (lf 8412724189696705167388) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98530627489893313900199942) (lf 131956697071716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 8560181067388035842110) (lf 7181492323) (lf 7181492323)) (lf 3457325)))) (node (node (node (node (lf 548875) (lf 3522881) (lf 548875) (lf 548875)) (node (lf 15369314467) (lf 11274879016) (lf 15369314467) (lf 15369314467)) (node (lf 48933703852101) (lf 792721503199559712) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 8781695123058330501190) (lf 15638241477) (lf 15638241477))) (node (node (lf 1695889) (lf 3359083) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 1053941275965325364) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 7231790286609372577804) (lf 14966972615) (lf 14966972615)) (lf 109412288167125515646877738)) (node (node (lf 30238650343447) (lf 123151745351687) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 7969885233938512265236) (lf 122610110882003) (lf 122610110882003)) (lf 16174948529)) (node (node (lf 119859250970770) (lf 126454038577176) (lf 119859250970770) (lf 119859250970770)) (node (lf 4094009373) (lf 8634058127770183745620) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 8191327234213792120864) (lf 1826911) (lf 1826911)) (lf 3482023))) (node (node (node (lf 319495) (lf 3490125) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 8264952087519248678956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 972881981371777086) (lf 58829979623499) (lf 58829979623499)) (lf 128108608643239)) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 96768634470540) (lf 8265123228703135580212) (lf 96768634470540) (lf 96768634470540)) (node (lf 123709085556881) (lf 6493974566855176880140) (lf 123709085556881) (lf 123709085556881)) (lf 7315693645)) (node (node (lf 7896026202252887867526) (lf 14630838362) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170901) (lf 1035944469373550664) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061571270) (lf 7674611229068567592982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023603)) (node (node (lf 4228112407) (lf 8633886960198017777692) (lf 4228112407) (lf 4228112407)) (node (lf 516145) (lf 126458199326806) (lf 516145) (lf 516145)) (node (lf 140202699579551) (lf 7674737340853250474026) (lf 140202699579551) (lf 140202699579551)) (lf 3162391))) (node (node (node (lf 756688309946753158) (lf 3277145) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288670247) (lf 112161729380396) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 7010438362724686807048) (lf 44535388872717) (lf 44535388872717)) (lf 9076870067985174806694)) (node (node (lf 1220755) (lf 3383707) (lf 1220755) (lf 1220755)) (node (lf 11745452199) (lf 128654940913716) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 7969876222341210996748) (lf 14430134419) (lf 14430134419)) (lf 140203773485287)) (node (node (lf 48930482233353) (lf 16107044875) (lf 48930482233353) (lf 48930482233353)) (node (lf 855784546461073558) (lf 15435874376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287234073) (lf 8781532967083465801750) (lf 53332287234073) (lf 53332287234073)) (lf 16577781943)) (node (node (lf 53328528777241) (lf 8265060165114212745244) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 131956025983066) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 7674737344151785357360) (lf 123710025179345) (lf 123710025179345)) (lf 3211559))) (node (node (node (lf 94568470151309) (lf 3490145) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879653513) (lf 131952938975276) (lf 11879653513) (lf 11879653513)) (node (lf 5436465223) (lf 7969885227341442498568) (lf 5436465223) (lf 5436465223)) (lf 132506789404901)) (node (node (lf 86321931657363) (lf 10470088732) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703081) (lf 123157516910646) (lf 7583703081) (lf 7583703081)) (node (lf 118761551708356) (lf 8191075026037589147668) (lf 118761551708356) (lf 118761551708356)) (lf 62129856913457)) (node (node (lf 972861642219094152) (lf 1080947480969412632) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558541550665770) (lf 8412724216084984234060) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388745191374922) (lf 7674701306558673305632) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 17114587327)) (node (node (lf 1008894837687255184) (lf 1144037461124186140) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 98531217821735768159698950) (lf 17047535718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772459235) (lf 8781541999571487998020) (lf 15772459235) (lf 15772459235)) (lf 3375413)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121769) (lf 117659019165736) (lf 12148121769) (lf 12148121769)) (node (lf 48933166948361) (lf 1044923082332766240) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616135) (lf 8560289163674697580624) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433759) (lf 3162479) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 8265060178308352278580) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1712209) (lf 7969660049559096819724) (lf 1712209) (lf 1712209)) (lf 129207851638955)) (node (node (lf 84023517438318590189256710) (lf 1105992) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 128655343566906) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 8781587009179482718228) (lf 135804653084887) (lf 135804653084887)) (lf 958547)) (node (node (lf 10478164998020239958028) (lf 131951596797976) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 105015911309487) (lf 8486529211176512684116) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913153249393488019486) (lf 7674611237864660615206) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260681))) (node (node (node (lf 1368199) (lf 3293521) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1144013272941756460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 936857581996605510) (lf 120410416455883) (lf 120410416455883)) (lf 135805324288199)) (node (node (lf 11879456909) (lf 3539315) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 8412724202890844700724) (lf 4228259887) (lf 4228259887)) (node (lf 1080978823360118928) (lf 7969714092754625363980) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 62129856929895)) (node (node (lf 1677910037) (lf 1035953267681312868) (lf 1677910037) (lf 1677910037)) (node (lf 4228309031) (lf 1008923970718318664) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061472918) (lf 7305703369191469744150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135255098540210)) (node (node (lf 10805829783) (lf 837755297430192156) (lf 10805829783) (lf 10805829783)) (node (lf 499745) (lf 17047404630) (lf 499745) (lf 499745)) (node (lf 9371954918371161129118) (lf 8191291210914331230250) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293463))) (node (node (node (lf 106507) (lf 3473755) (lf 106507) (lf 106507)) (node (lf 7046766631) (lf 117659287601196) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114897932) (lf 8560009900915381501960) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 57731273498665)) (node (node (lf 12013723795) (lf 810731504870522904) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 17047126068) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 8560181039900245147660) (lf 46734814781461) (lf 46734814781461)) (lf 140203773485231)) (node (node (lf 84122774184073) (lf 8412417942723020161048) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220062870) (lf 2080840) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441764505) (lf 8781587010278994346006) (lf 119311441764505) (lf 119311441764505)) (lf 1007707)) (node (node (lf 6509830161) (lf 8265096193911231774748) (lf 6509830161) (lf 6509830161)) (node (lf 125358554316997) (lf 126458870415456) (lf 125358554316997) (lf 125358554316997)) (node (lf 15101272273) (lf 8560226095687728234544) (lf 15101272273) (lf 15101272273)) (lf 3326247))) (node (node (node (lf 112161730035853) (lf 3424613) (lf 112161730035853) (lf 112161730035853)) (node (lf 1044931881915957384) (lf 837768491569725492) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989323) (lf 8191291192222633558024) (lf 6375989323) (lf 6375989323)) (lf 131957033582820)) (node (node (lf 117108525670547) (lf 98965106786356) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849709) (lf 1144042960427237430) (lf 132503030849709) (lf 132503030849709)) (node (lf 118761551593620) (lf 7674611227969055965204) (lf 118761551593620) (lf 118761551593620)) (lf 13577312605488510992432)) (node (node (lf 12550660253) (lf 1144026465739309080) (lf 12550660253) (lf 12550660253)) (node (lf 12819325107) (lf 1144037464345411660) (lf 12819325107) (lf 12819325107)) (node (lf 14698569931) (lf 7305793446681575456800) (lf 14698569931) (lf 14698569931)) (lf 140203773386943)) (node (node (lf 6644097059) (lf 126454307012636) (lf 6644097059) (lf 6644097059)) (node (lf 126458200121478) (lf 17047617648) (lf 126458200121478) (lf 126458200121478)) (node (lf 15772442787) (lf 8781587035567761784900) (lf 15772442787) (lf 15772442787)) (lf 3277113)))) (node (node (node (node (lf 10872832134) (lf 3342663) (lf 10872832134) (lf 10872832134)) (node (lf 98967590600866) (lf 125355600674856) (lf 98967590600866) (lf 98967590600866)) (node (lf 57729796874249) (lf 855780694075883568) (lf 57729796874249) (lf 57729796874249)) (lf 56631493189671)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (node (lf 59926672416811) (lf 1144026467618357300) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192781) (lf 5903633720499123699724) (lf 62128917192781) (lf 62128917192781)) (lf 129207784521898)) (node (node (lf 100615582834835) (lf 1008922873824018516) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 981896874993221704) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 7231844335302459260950) (lf 135804250415255) (lf 135804250415255)) (lf 1007699)) (node (node (lf 10805813389) (lf 6862963500321660567580) (lf 10805813389) (lf 10805813389)) (node (lf 140200551833775) (lf 128657088397396) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025162959) (lf 7674701309857208188966) (lf 123710025162959) (lf 123710025162959)) (lf 3195149))) (node (node (node (lf 40133852209157) (lf 3424597) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875314855) (lf 1080958476085690412) (lf 127005875314855) (lf 127005875314855)) (node (lf 119860593524939) (lf 1044949471014486096) (lf 119860593524939) (lf 119860593524939)) (lf 135805726941351)) (node (node (lf 14026940553) (lf 3219847) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 1144037462734798900) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 8781415867995595816972) (lf 1728595) (lf 1728595)) (lf 13503521126143398363182)) (node (node (lf 48930482233367) (lf 15301927012) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 1080983764853276744) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 7231979443291280621590) (lf 48934106603593) (lf 48934106603593)) (lf 2023543)) (node (node (lf 1564831) (lf 102265050841116) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 1144037465284935770) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 7305766433879904206896) (lf 53332690018385) (lf 53332690018385)) (lf 3440925))) (node (node (node (lf 42334217805837) (lf 3211615) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128457) (lf 123156845821996) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724033677) (lf 7674611221371986198536) (lf 114912724033677) (lf 114912724033677)) (lf 62129454227529)) (node (node (lf 1220629) (lf 10201653272) (lf 1220629) (lf 1220629)) (node (lf 3288719405) (lf 12214403126) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 5903633724897170210836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9372026984762366017710)) (node (node (lf 119307280507017) (lf 92369177608216) (lf 119307280507017) (lf 119307280507017)) (node (lf 450601) (lf 116561923440716) (lf 450601) (lf 450601)) (node (lf 1008925627905638552) (lf 7010555469509138186272) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 893021)) (node (node (lf 88521223381137) (lf 8265123215508996046876) (lf 88521223381137) (lf 88521223381137)) (node (lf 125358554316997) (lf 126459138850916) (lf 125358554316997) (lf 125358554316997)) (node (lf 1013431976446263456) (lf 8781695110963702595632) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326251))) (node (node (node (lf 253963) (lf 3359079) (lf 253963) (lf 253963)) (node (lf 90068884532267569981440010) (lf 8633913994989921583156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 8560289124092278980616) (lf 7449862223) (lf 7449862223)) (lf 131957033566376)) (node (node (lf 117110136316053) (lf 1026919680147488820) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833297) (lf 112162668904506) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 7305703368091958116372) (lf 48934106488855) (lf 48934106488855)) (lf 132507192074449)) (node (node (lf 12550660243) (lf 119856968712216) (lf 12550660243) (lf 12550660243)) (node (lf 4094124085) (lf 126457528238156) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 8781532972581023940640) (lf 6241869901) (lf 6241869901)) (lf 1974497)) (node (node (lf 1859747) (lf 6641602578033813061672) (lf 1859747) (lf 1859747)) (node (lf 57729259987013) (lf 720652914045222924) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139264581) (lf 7969930297422576746566) (lf 57731139264581) (lf 57731139264581)) (lf 3473723))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 8633913988392851816488) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 936825696562053132) (lf 57730333745223) (lf 57730333745223)) (node (lf 13134604257418382426180) (lf 8560262136579375169606) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1187975) (lf 3228009) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 954862082686779444) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 6272559594774731063308) (lf 13893198023) (lf 13893198023)) (lf 109412288176133265261609034)) (node (node (lf 954862087519248530) (lf 12483354682) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1080961229026328720) (lf 8634058113476532584506) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103366625961301253300994070) (lf 7305793440084505690132) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16175145169)) (node (node (lf 119857371906194) (lf 8634103130781108699160) (lf 119857371906194) (lf 119857371906194)) (node (lf 499741) (lf 17047322700) (lf 499741) (lf 499741)) (node (lf 6241820749) (lf 7969930276531855818784) (lf 6241820749) (lf 6241820749)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 6862999537914772619308) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 999895882152001584) (lf 1663051) (lf 1663051)) (lf 108203214755541699262988326)) (node (node (lf 3288473609) (lf 3457393) (lf 3288473609) (lf 3288473609)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (node (lf 101553901350691461298454544) (lf 7674521151578461880332) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7584194661)) (node (node (lf 118209782210711) (lf 1080981567373705302) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 981901273039798344) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 8781370837496880168982) (lf 122609976533143) (lf 122609976533143)) (lf 111830139851395718072385586)) (node (node (lf 2214846487) (lf 810733699665920028) (lf 2214846487) (lf 2214846487)) (node (lf 1144019321196232862) (lf 123159664394326) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612367) (lf 7674638261661448142890) (lf 140202699612367) (lf 140202699612367)) (lf 3260687))) (node (node (node (lf 79791760605869319544422404) (lf 3408215) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 8412634126500250615852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921925) (lf 5903624711100845686792) (lf 44535388921925) (lf 44535388921925)) (lf 8781695141208057757862)) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 1144039661758087220) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 7969786150348663422988) (lf 14698586323) (lf 14698586323)) (lf 132507192090799)) (node (node (lf 1677893641) (lf 15704580202) (lf 1677893641) (lf 1677893641)) (node (lf 105015642742935) (lf 15301640264) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 7453367393773962166294) (lf 53332287332425) (lf 53332287332425)) (lf 17114783959)) (node (node (lf 1318945) (lf 1026906483658915868) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 126458467762266) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517664) (lf 7305793455477668479024) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211553))) (node (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824393) (lf 8855491092258906521644) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968211596) (lf 7969876220142187741192) (lf 114362968211596) (lf 114362968211596)) (lf 108807456308923179341512744)) (node (node (lf 46732801155093) (lf 1008892087498440732) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288702993) (lf 117659958689846) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530389) (lf 7305631310497920057364) (lf 119311307530389) (lf 119311307530389)) (lf 1974385)) (node (node (lf 720660063086346376) (lf 100065759117336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1405152774043533336) (lf 8855419052257054507084) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 104576584825608357357961290) (lf 8781442900588476366880) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17114783935)) (node (node (lf 1008894837821505688) (lf 8486511165991677591580) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 98531217785703672605851654) (lf 17047519332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024067) (lf 7674737355146901635140) (lf 6913024067) (lf 6913024067)) (lf 3506477)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 12148121763) (lf 112161460944936) (lf 12148121763) (lf 12148121763)) (node (lf 57729796874309) (lf 936836691678330912) (lf 57729796874309) (lf 57729796874309)) (node (lf 127558718603460) (lf 8781587038866296668234) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1302663) (lf 3391851) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 12080185396) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714439) (lf 7305577262904345001996) (lf 16040714439) (lf 16040714439)) (lf 131407411962059)) (node (node (lf 47830836387863) (lf 126452897726536) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 8634103149472806371386) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 8781541973183208931348) (lf 119311441748167) (lf 119311441748167)) (lf 1085498367650955440)) (node (node (lf 1286173) (lf 8855491081263790243864) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 119860995244116) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 8560262115688654241824) (lf 53332690034775) (lf 53332690034775)) (lf 3383707))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 8633886968994110799916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 936856482887630916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 135805726957799)) (node (node (lf 5436219409) (lf 3424627) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 8412697181293080428596) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 7231844329804901122060) (lf 132505178579089) (lf 132505178579089)) (lf 7315693613)) (node (node (lf 7896026205551422750854) (lf 1026943869403299936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148162708) (lf 1080980466318344264) (lf 12148162708) (lf 12148162708)) (node (lf 8191327264458147414166) (lf 8781415873493153955862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1859795)) (node (node (lf 6375596055) (lf 98966515908636) (lf 6375596055) (lf 6375596055)) (node (lf 516129) (lf 128657222615126) (lf 516129) (lf 516129)) (node (lf 9371954918371161194702) (lf 7969885246033140170794) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211543))) (node (node (node (lf 83572548509830) (lf 3359067) (lf 83572548509830) (lf 83572548509830)) (node (lf 26940786663433) (lf 1144026467081486380) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947140) (lf 7969669054559328321544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1908841)) (node (node (lf 12013707411) (lf 9060286475) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 1144042960293019700) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 8781532961585907662860) (lf 14698569875) (lf 14698569875)) (lf 131407411994831)) (node (node (lf 5972959257) (lf 2080903) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974220161190) (lf 15704342600) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103971162662587912732344344) (lf 8781541974282720559126) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16577650871)) (node (node (lf 53328528777233) (lf 8855355975473992138780) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412128261) (lf 17047437402) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321433) (lf 7969885249331675054128) (lf 15101321433) (lf 15101321433)) (lf 3227943))) (node (node (node (lf 112160656195725) (lf 3514795) (lf 112160656195725) (lf 112160656195725)) (node (lf 15637815465) (lf 1144046258291081260) (lf 15637815465) (lf 15637815465)) (node (lf 6376005711) (lf 8191246156226359771144) (lf 6376005711) (lf 6376005711)) (lf 128108608659625)) (node (node (lf 99516071190675) (lf 11275395112) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695639569) (lf 125356540198966) (lf 62125695639569) (lf 62125695639569)) (node (lf 118761551708308) (lf 8560009907512451268628) (lf 118761551708308) (lf 118761551708308)) (lf 62129856716849)) (node (node (lf 972865490711134344) (lf 10201137176) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11585104751533025091634) (lf 8486511192379956658252) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122610245066955) (lf 7969849211738563002400) (lf 122610245066955) (lf 122610245066955)) (lf 140204310388959)) (node (node (lf 1335331) (lf 8486529180390187106332) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 131957099724906) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789603) (lf 7969930296323065118788) (lf 15369789603) (lf 15369789603)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 15369347241) (lf 119858042454056) (lf 15369347241) (lf 15369347241)) (node (lf 57729259970569) (lf 1044926381270302758) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616103) (lf 8781650092559614853200) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 3244399) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 8633995059783214399540) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434569) (lf 8191020978444014092300) (lf 62127843434569) (lf 62127843434569)) (lf 130857656139978)) (node (node (lf 84023517546404981246148614) (lf 589835) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550840499) (lf 131953878499386) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 8191327227616722354196) (lf 122610110881943) (lf 122610110881943)) (lf 1007735)) (node (node (lf 10478164998020038557708) (lf 17046896664) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105015911309471) (lf 125358553464916) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913148743045081579550) (lf 8560081975002093977638) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3293449))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 100067101294636) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206509478091) (lf 972886379418288198) (lf 129206509478091) (lf 129206509478091)) (lf 128108608413863)) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 8634085131775761973300) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906966672) (lf 8191075021639542636556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 13503521126143666995246)) (node (node (lf 48929945346069) (lf 1053967666190827620) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309015) (lf 14362001480) (lf 4228309015) (lf 4228309015)) (node (lf 9076798001593970114710) (lf 7674638250666331865110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 958565)) (node (node (lf 12819112095) (lf 7822257242551085383708) (lf 12819112095) (lf 12819112095)) (node (lf 4094042145) (lf 8486511200076538052698) (lf 4094042145) (lf 4094042145)) (node (lf 9371954918370892693662) (lf 8560226092389193351210) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326231))) (node (node (node (lf 352267) (lf 3490139) (lf 352267) (lf 352267)) (node (lf 57727112241161) (lf 1144031964639707180) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 6494001586253917896712) (lf 114912724082885) (lf 114912724082885)) (lf 62129454243913)) (node (node (lf 14161207443) (lf 83571943997464) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 8264979114614571089974) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 8781541968785162420236) (lf 48933972254741) (lf 48933972254741)) (lf 140203773452495)) (node (node (lf 119307280507029) (lf 8486204919017992585240) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 8043735291414593568844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 6494019613846566944800) (lf 123709622509721) (lf 123709622509721)) (lf 1007675)) (node (node (lf 87046200935750735069642768) (lf 116558702215196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14228750533) (lf 128657893703776) (lf 14228750533) (lf 14228750533)) (node (lf 123709622460577) (lf 8781587024572645507120) (lf 123709622460577) (lf 123709622460577)) (lf 3162411))) (node (node (node (lf 253969) (lf 3457381) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 7822257255745224917044) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 8560226073697495678984) (lf 7449731147) (lf 7449731147)) (lf 1080992019110461608)) (node (node (lf 117110136283283) (lf 954862086109429812) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849705) (lf 131953610063926) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 8781415872393642328084) (lf 1761367) (lf 1761367)) (lf 13577312605488510795824)) (node (node (lf 12550643859) (lf 116558433779736) (lf 12550643859) (lf 12550643859)) (node (lf 12819325099) (lf 8634103159368411021388) (lf 12819325099) (lf 12819325099)) (node (lf 122060489244874) (lf 7674728328156437577760) (lf 122060489244874) (lf 122060489244874)) (lf 1148553160883421374)) (node (node (lf 1368227) (lf 128653330300956) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442438) (lf 936823497136144392) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1053968771944571042) (lf 8191327254005001420868) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3359035)))) (node (node (node (node (lf 872488965) (lf 3408201) (lf 872488965) (lf 872488965)) (node (lf 125355869667490) (lf 126455112319016) (lf 125355869667490) (lf 125355869667490)) (node (lf 57730333745161) (lf 936845487368699952) (lf 57730333745161) (lf 57730333745161)) (lf 61029808136231)) (node (node (lf 1140957193) (lf 3342703) (lf 1140957193) (lf 1140957193)) (node (lf 11068532865974057410602) (lf 8043735278220454035508) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 62128917192777) (lf 6493929530858903093260) (lf 62128917192777) (lf 62128917192777)) (lf 7584194667)) (node (node (lf 118207768879251) (lf 1026937272333533268) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 1008918473160097864) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 7305631311597431685142) (lf 122609976631495) (lf 122609976631495)) (lf 1007667)) (node (node (lf 10537312397) (lf 7527046286976412385308) (lf 10537312397) (lf 10537312397)) (node (lf 140200551833759) (lf 1144042962440503380) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862871) (lf 8560145025396877279270) (lf 140202833862871) (lf 140202833862871)) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 3473749) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 11543314476) (lf 100617059360931) (lf 100617059360931)) (node (lf 128656686547147) (lf 1044953869060997208) (lf 128656686547147) (lf 128656686547147)) (lf 131407143297191)) (node (node (lf 11879587985) (lf 3375485) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 8486529193584326639668) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 7010555458514021908492) (lf 5839167571) (lf 5839167571)) (lf 13503516619794991923246)) (node (node (lf 1677910025) (lf 15301640203) (lf 1677910025) (lf 1677910025)) (node (lf 65425170161687) (lf 14630469704) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106603545) (lf 7305766419586253045782) (lf 48934106603545) (lf 48934106603545)) (lf 7986798679)) (node (node (lf 1826975) (lf 918820090991411228) (lf 1826975) (lf 1826975)) (node (lf 5033746499) (lf 8486529214475047567450) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 7674701315354766327856) (lf 53332690018337) (lf 53332690018337)) (lf 3473693))) (node (node (node (lf 80999653353768227677749252) (lf 3277151) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046766601) (lf 8634103141776224976940) (lf 7046766601) (lf 7046766601)) (node (lf 114362968260804) (lf 7969786148149640167432) (lf 114362968260804) (lf 114362968260804)) (lf 62129454227497)) (node (node (lf 46731190509587) (lf 139648178380824) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695688745) (lf 112162400469046) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974708232082422267924) (lf 6493929535256949604372) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8855513644349823500462)) (node (node (lf 88520954912905) (lf 94568200896536) (lf 88520954912905) (lf 88520954912905)) (node (lf 450585) (lf 1144030867275546700) (lf 450585) (lf 450585)) (node (lf 119311374647448) (lf 7231916398394055458848) (lf 119311374647448) (lf 119311374647448)) (lf 892989)) (node (node (lf 123705863938201) (lf 8634058096983858167836) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630279) (lf 1144040764490956900) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 7305793463174249873470) (lf 1859683) (lf 1859683)) (lf 3375405))) (node (node (node (lf 385055) (lf 3408231) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 8855274923874838855732) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 8781695088973470040072) (lf 14027448523) (lf 14027448523)) (lf 1925227)) (node (node (lf 117110136348821) (lf 1053941277911760948) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030800529) (lf 116560715481146) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641470535) (lf 7674638249566820237332) (lf 52232641470535) (lf 52232641470535)) (lf 132507192074417)) (node (node (lf 14698143891) (lf 8412724187497681911832) (lf 14698143891) (lf 14698143891)) (node (lf 4094124077) (lf 8855491109851092566092) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 7674737335355692335136) (lf 6241869853) (lf 6241869853)) (lf 17047617760)) (node (node (lf 11476983971) (lf 94569274638376) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 720652914447876108) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930430971973) (lf 8191291226307494019142) (lf 59930430971973) (lf 59930430971973)) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p38883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c9e12780a71e893bf619c87d2904f201441347a18156016479385c31dfa1e82099c0c90266044a7c1c1bf1ee1014601880509f03033400e4f7f86220df47224f7d83ee087a7bdc2d10dc93de6246864c8f4f02e402740858f4e0212793c46b1e4d3dde0618f758902026a7b9c4bf1c893dc60618f6d8906026a3c5c78b00c51ec613980508f4b00a404280290f421e9445d88b70f221ec40208f6d02253dbe37784a49edb092c19882449ed7015c7944f6990261e423c4c02900b21e247a84787877e1e1a783cf0701093ba615c8ee89ecf030c7b14f65902a209645e88249ec70b1404d4f61805202143d088bb0f2201140028f4685fb0bf404d4f0d810a3c3408a4817810a1e843d288bb116e1e4440b8043000e0f927afc34707553d7601a82c701353d6e19e87d29eb30cf47944f57811a0c227aac01f00c53d462358029077e3d427a9c0291ea310141f34f4d9e9a02127a7c82f09493d363d2879300891eae3d580849e9700a409c81148f0f1a14219433f80521e1a19dc33f067639127a4c7a101093d1e776822e9e8b04fc3e94f158272029412782b30fa53be62e084a68fa700a478a88610fa608b400780051df13c5601487970f6a3c52783cf070465200e44d88029e871c2c1824f4185320c0277fc015010a3bfc3c247db90c21f6a79fc0330386145c095481d900a207279ec6ff06111e2e3c580849e7707e410e47a38f460212731c085094e398c3d04f3983ee08723cfc7930f3d3cde2bc84c30b1e15a276fc0351dbd3cd616483a68ff3230c3fc42ab816a0aac1804f33816a0aac036404d8112023c0264edf858e3b7a428c8c310a11ea63d480849077230c41d4f3184720d3a3fbc23d069d1e3e3c787f6834302cc0d04f2f82b2014a796c48501353cae058806c8faf22ec3eb47cf916e1f3a3c9c8b70f253ca601580851e1a046a793c0af01093c9646687f69e3703042eb81ea8f3b22f43ce4ee59dca0bc2722c7270ec639144564ef38e4e3bcc4384f0b80ae00b40f88f1b04f61f343ecc8bd0fb13c1e78587ce8f9700b478d478b8f4222ec3cd4789903a02143c587aa8f071f2c3e987830f121e4440d8f069e471e940424787810a1e843d287830f0e1e4440b8f079e0e0112790c08507ce1e9478fc8b7102d3c763e9886110353c6e0f8822e9e330efc28183ec9e2f00ac0538259027e02143d087a50f061e1c3c887b11e2b010400181129e2711fc04d4f119e1a0212784cf0901093c3e45b87b09e1b1ec4785c8b70f493c263d38e9302253c1e00383e68343068403647ad91761eb2771c041010a3b8c3c84ef59dea1f2a027c031009d3c1645d87ca9e0700c40264f0183f20a5a409c8bb10253bfe45e87a29dfb1e0c3e281d69df7032c09447b38f66226c3e84ef98226010477bc7ad1deb22ec3c84ef3919a22b2778c7890fa53bbe1698352911f230c4474eed8fa602143c487a89dd70b3c1494ee983e208b2773c0d303193b9604287eb1dc722ec3d04ee1806a0b4c76fc1f70489014e01880529dbb00d416981f7048d229e37a878d8f1a229a76dc49508bd0e9624685b887470e9404a83a28403080410187349db3048c1a94ed781f23b4a76ac73f07c21412769c315065d3b263b185c91d922302403ce8900391e3e3c788069da303e4767c317065d3b362e28ecb90763b2646188669d8f13142aa8ec581f613ba761c3171d8303f41974ebf8a820f8470448af915e1c9a3dec7bd107b22e441e484f909e23343dc4ebd81b21cd23ffc85710de1ffa75dc8391d7323344274eb7817e0c0275ac72710a622e44574eb38a0a20e4422c8cd10891fbe45c87ee9d63006c2fb4eaf840e0b441484ead8e86150c08885089d570b3c1474ea9859a0a42753c3d308bd12ee21c845e896312c404684ba9d4b1ce429e84bf09b53a8e0fc82cf05213a8601880bb04da0132138c03104e2014a74fc48708853a7606581009d373a6c639840318d93a6e74b8c77080e31aa74cc2f10f9622ec3f54e978832100463843f3806e0fcc3a583f09d2b2064749c89b0f6518d61f9862b0c6a1cd2748c09300393a3e3538e8d8e6e1824745c76310ea22e44624e8983f607f439a452f8e9614bc743c037090e0fca742c037090e0fc2741c48908853a06248809a9cff03442684e7d8e521cbc2984e7b837216c273ccbdb0e8e2e9a73bc0b91ceb00c40b2804e90b722ec42d4e738196040a0f6c087011e07a20f3c1ed0112079a738c5d31cdf120c25c4e6d861239ae04a81e89cd300c405d826d00a1399e018827100a1399605f83069cc722ec4174e6181de083c00e4e5f85961b8a72ec487087914d629a872b0a5d396e24085b3806e0fca2d7c5b3012e16ba72cc4810971395e01880bd00a139560dc85d3090616d2729c45708fe10f2728c48107e1393e2668e4d84260072725c57d0eaa10b43518e498ace391e3b1884f1c8b233445f4e4385a20a4a720c1ff051d21ce46188729c7f0a7c3b187e51152231a71ec7330e5608f41a94e3b8e661cac0dd81bd06a138e63aa857d085a15b271bc63f1c5138d62bc85689c67036c0c349a3870a268a718c4c9003938be3558e2d85d21be2715c75706260e441bd836c9c5307fc16682489c4f15e43aa858f0986159a712c54109323872711c6a90b06113a710c2e90d560a7a70fc49b093e2dca70ec3e10841) (ReplayFast.packedGroup 6 0x41ae2bc85c6a0d3131c277484f909e408a833c4391ff5419641d88730c021c8426d5063898e13ca830c3d309e51a2e45f888d0d15417e3a78536a0bb0c54829505b8e9e0d42278c4c509e1416645a88930d19415e1eb860ea0ab131427750538e9e048c1a8505180d2118a827c5ed0d2d413621c8576a0971f044625049803a17bc307504790ce1712822c3c309d9410e3a781230aaa14c2820c83d09b940fe16783a6a07b17bc00e503b911a22fa17ec4c70aed0bd617a82fca04715ec81141db83c2076c04d42a185d20a8281cc439086a1b7a81bcf250f7140d61438698a06340c445f5033917e0c44818cf2506e540be1438378a05b20ac42a502b862e0de2814c31106e5409e0fc8290a04b07440ca5023898215b23dfc82b0f7d40863a38776a03f00b440d8f1f1de23c8c005822e9107220c456501d8f3a205280dc3e71ed2011265fc2b7058632fa80cc48d0366147c801857103c216c280bc1b901823db280ac02b0a06233474a811aa023009401580a1202204cc809c7ad0f3540460c8805ea01f008c053825d082e0112806c5f10d2d402e01183ff07ce40267b480429f0b034c7c245a38b46401e2658576a00b06ec0698184a00715c47194f4384de3d0a800c33702253ffe16483008f8f017c3e381d684e702ec1394ffd8c1a0f627fdc4cb0b3215da7fcc129025e145c0b84ff7844a087c18c832e80c7028c013844d00c53fd620c866a9fe706140c480db0aed3fc62fa801c9fdf17dc39a4fed85920c1a7f5c81d07c93fa63ec827c9fcf3bd41174fe5898a13b27f1c89b10a6159a139c27300a11f5e15c87d69fc312341fb4fdf8066070404d4fd79e0a3f5a7eec799106e129a7edc6e70d713f662f6860e9faf0cd47744fd58bc2181a7e9c77d06113f4616481c51ee13a060e28e809f9f1b1404d4fcd819604ba7e5c78d11593e2e0e080331f153f2630885b29f8f075c03087c78f3a1f1a7e2c4911f713f0e198823286870d2c1a187349f830acc30b86ed0d713a0616b8e809f7f17c43244fbd8f6608ca7ddc6ef0d753ee63ba8fa49f6f0c441b64fb58c161cd27d9c44d00c13ec62e181d69f5f144c1f84fa990de1eac3c8881d1f513eb620d80489f573a2410f4fa9808a001c1f24e998566185c3768e99045d3e9e281811a9e9f21bc7a74fa585ae1b8a7d1c0f31f43082c00e4f0b8d3a17b42fa82228faf07c478287d7045a3c2c13e4f9f8c220fda7cece8904453e6e3c980449f33123c2d94f97877a0f9a7cac0cb02513e4e40687629eef0b5c7aac48f01353d4e16b876b074d3d2e3ba82d707513d2674586069e8f18341ed4f19909622c278ac0b100a13c2e198836907413c1e0a380409df30b5c3b583a89d37231443685c49d2f03042594355905a23121a6c34d0e5a0d52736cf1d07cd1e9601a87a48f1701543c54e35805a3d1a711c02d1e0d18d601b86348f1311cc3c44783805e1e0a297c52f0a6138862378ef88f0f01643c349a388fa165a466c4751e31232e3278e9a919302fc7364133834e04ca3d8c0370f61231e01b8f769187069c7a548c1834e3c5245ec46d1ea522ee02a8f5491730ae478548b788363a5a022c029008901060148040808f00a402340438052010a024c02900911a2e3a9868a8d1b1d4c34646898ea61a22343c7530d0d15ae3aa856a8acf1d542b346058e6e1812303c7370c0d08b6016822c80c70154031427b80ae09ea1f4c02f07d10f9e01783e680bf015402f43e5805e0f921f6c02f07d90fae01783ea846300b41184235805a08d2117c02d045d08ce0168232823700ac08d41158056045208bc02b022d04660158118822700ac089442f80b210ba218c0590861018602a8060915f1274711432b8e760caa26fc73909bd138e39c84e289c31ce427044dd8e72137213ec05704f910ce02c843286db1d5c1b6456d8eaa15b22b4c7550ad122a63aa8e3486e71d5c1b943718eae0dc21b7c75706dd136e39c84da913f0e1c4d1489d870a3882304c7370c11180639b86008c071cdc301489b917222ba440c8b91101212645c8848904322e44104875917221d244ac8c3118120a646188288fc3230c3f047bb91861eea443c8b7110d21be45d8f488f0322ec3c0480f91762252406c80f1019200640788008fe7203c3f947e9901e1fa23e1c80f0f8521b6437886c90af21bc42b484b90de212a420c86f108120b6437882c904721bc41147c190de1f02449c8a91125220e4548882905722a44154877915221da3c2c8cd0f092236466888c90fb233443e4805900a227a445c8051115218e4028862906f201441b486190c22272444c8611111217e44d885e909b226c42647f591361fd23e4c89b0f91005645e80148ec7232c3b148c591921d8a460c8c10ec522fe45f8762916b231c3b148b3918a1d8a393c8b50e4d22c64598726915b22c43934785915a1c9a00ac78500291e063c080149dd300b47744f378eaa3cda728c0371ca1396605e8e589ce303047384e37806a38da122c0350489092601a8248848f00d41234129806604a2097c033025d04b6019812c825700cc09543f5806e0fd21f8c03707e13e4605e8e669c5300d47144f8f8ef216da7c6c0b1009d3e2e16b8f2c9df706d401981531df53e260ef877e8fcb22a43f24f878bda1a727c2c033036a05640944f458bae12e21fbc03707ed)) (q (ReplayFast.packedGroup 6 0x1d342f586429197283432c8b4c83eb07d4465517b84da02ec18448b783ea31dc45b8c7883eb45ec0fa51c58e9e149c1a951c3968e47063318a1ca37f2e6c1e68b7ca37b194432e8b4c874b147c1d251bb8d4e182487e86f4a277036c89d51b98f6604628dbc0b100dd46d613782a70c1a46ce0fc821ea36306fc83d51af8afe064a8d6c735235717cc00e51a98c623e62754c1ff1d51469e0a580a50081469624485730b693f4e05f8fd303d51b760fb82488db71b6c04c86dc9cc70ad405786f11cc5468e29f8543172546863568600a33f0e0c1878e44a28b187c8a2519d833a01ba8cdc57b0982136a8ccc83b10ce172a7e3c0251f8d426e84d85caa32f15cc0c35195834e02ac78651938662422a6f5c1af0a0604526f3cde70822105c7004de79bce10746f5519183220284030518fa14224a27e3c1911f8d4636307872f09e5462e2b18561231313142795173880645ca460c33d1181461e13c8e2aa30b00dc019872f0e5214da8c1c0a7049e0acc4378f0d0f22000c0205181880e104c631517fa2fe37a420f8deaa2ff105420b8e06a2fb0ffc20584091bf145ee2048405081638428bcc1f11c691f2e15c87caa18f1d3c863517785d2252a493cc7107f631a2478c92705d223c28a9c74922a543268648622a1cb15ec87241f583ea106c20e8e0683eb37f420f8e0083e707d40f98784a2eb206478f8e931e46002408a517387fa31928b8c5e30d42180a8b7c72f0e5214ca8b6c1d111d945ae41287cca2d31784300464b857e3d6a323c64b0e52191a8b3c00d07d945962629060a2c719b43a5914ea2c310e434b515f80d6119a8aec74719b9456e3578608a2b3023c043813103d6311a80dc5810b8d338600980052035234600b8105210e005c08288d111b207446705157897e3b52484c90901d2238a623c0330062311a63ec405080631f28aac4bf09b544b60b7816d01f207b2805c3bd2015337601b8033098a14ca625c1431895311e0a38c47028a04ec6224c478066051c0188c4b026a311a0a3c14b028e04fc66e4cef846a1ecc08d48d9a25a2362670c035006233bc6708257188d454e01a803307320c741ab5151806a00cc18a8352a29f00dc01a85eb0c913c6639f8f191da9453625f8ed50b8a2114432514b8f2a206420283e5000e010a77bc13f00923bdc08c5149856638d277ec13f1df91e0e3c1822ea28f0ef41fd83e4a28b0b041174f9b9f3620ca8a1ce910b65450636785f10c853d7e1698f5ea27f023404587750dc944f62d283aaa27715c40c65139840209121c9c1b105860e4a89bc02b035e1ea2877c087003922e60a9812a8fbb0ae411a42ef81ae148c09742eb835a046a171c0590d0a07c41718e35045e22e43ea82eb100a1ae2171c2e304f61f743ec88050f460bbc35c42e385ca0b8c87786b8a26b0d941b18a00a267068c066818ca26322d44498686a25f224c42a48d991a2236407488d4a25b44b447080e711c944b607280e311ed44ae019809aa25301741c69102a24f1ac42275125898a448e3a78734a2430f2c88fc5e30c014476091874f2237132c2bb8e870a6d44660db9098a22f1a9c2c085470cba0f2c83244d58e421354303511588721192889c82d10f144462f682810d31443e45a882b08a944363a7852ca21710dc23151098b060d5445751078d6a1794343510580d60ab2881c1990f7a1382880c2e1054943fe2ac9068a1fb21d44524fe79fce011287dc58d0b9143e63a085e51c89438635190e09943126c379444b8bc21cdc72244498892329c2238ca0889311242258d48a1ef127474d50f5a136171a458c8b121e7210426d47f190ee1fc2878c55320a943be43087a8832f1d8c3e18196a1db178c30150eb885a1a1a874c42d0acd439e2a490e589821372871c75720d943862f18279085a1a3200fc01f008118a63148734a1bf22d43c686f2914f229c45a50dd916a436e43b8600a1b3224c344503ba0761a22860c75706fe430286bc8b50f1a1bda86ac7572181434e35488c4a083410445950d1a0da136a867c873112a1c6c30150cd859a07fc12350cb858e07dc1308246a1931c643908504a18f048c26290c58a6214cc861c48d0b6543063528279117e3c941b64205840a081c39a50bf80ae0ac43d44f6583ee0994123443388e60efc1f68f65086542f62e885b6896f030c25b50bb88ee0efc30f83eca173187c1f550b780b211d443750b5857e06c4791414182820462859c5bd0b2937de6fb85bd0b8635ea6fbcdf70b8235e2858c1bd06ee0612857c0bf036e026a856c0bf0372026a855c48f07ed365e16282a718c307e41474c5b98b631841298d96a15302e47814c5b84b6093412c8c5aa14f1a9c84150a180664282852c5e30c0d402680483e4a14732540a08c80a14300dc29a509f818202cc649509d8c7e092284dc86d11894266167809aa12f1a6474f509581b20632786c02b1e19424e3a68734a12301a4156508f88f618541f3508d8376034c0974f11834e3c4408c508b837a0ddc16783a0a1130ddc75547bf8f7e065a185c27706f10c0e185808b0605421e03581a2a10b0e1c4db50838bc2180a840c4bf0a76137283fc87d10e141f607c832ea0f703340c247bb8f76219a83cc4c709d941de43a8890a0eb0ba424f865d20e722d43c686f8a0e302dc038506f88b60f5a836c8411189) (q (ReplayFast.packedGroup 6 0x17ac028911b0ab604d40b68964936f234421a91df200a238c24a857504ee109c25c8779136e29dc842873b173a344668b8b96936f109c39c91e51a220e0c4db838323ce27da688c739234a2b34474cd17158d23464718457086a23a447b9033010e00cc01884b90e0e465c3078217230a156c0b4915911a12e7e019803122b223560b388d491ef0a0c469c1830039234646888d291d30a0c0c18277084e23a447b801c91fb41dc30148e98506060c471843511fa23a487784b896031a7c5f24a7b8a8e2d1a4dbcd1723ce27c24d3c547169d24761c18d1691f714e429d918e91d31ce424a8575086a09dc21384af11f600cc47091e523ce23a247ec283030609dc21388fd00390ede1db85ca92130e1c4d348fd8e72238447e48e38aea09dc23388e323be24741ed890914f62a9c4db8d11173e2c045d04d11a06640143a391970ab605ac02791dc923b238c81991df200a119c2ba83db1212465c53d891d23ca1dfc3a3855b1a22039c074816b12b124763bf87470ab6085c028891c94f729ec6cb8ced8c1a1c3a53dc2d11e01242610282970122007406c8fb491eb2c5449c894491d729f453d48e383060a0c47189230039238e141818308ce0f0c819801d010e465c4708ced11ea238c48488ea99db00cc018854711b2059c2b148eba3d6074467685bd19d123a64748d1711d526a61c183871351248639b8d1691ef23dc49088e5123e1cec1c58d1691b300cc018816911b23442565c65d217126b61c389ac951b26b45658a8d03a2127c607909aa3d703a48f487bd09c547a60e8819291ff127c83948e187060e1c47048fd91fa345c47f51e781d21eea8f2c5390a5e24c23ddc1d10b961eec0c951e383fe0b3414b51e181d2074467551df8116022414b801b030947760a4813512ed40ce06681069263151c29d8b36923b05ac48e8964829305244bb492f82ce157248ec549026923ee13f81810135239e497893111f6239c48e86a10ea6065a580c69f160126de1be838b136d2c0639d894516012a8e16790b1037a005c04d4a77954626a453b8aa514fa1cdc35085e30702416268bc7530d4240ca688cceb1a22170468b51db86fa2512819c5e320b125163ab9032832f1ce41c580e9032d24e65f786a717c524de49b869f0d4224e249bc9370d4e25126f8d02513612b0e29c8ac30b7a170c6fb84d719d92b0e5618df10b7e35da53dc8bf1e4a2234567868d0e46178c1b98a7aa3932b143508acc94fb1d5c3a98a7ca35f14ec555468b8ea61a2a8d2c9af07022a02689c753159d2b0e26b8d130b7e33a2560d1a515821a7c56151a58d4e1a845655197836607a2894c5892251440e2c491028f8f02843e34ff983863fe27e3c0a11f8d452e054914a9dfb094c77e50b5805a42d2859c46f2165431e2aa90c6a02b06bc80a4e9984a23a62793c2b31e4d1e260548788a2ff12548e4517d870246ba8b9c40b22e544868be917ea1cf15ec87350b98d4244827d9c47b2171028e0518fb2a15f0b2485750bd837242f27a1c0c31e8540060d690009c4302b4710478788e61e1a4d1c1b11345233601788cc9e73098c79c519182ca42a289dc1bf2349441e0df9196a14f00948c848b9836a22e2852c6a121493d7e0e08f5ea13b1a7c88350818ca2429a801c2d521393d2e0e28f4a9f7316048404133805604ca3d8c0bb0f6122ee04f88ba9e8f06fc89d4f07837e400a757c6911d5d39061668e409def187c3c14db98e4215b26dbc49105a2026a6dac48d1f5d36ce24e85c4832b1d8c3e181949b5b1cec3ab837d116936ae75c856c9b2b0c741a74d59a21a3bea696c01b0441205e40b8001001a402267ac253027e234a670c6a70c013176670823091b71cc432441618126236c0b0490b814e1e0a46dc0351b2a00c462e809311b6094c47748db806a00cc6968d95006e36b40188c5d0812102c1ff813f1b66242c1a68cf50c3e0f846dc8d5911b61d3c1a9873320be1dd446f4cf59b6e00cc69680351b2a00c462e8dab004233d42758f4680430ce409f8253019200846da811300fe01dc1198ef5008136d601082530f6a3a4c7788795046601e47834d598062317401b8dad081636dc2048db307fe36ac6ac85591e8d356601b8dad006a365430f8db90c2200cc696803118ba102420583ff1b5636cc6db890b1ab215544944d59806a00cc1a6803707b619cc7d28fb90ab61d248ec853692170ce448249038aaa3d1a0b0c0351b2a00cc69681610f5b0ce44814161806634b40188c5d02c204fc46b416192160cc401b8dad006a36540198d2d0062317409891db069a1eb40b08d59014a069c77b87d30a060b046da8db90eea24623d6c131006e36b401a8d95006634b40188c5d011e33d40b380c90042011c3c887ad1e0a044c08b8deb00fe13dc6da8233217a187c3ba8db8a3b700d46ca803104a63172485c0371b5a00d40198d2d1b6613f4485874f0a66476639983529dbf098476f51d7877a0fa28eac0b700e5474e24582d10d261b7a3c1cce10f05474624881c50eea16d23eec1f10fb9473e3a384cb0b4a14b2842c37b2109312662491cf0d521a9c5bb51cf98922f843568b7e98931a7c35186a116f1051e1c5838d146504d60a38c4f026a3122622c73f17d905260a38143029231128e6c0c3017e17728e0c65d2381472e32e865717b947262028de6a38f) (ReplayFast.packedGroup 6 0x26b45608937151a29da49ac68b245a09dc3bc893524362ae24d6c3831359345e0d981e915a702342214ab98ef247ac2138a7592422f9a49ac28307a63e0427948f7a48a061a475c65d169d1a2e345919911d523d61c1837b14e923ae263868b11d60f4c27980cd210923ae475868b11ee24d413b8427156e23d2475c935098e1a2c47b91a511d52a8e29c904491d709dc21381f915a6033427983d3158223ac49bc737158924d6263868b200a10d48ef8aa311ee479c8f18277084e24dc00d817f019a0a5c7b184f305a2115c1e9870f0efa465c733834d02ce24d439d8383157248da49bc68b210924d62138acf123b46944908ac491ef1a2c8cc84c70d16478c21a8277084e477c55187790ef6465c842801b019a0a5c27982d107a61ddc81083f30e921d1447b873b123a23d247bca81135e2a3c55d8ac9155629cc0e883e1072235aa345c435084e05ec47b894f010e09dc3bc877b0d160f4c470c4b923fd1a2e92488e1006e00d449b894720b21a2c68b85df0bca1acc90e8934a4931cec48052478ffe0dca45bc01b116d491604b8442a4870b3c90cc1bd074d411e4289046a3db0d84511491d923a47b434f837d0d16416468b86b50bbe48745ee48d18ef62b52374c8d10dd24862920c36114491ba637488d1247148fe1c188b4a47b0d8c4cb491d8e7624745f2523b8e4a15b291cc283245d48de1b1899089ab138c26a84daa46b12548af523383b2026a918c77915a948be913922d8126110a915d15f245311fc22152238732488a913c17700392abe5588d17155d48961c191a4978322cc3f7832a977f345c5e0869f0d16416435a85df243a2efa911c7490eed48863a285eb0c99487e2708db9908221e2346cdb90e261c54346912f0ad936e645f90591d7236e2374c8d10dd2486290ec7450c9948660fc88b7852e0264221484f8e9a0d3a374c8d1116e213c374921924370e0c4d85219916e234442786e91746486445b88d1109e1ba439d8277084e2fd45f987530d3e22cc82c89fb0fde1c8c074832aa43322dc468884f0dd22b52909c64f0786183a68cc35111d306ec06981868dd334641c18d190e761ba4141827f1d3e09dc213921317421a7c34590590d661ad42ef88e91735484e68c873b0dd20a0c13f8e9f04ee109c90989f90d3e1a2c82c86b30d6a177c47489f4a427109c13b86e91a321cec3a980e924261a7c4599059242f1fbc391832aa42703a43bd842717b22f3490b92130e8e2ecc75dce271d763ee290bc399242b0d6457b4d198dd20a0c13f8e9f04ee109c53e8ad1128a1a7c82c868b0bbe17943598ac911d31d14321864d0eee19bc1cc82448dd32e744fb877b159a03a41c1873b17de2f5c5e481d10eaa23a490987470eca2ebc819853b0b1e2bd487a86e91a31484e3bb8fb58916110a688c31d135523a61cc89aa909f22dc4688277084e213c5f98ab714fa23a24dbc3cb169d213e3bd8e9f04ee109c7da884f136e484c4d48d10a427484c1c1873b1a2e27c2909c73b0716345c074875317ca1a7c4599059107a1c8426e8fb90a7215245d485351316048c55a484f973a0e0c4fb8bd701d22f2442791e89f6b109c7da419983a20662908d04b0331483e42084e0a41b178432886a721b9482e24f909aa413223c45186f2a40f030c1845205872e0d42474c9b111d147e6153827497bf33c468c85c11a2922de45b91f8978b0d8450e4b4997a62d245e289f317562f7c2c781d107c2360a901c01d064a33b62668734916f122c25582a719d914b629b852d023e158a0fac1f5116d480626090231d76136a676cced23ff0aa423351fd979e2fb45aa8bb507c2163c70251fb899a049482f4ced99da0f6a8fcc8d1088547de1ac8ae69f6b29f45668fb5135d47d60578f4ea3e70d8451051f18e0e119a8f7ceb910c93ed61c38fb4a3d71de45f948d1a3d623428f6c73b123a2c428f5c17b233140a61be902891eb1cec58a837d11e9479e00c8091052d479648091dd86b224127c9cf93077546660bc90849a231cec688518f87c2188a85cc8910d1942160fc8ad291ff1a7c47f4fb59a2e2b12788c3cb1d49311e1f8864c95eb14ec07481d123323ee2569c2970122007255ec0e907c2343255bc3830e762ada55ccd17156b0d6457749ab86b22bca46ac107003a00c462388d4928b0e1c4d748d1886a09dc468877d0ef62ae480291df154626ac39d8383156a2fd434f894516312ad68f18ab49357469453e8d13084e09dc56789ab15a52ae614181830ef6253c00e4ab79a2e2f9a4d8c38713612ad61ac834d15e92a0e4fc80e9174129f639c8aa693571a7c3b1905910021c8c1b98a8291a310d44688ab5200a477c8f18aa313560d641a68aec9357109c13b8a79135629f45508ab707021ce455e8ab90d3e1d8c82c88010e460dca55ec77915792ad649988f6936f0e0c4db4a77956a26ac55b8ac10e6e178c1c39058936f2f4439d8d1691c700ac78848d1855210d447188d1200a477c81989b714ee12e422b8707232e183c10b87290bd6014488d855b02d2477253bc9b711a240cc21a91df11c629dc7da84b8a0b31d4c82c4fb5a00a115c24a85750e0e465c1c1860f23ca085c39485eb00a2446c2ad813502d2479c4ac4a77936e2344819843523be40144718a7709713c060e8909a94ef115c2ba8707232e183c8f282170e52)))) (q (q (ReplayFast.packedGroup 6 0xd6448282f4978b24f400e82091789251649b91c912022aec4a289af0ec60074191880ca50b0c74941c39506f14a0617a8ac10d6649fe387864f13612ade0ca87790efa05ec9188ab724fb49f44e8858313d549f62c5858516e52ade2638ab72262239484287530e760e0c46287c123d2037427785391e022e1c24c8b54956f1d4c1c1873b210a1d8c213831d156e09dc5ed880d13f549ee245870ea4f31d348d64b918a7213ba4eacb910afa2d7a0cac7790329274e4e985790afe27524e9cb8b0b0a274a0cac195174549de04c8097003a0ea41928378832b1de40ca52758d5e2252939d11f21e743cc43c5271898249be25f8ba493370e1c1c2899a93bb16244ee526d8af6161c54945fd8bfa39120cac19517e549ae3569263879a4342930c5470796136a4eec57b0b0227720cac77d032949664d2926513e126a62bd858716d506564d481950ea61ce4213925915aa29c45e783830d4a49820cad2630ea626a492c8ad5032a2e1c5aa8bcf17b61a8c1e38547070648be26090d0832b06544d48211245d424611e9090a4d30e244598875214a499e1e58b54a4cb0e244d852639352498a194c3291c89498e2138ad5179e49643a9873907062f9c3509261917e3ae4811525f870a231292ec361142d496e2bd858115592d8e2bd85870b022d8a92cc57b0b022ef292bc0b300d94956374818693531de44d45253892a426a4d4c9a9174549460e9909a935305ec4fd877d1351493e18e8aeb8e9a0d4a4d4cad51352493a572c73915ca2bac25f86a52081493e0a38bdb14e207440748bf30b121ce43a986a5249b1d8c3e181928aeb15d439a50d18e724342925c05b0549492605a870ea48b132c90dc74f024614c28ffc2ff05ee026a8f5cea91b294696351873920b141b6350906ca3331a943518a28a1231d346ca4b7796ee1abc3568a4896ef297c3588b76a0db1a943518a4688a70174462882d08a526a64d4817b0efa42448368b92a12316042c49090a0db16144eb49cd806614da4e5c9cd20da272c2c189d4a0db16142c58b58939b161c2c0858913992b0e56189d70b162d72561c5870b12274255cc91f154d26a68368b9d02f641b44eb8753157205ec8368ac313522a9c39d8b5d0d461d8c8cc877d17254666406831d123d1fc63f8832aa0db1de4836513186b22bb2848c77d13d541b63be909120da085c886c8e7157542465f9817b0b7641b4848821711aa26ba848cac315721d4c39c838715aa03a45c386a30ec61fcc406830d065520363e1880d03a20e1c1bc838f204a0eec02d82db055941b655c817b20da2f5c39c875321222f444f58b73070e4162848c6a30d422db2836cbf30e722ae40bd8753210a41b44d789f113a20e0c82c506da10a1d4c39c838720da1d8c07487c323d1421635186a116f541b63a98739158a472454d9059916a0f34822c877214940ce2a38b4c9f030d6456f4df1a0be4434091856295872ae45614d5986c2283a561c28303062b0a68bc47f087d344e83684e299c72f4429d8ba897bf126484d4b49890e10fa561ce91087d2ae60bd8194925f1de45d14195832a48c43bc82172481247e1ac8ae291cf0d8450c48e586b226ca46cc35915d11166500835d14e506563be8459032a4912374c31d072e0de222cc6e9032a3a7c0c38d17064a110c1bc80990ef20ea48fd8ba31d3e110c255848b15aa006c5f9838319c6116246ac3611331116639c870f1a5a193c33889b1169107ee1bc81bd030d06563748183032a1df40cb893312462efc0c18181032e40cc3be81ed01221de447d8bdf11b20de42ad85630752458c88e4197842200720cac6e90302060c21a877d11aa065c5c989a90e762e743a981fb11ca344c48f81d100b61a840ca41fb8e760bd455c801d055a07ec22c837905ae1c3c32789b1172d065e37481810ef21df42ba8197006600dc04881ed2066344c02d845b08b2239c5618bdf06f20ea482f892e9a2700641568ce385f60882497c8fb125d2f7e8198037006615d43968537125e2efe22c870d055924be0f68033006224bc46c41978dd210d40c0877d11aa1cec0c182f515720074156808b041207ec083805b08b2465c1bc82d70e1e193c8f98197070626c45e84197832e0e0c39d89f113631d4c2f186a10d033a2c30141978ea603a40cb8bdf0d02074467148d58ef226c455d8183177e006401981ed11a92efe374843503021de453e82f5055a016c6f88d130f8647243b14ac18ea6178c350913095730bd4848809a951b115c23f84ed098e110a53bcd590a6929d63a3873492ff11fc25c468b8bb21de413b84270d1647aa48ec1d1039625fa345cab712391766345922d0506489c2ec49ad9c6213bc07a801c926b1fcc1954909888611fc23348e1870624222ecc2830d1648b4718868b050648b449a8a8d0bb20f4c27980cd030e040404480970ab223822ecc68b0bb209dc21389ad14ee1dec90d8a7494ef1a2c2ec89ad050624d41bb827f1d3e09dc213877f1f6a29dc557c383128929de53b873b12421d4c91187770e8a09245df8b010d192a367c084ee94ef1d4c56089370d1a2aba2ecc1b31a2e061c2ec80cd09dd26b649a868b135a1dec5678a770ab248da53bc4ed08ae17724d6c283245a09dc7c089ad084e13bc279853908ae29dc5eb873b13ee2f245a7893917de07443aa920a94ef) (q (ReplayFast.packedGroup 6 0x1cec1c18e4b86b2392a893ce391e6e2d8287bc2e914d13a9e3aa87531791392e5748ae715be2bcc2c78e4a977b127c21692ac9763258459c8a5794ae24240cf918b09e929be1b08a02921324242324a578ef2295c2218ea708ca02dc25c4a5781f61314846872f0c1e02345378e6714ae119259cc31d07321d241bc817516720a445de820496730e6418e83791d5e0264168922317be16c428b84ec86b725841ad8b3909da13cc07a80fb1e7e3abc8984b3992c22ef4898435b92c22ce427980fb17620d6a59cc961167244c25efc4c517bd3abe18e83990e924a4c1ab4bdf8e662f7a5f8c7330eda2f7e1bc81bf204e02642d84bbd8e661cac1cc91ea97630c7491183990e920de4757873496731ccc911839906f20b4459c4b6b917e3ae471c4b398e66409c1bc4a6f81f613cc397860f253a110c846808d08fe399c2338a57833a059a4b0c17b12c1293e2c190f6932748ec39d8bef170229a424e858307123a6a1adc98306b62bb24bac3230bde1cd21aac73b1b562f645b98a5d168610b41c4849b06aa449a4b0d23f12c225d44bd83d3177925ee4bd86a30d4a293a4bdca6b0d622e0a4bacbf10d4a1a7c537496197b625841e98b6b179e1cec958875507a60f0c45a882b17e62e1c5388b55085a12648934961a55e2dac5e7873b17be14e427684f5098a03ec4c989750712295c2a1896092eb14e427684c5097a25d44bd854d167125d62c785431c9625d24c9cbb10a86264a958c38914e12f7e3aa873b07062e1c5f988bf085a3ae47138bb51d8e265c0e98bdf16a94abe91f8bbd0efd4ab62c790471c4d292652486a30d4a1a7c52552518a9a494291dd23b0d4a1a7c53652aba5561a8c3528a4ca55729a43588b80a5531d3411e85eb0cde19125decea708ca1c1c307872f17791fde3a687f6a54f09dc34652a58c921914951c48f07e148fe89d8327247d4a86744821c90170c748f547e385d21f8c405889d054a09dc02d837903460e3c0e383baa53f1d545e5529d9f6a488a94dc27724ef0c741cc8378a45f1d54917525585a2409a927c31d07321d248f54451893a0174228523f832e1dfa91dcbef0d5629a25f8d23b17e12dfe8ad90fd1c5d299e3a291ac949329245bf86b114cd48ee3558a6a94931aa43558a4897c31414424885294bf2f8435586a714bd2f865f086af14cd48e60e885c693bf16142bc89dea3d303ec27a47bb8b0a47a20cbc779032e2fca11fc5850f75066611f83950699065e3be819703321102915c36312f936ae6d592298afa15e45b94dab9776160c5b448f7871226920ccc77915aa1de40cc88f7032e1cec3a98dab0d4248e48af83c3178a429443b923e9b5706549158be691ef06640ca873b032e0e0c6d588f6a3d747ac1bc4dab897a065c5e284271b5641263528a709b571d4c45f8dab179d23de1c1873b0ea6109c91488f717ce1a842f18bc5116622fc75c88e724762f3a5e2cbcf0af22f6a5dfc74d128b17cc39a48f787a613cc0cf84668bb32f0c2bc8bd0833306540cb87532532412435089450bb22efc47b924f09e6119c06e805b07064a6439d87630f8606624a2d29907061cec3a986a1116621d44a28bc4a093065c94c81952092176447b924f09e6495455a924f09e64954916821124ee110a0ccc9fb03322f6a927c3d3249d4a6694b8bbb0afe27aa94bc5790b0a278a824c195032e41245f35295952a15f455652939d520de2945c72f0e564a2a91cd239177d49560669254945b0e145165291870a49425dec19f09e52dd607d856096d72dd42bc858316d52dd65ba857d17794a3e07d918ca4570f4c915528d863a4492945c2410c99496600d8323235a0de43a683a891ef132447b524f88b6110c156809705f634b40c351c98e620de2824c3d3178b48a42338443011a01b2473c7ef10ea0cac473860691232244440862285eb131c5e24197830605ec17a81970efa472491892590e761d4c1c18779170e1a8c46287c117b629c44fd8ab780ba40920cbd231032a0bd40c18ab7032e085c1b088ee956f41240bd8383249e0f4c26384f30efa1cec06e81830ea62adc8f487c30ec60d643528a3711e60c7400e85ef0e6a1d24538504987a6060c0bd928b0b0a23b41b0904913314a2e1e9877d030624cc1b08a19209319cc82452898bd619b43075259887e084474842f582f60bd4927c77913f547263be927c85eb0bd43be8585156f1de45ed42f5832a05ec17a84c723920e0c39d8753084e4a04350877d156e27ac4e4925911662b0432786530cc221d435989f513320d6485289b30786104c207823d09da426c32381d31d0a15544ac4ab7898e1a843be83830e761d4c55b8a5d1166493c43a894509d9493e5a1873b084e2b0493286b30c9e194c330835917aa2864576823d0c8e3a1428d924e956f1a8439d8753156d4a1e1ac8a36a5031de45f351c993361df434589af158a472449b875315762ade45988c503a221d43e08ab7032549fe3a58734978b0f642764ab781ba13cc4a2c3c32149239e1e180dd09e50bd60c1817b0efa0bd434588e70b0a23b400e820911a9239e3be8933003a0824473468b957616144d742f5956e10d40ca877d0302060c0bd87530d162efc4a2873b084e0e0c5e282f513e223b49404bc5884e24cc9408bd085eb0e0c39d8753084e2f143508ac10ec61acc406927f063a) (ReplayFast.packedGroup 6 0x1db41bc4f3b832a1de40bd83ef249e0f0c1ad8f3b24760aac5378fff14662acc1c2922e9e770d6c55c4b8d8eaa1d4c5c643ef82f606543bc8105257227341f7860f0bde08721f7c17b02ea1de433d821d1e7607dc1cd876b1212488403383ef01354566753873b15da29745ea81a117ae0c3c1c490f8a09315242a58b429f1b0b9414f4f3b9e760874515c32306f11ba6576854715b90aae2c0857b177506563bf817b02ea05dc3748195227616d404c848309223a44231870f041a0aaa0cac1050efe4ad40ba819522c6124c396874f06f20ea40489227041a2ef20d0cbbb09822e4a0cac77f06b6065408281a10dd24ad40ba873306f228ac8509227041a07dc7c68463095612bc04d839517793ffe5478abb0a8e2a9a7c6c7330e561dfc033819f033a117478a8fff02e21c3c77c83530a4607d45cfca8f06c625ba515c1050efe1ba4399872b06b6158c2888b9f08c61c347c6820d14553e3610e81f706a62ef622c8a6f86b229ba5cfc19f033a059c0188f15139b08349134971930625bc2a3897692c70d844ae46e98efe041430681a0892705dc4ba9143139a489a0d0c35b02f605d40d085b52276120c22f41a182ee065422f87070c1e1cbc3949185100d04160bd8104829341245f94135890610d422f4105826a1de4249835b0ab64ad40a48017006200cc0438093245a04140b784b90342118a249c1350ef20d6c2ad92bb256a05240188033006e021c049915902da12e49634149864a489c1bc8767258904d62d7835b0ab61dfc09a86e90292240424946e9832a05dc0cd8105255e00c4019816e826b05241ad855b026a124c0188033010e023c5cf816d03d504d65de92bb256a16bc1ad877f032a0524498855b0dd204d44b892c3255d04d61ad92b5063a05dc2688379072a1ba42d78195173e068c957922724b211747c6812b07ea07d409a8962a57718345de4931a57a24c495d52018af64802963c1f511ad4b1600d84d112e94b061928378a57f4af4498897723462e2295ed2bf1725462e2bc8b8e952f42340b54199952e489a0a4c149033248fa249c35b0efe0c94913801b0bde134439a84930ea207e40ba81f706f2496477c809911bf0fc43234199829216bc1ad877f032a156c8ee819903364b04846816e892719b43a892bc8333489c106908d231505261ad92c50292005c082915911bd052696285af06b61dfc0ca8bbd244e006c082877f063a05d44b881a31f1a006c09584d124f20fd42d78199092605224b8c19d03d612bc23141498ab6068c22e81f51686052409a897089271c1c37d849308c6019c04d52c58b5e0d6c3bf81950ab64abc01880332586066c0b752c3806600c40b652afa55e39fc18e922712ea066c0fc92c106f20d2c0b752c1833e489c231820d1cad4abe18e9227003617bc2688735063a07e410683790696462e0b6918b00a12ce62bc8b38977b2ef43bc92b9255d4afe5a1853d174d4ae604392b8a55f0d6c957872d0ece4ad41bc52afa55e4af64ba9226a5772e242a08b30829324c40a44bbd8b5e2ef43bf52b9812648b425c845ea56b409c0488289244d4abe0bb84d0977b0d6c0ca845f0e1a1c1c30785ef043a28ae9138031006a09d21add15d06b64ad451584c50e8e25d44809226945728ac1e9817b256a1de41ad8abb255e2ef2542c49d093e2a1295ac35b15a9458e8b1874b1d12489a957ca8f0a822aaa59ccf370b1e411a52bc42d09324aba515d15d02f628ac1ad8b39256a295a1dbc3b70df1295e1ad8a570a7213d407d8abb1556150c4b24a5794561de41ad8a57177a2aea95bc5e50d6a1a225dec961159a2acc5478ad115362ef45554ab18eaa1d4c5584a5794ae28ac1ad8b39256b3b1c959c96506be29ca957c5790b8a47bc2b54bf1a496119a52bca5716eb13b45ba84f294af28ac59c8bf114ad4a4e32b8ac8a2bb0c5c549c0ff065d28ae1ad8a2b098a2a4c2795127811e16d48c24a35870a28d25efc385145d27f61c289fc952f02441484a31870a28c2515c35b1456158427a8a9381fe2b52515c35b1d862b52514c6b1152d264e4288895070a28bc5148e39145525862c1857915250d6e0bd835b07a625844c98bdf098a1d1c4ba9227010e023c8ae807103d613ac0d14e4b898a29d25efd23f14cf05dc75781750255264e4b0838306b60f4c39d80fb1d8e299c92789930a7213bc25e8e4a93270d6c1e980fb1d8e264c5ef81c714ce16344b087790706292439d8dab1d4e43d25efc1a300e205d45d8c08d0b61299e4b0877906b60f4c52483c317ae1d4c1aac3551775264e07d8ec712c20d6c1e98bb1249e47740bb801d13262f7c2774993a5260d6c27285390e7625841e9877909620e0c5d8924f01f63b1c2208a490032006c1918a6706f20fd40ba908d04ee0a244c98753255e077404d84930d6636ac45f8eb9111a1a2439085e5224e2f1a957c1a300e202c40b3529392c2493c949817723ba007294ec17721dd4a4e4b0835b09ca1d9c4ba49939d4e264c5e4858f175d2ec65d89130864b0c8c192801ca31707740d180b102d12ec6927896086b705ec1ad89611d8e4a4a1adc35b253a25821adcbb106b625825efc4bd23152ec65d889610eda2f7c279819f12112ec64b08bb1253b13cc07d9293967248fe1ac836312cd47ae24f8e2e976325845d884c506b712f459c835b2317))) (q (ReplayFast.packedGroup 6 0x2dc65c48a53174225dc5ae91a316e13aee18b907d254e006452f817b062e299c2c087371d764abe5798a3715ce3abc5744ebb8b023a9c1af832f132a26444bc897d12be03742308ebaa54f0c5c83e8a67253f2b8c94ac35f12ed4a461e683cb164140b6816844ea4db1cdc822d045116946963a991a495cb125423147ed8d421d4c39b8461158113662f187530e6e12fc3c288710fda429426c832a945b0e0c5164145870a0d7c0a7814515ca2b8292fc30f0e86226a92dc82310f1496643a8868a45b163c2824b5f87962d7a910c3cb21a1480624e909a91fb1974746429b8bc61bd414d88fd2309118621382e9070a1cdc3b187e9054a016c44e88b510ee429434283c308c2290252fca5f0d3e1a943508a60a3e30f0c3034b2985d20eec594889ca33315e4723ce471e6d46162f18688a2b31d4c745911ea2030e248ad82a321f31fa443d50d9893e494286bd0fd0df1424e1e5922e88c31254230506d916a178c86c504790ea1f8a79dc1dd01893b6e2f287410d6a3b3611586249d5f3cdc42b8104979712242d84b83806e3d525bbc653210529ae216844e94af10b41e69200925b1cdc93248fba0da2dda478c7371361124e24d844e86b71d0c2844149811a16da00cc17b003104163a986a524bd006600c8105128e29aa00cc019020a0d6c0a441998a9a2cc20cac35d15c505264918a6a8033041400c892d14d5006600c8933032900660a4877924760064479819594d6041200cc7530292124c08280190af61ce42498105070a22fc75c83170c1a408c2138465033e0cba00cc75314d600640cc902b0eda23ec1c28019033215ec39c8779245e22fc3b183c31d721fa430789091e6e065402d88f10549124e0a487790926295a25bc4b7018602641834ab1870a2ac2249c49306b62d64524835514ba2e4c39c8385117e3ae487c449389260c5c1ad821920fa25f45b48b8f179a152424e897d142e12c42b1805317062cfa249c35b06aa124c3aa831714920d6c5f78b9d14d22e0424e8bcb1d5b41f44c84bcb8e7215249484b83807e31ca249c493062e0d6c5c1907d12ed2e0e249835b04320d945094b63a0fa257a594c38f04ee40aa249c493062e0d6c1aa8b2920fa25ca594c31714922a74522d07d12dd124e594831706b60d542a48b63149a23cc0e9842d093a124c2e592ad10ce29544478a45213a29925b1ca490a921ce43aa8b8316c62c8a5c1c5490e721d545b8c49d25212d8e24f929096530d6c1aa8ba114922e1454e8b52964b109c76d4a458e96393c39a4a4185d20e1486b497b8af2411c2b3414997b605241ad8ba2829325ec3bf8a45179e05245204a6b82ee3932520c5810e722d54538894f0a8e0e14249922f0ec60f0c3f4860f23e219cc02d9101144928be21383c308bd25ee5ed835b17460d6c1aa8a4512f62f2c5c18a6b16a125ee5e7835b06aa25ec5178a9d170d28be4bd8a450e7229045178b24914f0ba44534acf9d7215a2520c385148128be5178ab1917e3ae45b84a6b89821ce422283c70a8e136c900884112f610b4462838514d52ab61e384990a8e3b348cd4a2f945e2d42554c4c30b1e3ab2552c3c721a12a7e24e86f6952b0ba437a4a9187864342545c625114321f44504a5782f6041251ac75317e528c626592a494531d4c44a499381ce439a4b0c1231d5d1e063c0881107a10d565b18b28820b04141aa8a2906b63ffc4c9896115362a3c5538ab3159a13042168a90932728a47ff8a95252a2a2c550909315590d564c98105146228d45b1835514ae1d7c1c48a5914d2293451f8a9d898210b42a38a91878e126426d844f150f20ac41f4a57946a2d8c46c92ab1f02295c1ac86e894af48bc1e388f986b22b721aacb5911f22dcc5a18bd7078e1de41aa4a3586b6247a518c35b17462d8c5ed92b1148a1cec95588c5108228c459f8b690a8e0f1c24c84e32136443c06e81c700b6068a518cb8716aa28be2a383c7245d264e0828f3b06b63ffc53e8a2f24ee1de48ac858d146a4614559926d14522ac426088a91326215c43388c50b8a2a145184a3595222a1c54f8aa514ae2a82517c35b1e7604145548a7d146a49b45148ab1118a215c54e8ab2945346645148a2e953b408c54e842d159d46169368a9515162ab447c9093878e28b49174aa986b62aa279dc10506b63cec7538dab25561cec84992770706231442b886d21f245642c688a916d22cfc24c85470b8922a626088a8a2b3495491150f996e606845dd8e3917ad424e1ad8f3b1b560e0c955873b1d4e231442b8bcf20462e1c2168bf29e773a9c6d592ab171e2e745298b5d071210b45c5cba3254e49da5b8c4c11c712d663aa875317712d5e290873496532ca42c1857916ad2ca65ac857d17152c6e2f5909294b72c6c2c18b28948b1d4c94f48f991f21a8c3528a4491f32dc43588a5a892717bc91343ef806600d41a941958e6217bc1bc92270eda4612082c1950ef204141ad817b07de0f0c2498f3b244248b439c90f915623ffc92d88f909b620f491d8a33070a22ca47cc4bd098229d447c8324a1f31d1c92c83c30ef20d6c91d8ea707060aac8ac90f9097a130453a892d064943e639c90d10dd2151c4d3830f21f22d3292cc66f229e2732916c35b1e76248c4e65221a49e06528b1c383070a28ca824d04912e1124e3a3872f0e6217bc2f584930332) (q (ReplayFast.packedGroup 6 0x498e0458089075149560828019054641142ac923ea3e747cc566523fa47a2b528cfd19f15a148ae2f18686a127013c13a5045a2ba0412756c65317d506860d08a590fc62f32688ca71070a29c45fa91bd208d2dc616483a894af1d3432249b7879a3ab24b0c6b5231d041608288fb02f625844db8a69179213040bd8ea7225e34424dbc961020a05ec897817b11f626dc52b8a4d21262c8a4dbc1a116e22da24b0c10511f6294c5ae8b9d02f644bc3a98737070a2cc41e49044820b0a8c26c817b174604145348bc9070a15ec4db922e820b00643be82a3174604144b0459d8bba16742218462820b130408250ed86c62a9a567cacf117d118687c82a4820b29c451a84d90e6e2fd40bd8bcf0af6041442b84610ad9411e82390eca1270e1484951a58796197493951a3811a16e2897d12f0af615f45ae512f971e161c5b44f739de64202756c3cb1645391e43b90809a232e745c0838524c52d663a18f72936313042618b888537194435a829a91b312b4254809a85471dec00c4145a25e38e200cc8d900322f4400c88d917c6006446c8be7003223641518ac5028a0c7455a414591b2006453182a302f617645e18ac5028a26c45d48ec71d5a48fa4d8c75307121cec3528e4685470c5c15148d991b226c4499832491b32d6446c8d111361467e32e8a8e91b32d641c181450bc61a843a989b1063a0c34399873711ce22cc2bc88d896b326c418b8b59132546165ec865d16852dae3a9857d16d541d639792a4a0b30d8c4c14eaf8e9646b24d8c9b11d5e44c49278bda9f0320e426e4eaf93620a8c55d4eada2a6449493b8207244d28b65df9226936305144d88ec705463ab43a78a2d10160e6491e4a2d945a2b52756c14513623b1c1518b8da47e4aca4d8c9b1171a0a8c75683830af21d5426c8737117e3ae479b924f17693ab62bc8737159a28cc7578aaa971b26c41518b590af2159439b905896b315e43aa84d90e6e28cc1c28ad50ef22b4483a8a8e936326c40bd924f179d26c6151899311b305ec46c499382f62aca4b0c17b179d22a69158ab285472a4c0a241a1870a29620a2c14500322f9c0a28bdb028a29c40d082a309b205142c08737146a2b549348bf28fdb2b541ac8af88d071d3c76c42a385462f5c52e814509b2068439b8a35070a05ec15588b510ee42941e58b42854706840a28a71062e1cdc0bd858117e62f3c082884105460cba26cc6af0d4229a2151c0dd01f2439c4cb41a1974605160a28019172e006453181a1158a0e245f186a50ea62f442c08739118a210442b817b1786264c4c58ab512c23cdc5d441a18032298c5f186a50ea62f442c08739070a041444a88b510ae20243f2817b1786130479b8ba90e8e06848158277204622a426c86830ef22f9459485c11481068618b839915de0d7c83e898a828b05140bd82a316b21d1c5c98bbb03420aac3f68bd70bc61a8452e8737171a2aec52e85e30d421cdc89889b124ed2e3681589b184ee13661c28105117e215c446856909b21a223f6c2a307321fb44d5d13115751fb6151839915da0c5c1af907d13050a8e0a282a3136216040bd87371d4e1fb45198a6914b21a841c188b3107a264c4af8961250d1fb64d5814502f63a9c15189b10b021cdc3578b8d070a22cc43a883d1d5a1fb475d899306b242941e58add12c225ba75dc77915a13ab6566899306b226444b08af28fdb1cdc0bd8ea70d5e0e142c088b50fca13048d2889d04ee49dc55886af0e6e0e1446288570fda118435985670b1a40825c6c17b13621d1c4058a509357051415189b1073226ac9438a329357051415189b1073205ec1c789ab0ef22e2e90a8ad093573a9c5288b8b13562b325c5c4c10d5e160439b838505d2041444a88b5108220243f283bb038e2e2c2c0810510ae16fc4544b8b8d5e137406e8b63a496068a558cf811535294646c8ab2936305ec4d8902b14a22ac43bc8a6c9563296453486a115624954810858d1152214c43a90ec9563197451f4a51936240ac13b817b1d4e2944558877917dd2ac6357858102f61cdc1c28105117e215c44691850d6640842c6877911522f32528c17b1d4e1abc81582770b021cdc1c288b5148b1f9444e49b193620c5c5b189b107320d7c51b49b18d5e0e640bd8ea7062e160439b89b1070a225445a88090fca1de457b8b2903a641f44b349b1862e160439b8a51148a0e144d8429b8d5e1cdc14d89b094a30d7c7564a45948a0c5c1af907d0ef22652522c3170cba0d7c522429b8536299c45144d98b1a1acc3bb42a3828a05ec5c68a5114a62e745c784d9154e0e242bc8737116622d443a87e506b2429457183c324ee2e2c13b8427085a0a8c5ae805b08c913663a384d9145b0e6440544d995c60c5c83e9294828b05145588a2d17262f5c5d38abb09b2493c57644d9897e178c35087530e6e0c3c3a184d9233d2ac6558814502f63aec92787370b0241661ac92ae9d77160439b8a3315562acc56681050b1e215c4544b718e6e1d4c82c4a518d5e1a845284ab18e6e2e245298b9d0d5e0e143a9817b23322e3a0a2c7790289299e43990ec828b006452f8b7102f62ac45ac83170e6e29745ec82ab070a225445a88090fca2ca483e8a5d14ce05144c14b7197262ac63bc831720fa05ec75d801914be299c1aa87371d4e2dc4957835f12e626444be8ab112bd) (ReplayFast.packedGroup 6 0x35ba0d0c77d03410d5613c8fb68343417c106922f003206845ef8a93245e0d549765327811206320d0d05f041a47949198a93034148be82f867320ad41c62bd922e9d2f41c40d18e9701164c8a992c7310e520d42991c071034606cc0f5527b803a38c475e507180e241c493d52a782420e9a31ec63d0e6906860d092a6a0af17b482b4b1f838a0e9a52dca5b0b02161c58f53218e9a192298fc04b01894b663a68e3125b1460e26384c90319411e0d9818c9d2f411c74b9182a63b0c74341505fa482417c5128ed726370d944cb4d599ab22a6a98cd25d15654c5e0fb8682a62b09e414f4a2786f6289a989c0fb21fd4c461f08bb4a61f0f4c233530d90423872956c57925592c2e3aa875716154bde3608698a5e34af4978843d03f24bda676c74b19d94c2e1ae8a36a6134c245c9858316b94c262c0858716e54c1e35884990b06426a93dd2b50e1d14b62f7852c8883110422184ab24f54c169599122a607120c2db53018b02172a518c72b1461448e265912291bf48f446f430181320c0296ec2c505961a62953d2a725b94bfe0dd812aa5bb29c45c38ba325ba2f3a180c08d0601028e01380a2a5fb07e414a52fb8376034c09452f9837a0632976cba325da2f6a97bc099051d4bd608a800910dd4bce0648114a5e317b434c869d0d8a10f2953d2a7170d4bbe1e38b42a5db2fcc5aa8b87153a2f3a975c2cf052d4b269648a3284f71a1413d52e98e660cba973c353069e070409547e38bda1f8a972d2c31c99468e04491a294fb1cec53e52e382461a0c82d92e185a6091a96fc2d70dc936be1f08daea58f4b1c538512796320e4457c452d8e521cbc2969126a57b17b4827869d03f24af2937c581218131b618a912287fb0ff463651279d22449c00e49b1936249bc5c751fd8b5e47f296ec3850d6248ba962ce4d25724b1296dc74d25b34acc39a52d7a5721cd296ac6b105494b4e1b08a0c8d13223434452d186c22852967c353259b035c39a52cb811602241d352c9950209e456652c797e609e458c52c581e60cba705ce0b18fa385228ac50d0a2a3a22961c74f19d94af634e86c7051d4aee079801ca5730c6418d801ca5670c7c9594bdf806a02445ef451d947e29742a38a528a231474288873482d304740b452b58116023437247e38fc61a62959c3210039460e372870e85c70b041715049805a460a4b8c5830932172a0ccd04912e206645c94a9d8d462a72920d24115a94ac63a784cd06421cd2957c1a303b206328fed1fd17b54a9e5aa83c717454a760358462a4d3048c1a652658e660d3a92ac73b23b548ce7ff8359226b1ba45714dc396aa2e8c2a38bda9ae30eb41d78d629acb35941d683b91ae135966e183af1ac9205e017881692c749a489a8962a29f453c1ae835f12b9453e4b383651405417e512835d15f1316e5098361154d049e093905e98af316c12f825b04aa315a899c0cf01a21cd2823c08d012e07aa822c1dd246529a60db83a6945b232c5a947e3874a17b434e848b042e086c10887e30d821b1c1238a2d087a2a4c5ef8bbc945b1c0c88247e38fc61dfa4eac0d50a6526a624c89a88fc717b434e848b074a1df410b821113aa1f8c516843d14d21d348a78a9294d31df4245843d0dc602445494a2d8bda1a74245877d074a085c4ea87e30422193c51686e30c662f7c54992410436085c5348a8108ba2a6c5688a8f156602243ab837b09361aa42be8309096a337660f907297bf00cc04783a706992a4e0bc801c94d3076c04d8065226516862d081270a6d28b63be82170da219ea4eac06b220a10e416583090112078489943a582f60e924d4c3c70a8e37ba1d2c5ed050e1a6434e848b074a10f23f1c21b042e2ef222ecad105da28021d2c5ed050e1a6488282cb0e06085c108929d06110a8e3b88734834326a44ea419b87123a32082c0190efa041429c925503360e940d08a5f063a2a4c5ef8baf17de23ac5a78545132203ec27a83c314d211743f1419b8546066c53841a182f60c7400c90f1098a1d3c8928cdd145a06820cdc019020a14e41d2925502f64114878874f19ba066a822c2a317ea04141d28a5f24aa0a8c18e838516aa2ed432e8545208e03ec4cb4d1187962d4a1d2c2a317e60a8c5389255020a0a8c1d28737174605ec5e78ad50af64994405cbf50cba2d521d2c53902f60a8c00c8ed7063a253c2a5874f065e066e4058397072a066c0cf83a48a974114688854b0a7e2cda92ad25505461fb2945c3cb22b14a0e260857b159d49561518317020a45745d1907d132e152c5aa523d8e961912822cb8912ee15145984d1192de14f44bc459da04e40aa0d0c5f702ea066c0cf820525060e92082c0190efa495408292a702ee0684262874f19ba201a1d2c8d90b3906861518bf3020a4a9c18e83a502f60a8c51a904522c6297c92a87371a2213d41e190a510ee21d445a81a10afa29343f18b849a234114151810515aa03ec91e43a5a54e0c74822916314be495408283a514d22b345f78363132203ec27a87e311d60f0c22ec87522b50e9608292a7063a05ec1518a5f24aa006495780fb03be13bc27a81a3129e11740ba92270bba16e41d2849125163442957d045054648fa953c105208a49549538ec717194a9e953908d171a03ec0b552a78032077c5c64bdf87062f7a94ac97d0afa25ca934d13512c9))))) (q (q (q (ReplayFast.packedGroup 6 0x43e613c917121f222729c6c5131d0944e61699138a7170e7c0955389a26600729c3c34f06a60704967912502554e161cc9090a707131c27791b1a36215da9c0c38f06d94c561bf9314a6ff0814148537d8d9a190a9bdc3d309d906760ce801c9527124454950d78d4e096486b8608a6f31d143668644a6ef4acc93c49618cae25829bac4c526e71d3c0918532a6e3156427a5043898a410a759d155097e3aca874c4c321d14dbe091816ca6db0bfc12392f78be24bda9b5c6ff23a54da6360900ca6cf0cd49b1506f85a241ba9b2cbad131a14fc5cd5363857e08ca932c72b24c94d8613181f7068e0b4c1224ef788f63bda9afc2d1052d4d7624083f6a6b70f248d04fbf8e72162444a46e18dc23efc37148cb9196283450e865d1445232e4658b5326b319845f248cb8cc6232a12ec25d0091313e16b86e0829f04ec0a5814f189d40261279008a6af08141474eab840a3aaa51dc6ab0d4e28ea9aac31306dd4d4e238847b19a14d4630582229b370ce46cd49e78c1e08824abc9e703a6255a7d8c0ad1f614d3e0ff82cd04894d361638308a5ff034c97f534b817207aa9a4c48707ed27b680f83e7130b00340098e3492b7256c4f681cb1309256e0e981d112b504b6065812ca0d7163c835534788d612929a2c58521e94d0e11d809aa62f4ae400e80ef065d4b8e18a931725c54d0607f8ed2a67f122421e48839106188a99ec5f10c894cde71884eca65f0e0444a532d8bc6409643b86028f730c4c2c28381204a0e443dc8f2506dd48269048686a00f169480347ff8ffe15a2836c73720d94c7e3ab81cd0702426a543c5870a7622bc543915492170acc48552f38d5a2e028fccaf106b22b228f3c28b04fe00628eec1b301823c4a7b7c0af1edd3d360148f4ca2db18dc2d9515384c607dc1225107835e13ec9794f6d817a00c40e28f6ca14f11cc1df83e4a0270a4c14782070d2d3e9e0699106926b06bc7d34933a14e404c099491b8bda1a620f6c49d1d9105864a78901126a1cec99b91dd1266024c043803500660d641b08383120a23bc8a9834d06a6241c1c787330eae07b429c891523f2251c8f3916d0ef212e44a5849f0d3e426c0b085850b0609e4476891b11e6441416d83bb265e20228b6c0330062071c996916ca3f324cc8fc8779129547e648a9153120e4c7c01a8033069a00dc8fc864f0cae4c844a051f9922a127c1c791f90ffa4caa8fcc6e7006e00d4018878d1c5e23cc99e86b3243a1a648fc82170ce94cf637986a7042e24f299dc6c30d3124d6480933723ba24cc01a80330062156c0b680dd23ca0d4c18689290706248c7dc893510854ce641d881e83db00cc018816f1d8a07b299bc90106c6237299ac0a700894cce2f89034a2131aa488451dd9202253c3a491dca663109c34b532f8ff24caa996c0fb02cd36ce2c18db2a6570c441be836e9b370cdc6cd532987fe37ca991c58909c54c7e01a803325e31cc43948352a5db1d5c1888784a51f140c461527b8d86413a93aced304411eee1c387baa29711b48a54f2786723c9a915c06b08c92776350922a93a727744e9499b8706266a88fc6a1223d24de39d89369173032c45c4f0980563c228bac02b22e93c7630f90bb1e3a08ca736c61f1cda4512917c4110046010a804c7d10f2a0104002822e918704e48a584051d26230c0088003201147f639b9274a19f1cdc86751db83961ef2862c8730c1141be0608f2ca0bf15642774fb7870a0ba41dd4bdf886a15da3dec57f0982039426e87bd22f92a4e16590ac923307442c285c68b6b16d45f786a9170116d634f86a3170914b634c8e410c9905ce82f821920be085c3be817287fb448463383fd18f11106092916e83eb48641a841a1824a43120b9c173247d067695992c282e7068482f867302e60f4c947417383ea2f7c82f820d1526417c220820d1232068400e80ed20be19cc307890902e6034c0ce852d0ab605aa296c7290e5e4a247db845f0956396c2da852c8883182c2204fb79d3e3a0c29b4d71823a0d4a220d05f041a00740bc905f034219cc106801d01da07d448c829501a63edc2ad8931088205ac0ce84631ca235c41d18e9723f93ede82f820d003a036496187ec9ae305b40b5826304da06746b8444181da19cc220826d01a605b26b8c463034612ac38082d9208924660d0905f0ce617b448c89cd87a6183a48cd05f034207d4339820d0bda183c95e906f08ae10dc48c8bdf003a05cc04d904505fe4c7a48cc2f70d8e1c3a0fac1a120be19cc00c85ed0c1e0f4c48c8b9f0ac627340188035006e09d438681f4923300640d0905f0ce617b430783d3041a489c0188035006e479413a931d0e1a156c0fa89188343417c10b877d034130662f58e968343417c1068d7100322f7c549905f0ce606846b8820d183217ac00c8bdf003a26b407a80d301b23edc5c6856126464b2c82d4fb79d8e1fb474bc74d047a4a92058c0b100e12f7e5ef91e49833417c33981a11ae200647db8bdf041a007407a8e971d8e0fd400c82951b564aac5da8bed16aa2c649638ad507c230648ed4e979d2e0bfc9914fb7a0be19cc0d08b8d01f646340d0905f171a3b1c3a891e5041a182c93d4d71a0be08346b88fb702f62f7c5494fb7a0be35c410691e5152535c6339820d25e2489c0188035012609d421e8703209d35be6b88dc10772) (q (ReplayFast.packedGroup 6 0x3cbc30c8c8505aa026c0d281b9036e325c64585bd1cc64f946444f2fa7be11b41f584f709fa32040ac92fe836b14e432793df08da0f7c64d82f10c2a322489583eb09ee13f464081b502b23cbc095826701ae13bc3239364a2570bc464486eb0c2a199400880b91032206c74988891fea092c12a8f031e5e32140988c811dbe13f419881168ccb4f7c8958c9b05e2185484786eb1912206c4448ff5049609543328c850bf23b7c0fb9274a25702e49ef846d0aa20f9c1f2861909fa13e46428c81192e0b540da84912255154605c93df006211b440d8f1f1de220cc2a893e519124f849f153e5817200c416581b30135154678f8833103221349ef846d0922325c27c85bd27c632242a881311d414f8e05786f1094d4f862de8c970372026c15782d105aa321c64281f10c32094411753df880a10046218e7719294f7612f8046a7a304841a853a19d0a323a8bcc05722f115c60d281ab0352069c64b8c8b1902120c2e685170066034c2db85b10ee615c440351458466388c78280012741199e84482c10c3e11ec359822707be3e4405e8c990c8e250c3338407009e325473b815d1906320405581a70672388a333cf9119321bb4160847b0c3e199c844c251049e3264621900f1f22324a333c6670c3e11ec78f87cf07ce004c8a2500f85e232647fe8c431cce02e49e94ffd815e0b041278fc1880a3bda68bc4571a2d3db601880bd1d010d2e2368f6d19250b8e22b8c8c852707140188617005a12341a58293013a02bc05590991926320c64385d305c632443b6913a86971bb430b825105660d2c64387cb0faa201435c867f0d0a32447b7c5731d3d0d2e24681c500620b3c84c837701723d1c64181a71902149c802908d06964f2c9ab4b4980ee185c12887cb0faa201435b867f0d0a32445a48e9e9d3307bc0f88c87059e0ddc14b46b78dda185c15986b685271bb430b82510566397402b800b190e3a641178377059e0a643ea8293100a19fc35c4e5d856600b471a8ee503de07c414c9089190d2d2612881a50102397424a8b49213e320c0d58fc09693121c01b86ed0c2e09441599099190e1f2c3e887d51e0a3a4c40287910d7219fc5a48457191a403c6218e51009e4f441f984f7099604c464088070672031c08b4e5d8dda185c04081a50566324c1788c8f006e121c72e93dd19163ff484c8c870f961f5441b88051ede1ae4222867f087d4f760d88fc18ae6325a72ec4870dda397422184450cfe12947e0883590c220d27fecc9305e2323c243803705b61bb415986170102089c2b98c97035e06ac6408c8301a63ff48588c870f961f549ecc8050d793ff605c808b0c9e411497d82751da6258a7f3c00100163f9a7f4c6110372123401b863f0c62321464c82b304a23e9c80b809b192602e4621841d1ec23fa46484f6180b211ac7b04fe9891a06e401b8fa7013602e4621863f190a3a142938f279e4e32027d3c2d71eb70eb464548879902428c7ad41e1888a221c64581ad19023e9c0f087692275221e244807700fe06943ba8fc525be0e9c373867f0d260da42528c871fd220c23f5cffd19310bc612d861508060adc377846d05e20f9c9ed881a85e31bbc15b861508da0bc4333c8970d790bc600980070dde0adc05787eb05e20a6430a84030f261f3c4438045045e199c6218c850bf2098c7be47eb8c2a0adc377846d0fd6203c35e479799120adc377846d049602bc20293d919324f7440d8797211e001c02253dd8c2a4f6e43086bca7b30adc057824b080a3bdc1328c84a7af3264139c27327ab0ee464453d38772320a44cc2c308e20fc42d984f70a4e146c3088c97192a06c435e90b310be22629e8c4810066394429183f301a6201a9e7c77b247d4f3630f83bd08f60fb2317c471015209643778fdd009118a63178628a79701940d14b078ea62c1a9e4c1031da5314e4b983631535312e6258c53027e348a625c15118953e6e959905a960f1d543ab8b06888f02a47cd8446a78f46fc5ee53c5834e13f408c534781923c22223c447268d3c061c38f00a67b1b0499e53c39e1a45d400883e4a78306f41bc53bf81b206129dec4c30a0926d61c3837b136937fe20283f918d131d663a840b1bfd2dae3518b6aa4ff131493f53bb862239129dcc8b50fca0a9286ac37b06260e4486a52018b0648027c9c49d0b952b061bd8f928fbf1cdc5604689a62a09e434487dea76f08f413a53b59e4a38aa6f3c64f0816379a9d9c4c30ad13c062c28f0091b71cb446d53b189d60f6a324c23d0c921cc41a7537d8e8a17c49be51f1897a1c848f884f2960b17ac321864d0cde4d3a4a2c745128926ee4eb858113d526e64dd8b050b0a26e24ddc57f0af226ea5dcc8d305064b022cdc4350b3615da4f4c5ed050e40d47c3848b030610f24efc9df13d215fc5dc53af871a161444a53ad8c9a3a1434b48bb89163e923cfc79f11754ea69d48aa6a757193433a53a9879a2a6a9d3c5731cf5444e3568455222618229d2c6b320694e8e2c68ec89de73bcc30053a18f2201029cfcf69008d20464098810a1bb178486e539d81d227228acc6a122b14e6e5cb8a7b17a14e6632e8b3081cf275c07389ae85ef0bdc11c8274a72f0c4413c8372a47b19f491e53958be21a629c9c287051a087a766c7411d994e462f886cd0d314e3e24d9072a273193489c83410e69) (ReplayFast.packedGroup 6 0x50464981b50832323c24792a31f5e322456e825524d105067c88c990f4e32140ac8c81067205046478619080e13f45a68add166e236c34141418cd612143d381591902154409885390496321475b8e5b1ca2321c30884f71f5e1f2c42d8c89034a0504463466b8aa2092c6428f91193200c464d86171cee32543d3813102b2320419c866b109a106420387d11926323c7498e5b1ca212043a588df09ee1cbc3988117018e46b2335cf911932321464d861705821544125826d19121bb433588851e0a203c9b3822f19163a6433f86b68aa332142a88c9b1fea41be7348c889feb3e4464c8617058209443769191192a42a40ac8c81067208cc3ea888b1fea41ba2a8c551191242dc647848f1f5f02e40188faf1f4e026a85bcf911932464464a81b520df395c64945519f22326416580b906121c146498551191e123c0d984fe9e7b0b2c79e4fd3817201427bbc0b904c6014212ac2c9036e02ec018826d1fa604c40ac8c811f22326412a8f77215e12342478c97193606bc27d82c11f7b3ef408c4fe99d0e32427d7c1b71eb53ade24780b9006244641688c8b1f5e09b41538eb69f5f0eb46444f918172399a7bbc6190c2e323c7bb8c9a91331bbc9ec87aa815f326c3778471015e1844157809909ee2264640802b035a33bc64282cd190e4f6c85f4cef835a00ac19e800b1e463ca43e7800f0469002e004800b19dd3da6169900f19093a7e02b81f12292092c127805118852d2637791f48a67326c23d847d08ee323c64b8c910a2632549ca85131d3e41542cc85a51b85050630884f7190a07c464a8c810282322c16b874b035e325c149872f0a3e1932149cc81035e325c040861109ee07c464a814119160b2464482d719361d2c04c80910a663a2400e80d90c6a32641498b49083e310a0a0c2af011606b419e82350fa23a4c08c81410262013c6214f55868e04bc06a92cc837313dc28193e082870b4c00d80d902861cd4961874b0491050e063801b021606f427b82d3006a1ca431c824906623da40a181170f6e20747cc8c8f23f63a047e2913f26da1a3c6448c910772429c64193df213d050e6408143027604fc64a8c83188606e405c8f550a6d3da60de834105a607fc1bb82970d22448c961818c9c6f38dc7148c8f0c2218cc1f58ebd88163262710c527192d1e861bb8f47006e07142469099013a1e8464480bb1886388477e8c849c43390417c934f219a1d341a0863b0e691e861bb8f47091a071484c87a119223a142b98ad30a4a063434a8ebc8f43430c1bb8f47091a071484c87a11f5e32523d0c02b06ee04f43d0818f23be422c2f892da93b313dc42d884d0c2e3e4464c485b8fa23a4c19c8118909b0b0419c82328023004400981150f6608ba3e4c81910363a4c7788115001e08ba2e0c24b1cad153e419882f1e1e4bd2280c6110c321b8c37f8c9889ff00c405d809a84630ebc64541f3880a102464985cd1929075e4268c970a9e13e464a815b190606ac27f85011e0a090c1988131005202741d78c8b068e321412980490f2a1e643e4883703ae21bc005822c83af06ac04e808d0112021c5fc8bfb05663d9c1608c930b8238840eb84a3076a1aa42c58895117e228c0f986f50c3208c2426cc970a9e13e464a815b190610144ec454f992e090c014809d10b6153c2028c93213e030c641884d191206ac6488059216e3da415993e51915216e64b885b0b76078c64181ab0b292136407885b048602342a783ff080a102c6468c931932030c729845709621bf46448565087e1b9c64d867f13460adc64586b9068e187c642454f8246090c409854f190621344eccc9301864f52426c5c11669153e09881c7213e077405f81e302b610146448c950b7a13e44ec914b228e0f9442683b30782440c2a74f6983520ad44374259991209640e38039018a05c404e808b234e00142b8860d229232140fb826524ea091277ac40b04be0f9c7b480488697015c15d8f22848704840198131066211a41a58c4327d632549f78243191e11ec9f68c9b190a0b5404d4243824611a41fb803302460d2c9f581711fd2324c64a8c4300f6048409883311dea326c23b847d1922325c9d090170486321277ac61120de18fc3188c87190a32643ee8253083e3bd27f4c07b010211b4235846f08e2323c6488c9719364d245498fe919114fae234812327d6324c23693f187e2323a9f5c469024604841f88c8f08f211ec64b8c9b0b9a1da42db53a182464fcc64b93a1092a0474090813106624fc464593eb00663cfc84f93ed19294fce23c93a09ecf0acc15c8c891ece321a9f8c123024200cc234847908f6325c64d87751d0216dc2e693ee8697048c0ac93f119264fac6458e51191e11ec1a582d719354fc609193f0a7df048c9f78171017a324c9f8c46d08d6323c7428c90a7df01ec040909f017e11b4235846f08e232246478c91192e326c7f49348a7db01ec0418469081211ec64d809b05a20b2c6438c8903e2093c1168ef59dea01229f5c3af19053cfe0ad8f3ea7d300d49f3c1f700394d2e09881511e7e32520dcc1650ba206e49a553e5868e32129ebd3df1906100c9eb53e1825e3202895d3d519053cbe0fb8263048d0d2e23c834b192d398e05480448ccb0ad46454551836a32540b28ea0836b02e49ef803108da00bc332800d077e32440da85510916))) (q (ReplayFast.packedGroup 6 0x3adc1d581591936006c5a881a504921b3c04d86331932091412586110576323c04180790f6e3a4c40e87950c62100c1f38007008a454c62146319926427c06180bd190632246218139081609720d2c15919360aec64783ab16a2020c0638eb706620c840d286110c6618e436686cf0c7a326496180d7099e32042dc8c97126a40543db8c91103a1a4c7ad8c8708061bb464941a586620aec6478b5100fe01e415780c70036091c12590cb19120ad464583471902069409f81131d261e540248f651d79056615d8c8f07562d440418079055e006c35982c3056e322c644815919220efc76f834719024034123826704d2310c64c813f0c2a3bd20acc2b719120b0c64582bb07562d44157801b1d6e0564124824504d24df41d4415987560af46438695056e32241618c8b0d660aec6478b51010601e41a383491902432c30886430c6205646214631827e402c8da8c8c85770eac5a882bb1922199464d82c30c62322a332c01b200618fc34783211ecd18c615780171d6e0aec648848701360eac5a8801b057a0adc3188c8719121a5485786650492091432082f9051e480c7678f5502ce2e32332c2bb1922121c1d582bd190e1a541908e7685772d4433282bb19160d1c74a8f7519360af415b914a9eeb320431f90ab099a050a15dc32107562d4416182bb1936321c31f86911ecf4b0c8554ea9802e02f47ba4e9596a23b3c2138e95193618fc7cc4e958756006c35982bd209e321c14382228ccb109c1d58b51055e006c124900320190eae5a883ab19360af415b8c8719120a9c75443ab96a20abc063801b0cca121424784910916324c6478c9719220eac12483311ebe034c6408503126a3a548534f5f880a4f5c62143ab96a2005c1d5832501b618f21d5c6650dae18442458c910922325c2478c8f16a20abc063801b1d6e0a5c64382bb19160eac7af8331202a3202332cb51055e005c00d8eb70136199414b8c870562322437286391dbe036c96d46e58dbe0bfc1234665855e005c75b809b16a2006c19280db0c7a092436f82470dca0bfc1cc8665191118f631c863c96a3321415f82b91916321c1bb8c850566322475b82af227a13fc62182bf1916005c8578c831ece324c15c8c870582326c041807900360a5c34883a1207e0c84961877516a21b3464b80d7215632049478c8ea27b321415f8c8b055e3adc89e83a70572321c15f8377191544f61608c9b0572321c1598c89055e006c36982a705213d9e1608c9b1d6e12147b346ed8dda0ae46424b518ee21a4439a4b418b7a106c5a0877b16a1221630b82c104ae08bc3ea880511091ec63428c8685df1acc0f7801b1d6e18442f982ef06620c7c5df874d0482148c3228c8502561ec416082350262310c78287911ca2324c054922f191a18341ec8e8508c50bbe00d8eb7025e0bbc3a58e88a00311c423d8c93118e323a7b6cc831d6e042c0d390010226059c645833107423b3c5c64f3f875e02fc641402d805a015c0548253066a3ba43e790b50696325c0d481ad190632040698f3f26963eb464a4f43858a3d0a796c24f26693c6e1658f2c808f1f54782881d0f220f9c00380468f43056c78d46679e8e44e213dc2bd04f508c62a780b9190608c464486671eda3a62333c0bd00a2098c6478c9b1912199c6424231806202e46418fd1046117068ba83e48a9f123405c8c8300623adc86183f109ee144c2938c9519021704642863f0c6e326c64c86310a9e324c05e93431cad153e238854e8c633adc15782b723e9153e0d3802b0152170c37584190a9e129a2e0c48d07e2149c640851f09ee430c30880b9190600c475b85c1192646a405491df193218ac318863519360b0467787a11916092c1ba80d900a24b6c0c6808b2279477e8d485c11926123405c8c831d6e477c3d082af056647d627f8c888f43430c308848d07e213dc2938c81034e46e464580a922f21e8464351a98b82324c05c8c83091a0fc42938c81034e13dc8618611010611c464d91a91932477c19c8fbca3730cf48dc9362a3bf094483745c18172320c24683f10a4e32040d384f7218618440188eb7017a170464d8f6d19160cf404d811905a21ed464389d99de21f722e0c0b9190632040d385c113b1452628d8c80815302a40569148a35b094c3c151a7a352326a8c8c3b119053d0e1538f428e0b1c1425c514b9912365c64340ab812e022425c40a78156029c8a4cc830172310a0d2c1a5188544fe1308c88a2330fdc64741a5817206946415103827e310a85bc13b190542a67818c429feb1edc40e83ea9f5f3a5408c4f91827e32027bbc47b08fa11dc6478c97271a32427adc50307d53ade0de8eb69ceb39d46414eb7846206cc6414e998762322a182c2a7060939de96183f09ceb0ec46444885858211a435e485b8c2a102c9cf83ea8dbb184436e484d9dbe32223d3c347190204fc77a46ed85620af46448c9b018612147ae46b78816095c30c8c5c8cd73264201813108da32042a88c430152059c12f80bf00921e4440981b31eba432c3088f5107d632442818489192d154605d826700a1101e6418347046109ce1a38f5a84d700d41a2873501ae38c4268425584ce09ac64482f1193106d605c93d2834b099c9ea4159817209cc6414141866e320205ccf770172050473a8c94828319ac6428f9119321e9c0ac8c810672) (q (ReplayFast.packedGroup 6 0x4e464185d10696324402c8789022a1844123408581a632040f2810f0222002c64b814101b603640278c8f00560354063801b0c7a1bc42488249010a3a4c73b87750e920d420f2c1a50016325c0a080db01b2034c64080d5018e006c0f28c430172320c0d38255193618f4378824906623c2212ac0db009e323c00b801b04aa091412392db0c5a32642a882f1191107960278c8f01a6320427e8c9509ee06940058c9702820354063801b1d6e0cfc0f281a7035a320c64585d106963244217846b011a18c42d7864183060e9a318cc9b0016325c2e881a501b603640278c8f01a6006c75b87730e6a18c4123879703d609a433546319936013c64783bf034a002c64b81410c2218b464c87a705e22132235c4f7009e323c0698c8109fa32542178c9b01b6036400b801b215a42f464487970ee60bc412387350c5a3262217c4910eea42f21a5c489274d0cfe0278c8f080a002c64b8eb700b200046488043091215cc21e87990b62111441b85bb094507960158f090f561e94198881d000e092430888bc834b002c64b8141009e323c0698c8100560354063801700363adc64990170906320c04d81a7017a310c09c81a509ee13f464a85cd0b6215942b98c9100b20efc3d1886f0f4a20943c88023085e18c464684450fd506960058c97009e323c0698c8101aa031c786881700b20ffc6488c8d0ae6394a0a0c0171d6e0274054809b0906324a005c00b190a06941988141014e21320a0c141034a0cc400d800b190a0b4c12480db01b218f48458c8700ae326c308824501a632040d7804f191e140c01580d5018e005c78687ab022a207464988cd192204ec8ee8c82834b002c642814105a6034c64081af009e323c28180db01b20354063801b126a1edc40e81a51e52015c02c800d190e32441f683770c22478c124869506921cd20d2c04f191e006c05381a5067e32241a58c9a8283002c642804f191e005c00d8eb7191605040f2809d0152029c6498c891e360b1c64d833f069718543088c9904d2091a0f2cc8b009e323c06380d31902050449a87b7103a3c3c0058c85035e140c06c802b01aa006c794834b001a321c1f682cd0c2209241a8905b0e9224aa005c6410d2632240278c8f03ca326c30f846b01a632040d7850301aa031c19f800b1e5111ae0278c8f01a6320406382c50592321c645833d08d624d20f2c6931912034c64081af009e323c28180d5018e3adc16581a50de23c3479486ed02620cc419e8c83191602fc1d0817703c91bc600d805700b2321c3788c908ddb1a4c64482cb034a034c64081af009e323c28180d5018e1eca349c0d3190206bc0278c8f0a06035406380a70dda310c05c8c83130a326c34987b382763c32349c01b00ae01646438c910f661a4c9af4985814e034c64081af009e323c28180d512db187c84486e48f670ddc74c46ed814e1bb2378c48b0d260a5c0c184428ddb034c64080d5035e3bf2372d01f130a0fb219fc04f191e034c64080c7002e3adc04e80a90136324c241847f192e405464840d78ba207aa027c33f009e321406c80db01ad190606983391901013e0698c810672013a31fcc8b2132321a2a7c0d31902005c75b854e867f0cfc2d9454f9fa2030c6458f5d067a32121d5c377190d0cfe027833101a6320400d8099049208ee19c8c84809f08ec2468c9701a6320423481af0902324c05480c701aa121c64880591e1204c4046804f220508ee0698c8101aa3adc1f885b309ee184419f8c930756310c05c8ea9017a320c028804f034e092c11d81311f7a32121d5c3ab19120fc426684f70b66034c64080c70a9e144c64b81af02363a4c09f80a70c22035480486e48a9f0eac64480a70b6618441f884cd07e6034c06a8c950a62428c31f8e930f2a402464286371932107c12e43ab867e324c2d983f1002e3adc1d580c31e363d8c299433f8b6618441f880d31902035405486ed192e144c64a854f1886190431f90a3083632243da8e93067e3bc43ca8c850086001411a454f8172153c09e8c828c830fc43768c970a26325406980d50c7e1ed474990a31de2106c3ca86410cca3212376c0a90b6618441f884cd09ee034c64080d5018e06bc2378f2900161b9664280d901ad1906053825d22da326219fc01b1d6e0eac1638f5d118e400419f8c92808b19040224665849e3cb4320c005045918fe0698c81018e13dc28990a3022d18d612b8fe71c450eae0698c81018e0eac16382c9058a32146458c8707e216cc27b861105d611ae3d987dc8757034c64080d5018e005c75b809b118e13fc04e80bf1926310c6418139034e044c7848e9300021e5402180d901b6107431a8c98867f11ac64d8c910c7e1994372414181a6050215dd3df1dee310a157c2531885094675b825104ae322427f8c4284cf1dbc39a41a5802e3adc04e80a90136121464941599cb6324a08ac47b049609546218797080a09a419f86151931035e31d86410e69035600d82af16a2056464d81a50492045464080d501ae18f208ac2af002e3adc1d581591936006c5a881a504921b3c04d863319321b0436682450576323c03f80c70dda099c621813f1d6e37ac08a8c9709ee13f42db8c950ba23db2133c0b904ce02f40258c831912324c09d86f1080625b273bceb7126a044c08d8c9709ee13f42db8c950ba242da376c2af002e) (ReplayFast.packedGroup 6 0x19a419385f9021a088208dc00b1d6e04ac09484f70a4e0cc464b839313460da408bc5650319045664080a719120b1c64282570596326c30b82c9191602a46498077027e46e427b8e5081ab310c0528c8301aa321419a80a7191202a4649807b013a092c75b80331e36326c30b93670fa21f543fa881d1116035c17987a1192a054420f83670cd2011c19385f9191e088c086c2ef1cb5035e75b809d0152324c0538c891e36326c463809b191e11fc05d83bf19210356053913e8177102c847408581863c6a01dcc430076013e642803f80164fa201dc07b0102020c77e401585aa0b5c64288c11915002e75b801701a632040278c8f01b2036c005846908f611e4239846d1936325c6488c930ae6110c21e868f0e6a1dbc72a913b1906173446c8c9505aa0b2c16b813d190a322464582311182310a005c0d31902035406380171d6e002c64b8015007600fc64d86f10922026c0428c93213e3e0c05e8c831912310c09c9194810b00ec0058c97007e326c3788141002a034c64080d5018e021464181a70f65021605d803b007e326c378800b192e050400a8085190a013c64780d3190200ac06a801701722a4c9ef8c4319123ea406b881b103a3bc43cc8665021a012206bc04f191e021464293df002e00fc64d800b192e2a4c64480bb0172310c485861101a6320406a802b002a00ec0a086f11f523adc248809b214e0f9464880130ae6078421e40bb807e326c0428c850016325c00b824b0176320c05c8a931886093c64440bb807600fc64d86f10016325c0a08015009e323c0698c8101aa031c0d388c3022e3c3201fc00b192e00ec0a08015009e323c0698c8101aa031c00b8eb7007e32247c18c9301ae092c08a8c83034e230c62184ff017612247818c9102620164786411581ae092c01d800b192e005c01f8c891f06324c00a8085190a03540278c8f0c3e42b405f93df09120c041848fb319221b9c40d8861054e1ec435c40d78076002c64b8017007e32247c18c93009e323c0428c850c3e050400a80d31902035437281a7190602e415d403f809e323c0428c850c3e002c64b803b028200540698c8101aa005c84486e5034e320c05c901718863ff4649403b802a0214642804f191e034c64080d50076035c01f8c9b0c3e33bc64582c9059e322464390891ed21f2c64987d5103a42ec9e68c911ca6323206bc099002a0214642800b192e013c64780d31902031c03b80a9014e324c644854f05960b1408d8c9b190e1ed430f89d8807f00540428c8501a6320406a80c705ae0b446458c87035a0cf47b5403b802a0214642800b192e034c64080d5018e15cc6488059007600fc64d82d7191606b47ac403f8076002c64b85731922159400a8085190a013c64780d31902035430f8cef0866322c34282cf190d00ee04c80150016325c0698c81018e01dc05480a7192632242a782cb058a046c64d8c870f5e209408a4015810a32140058c97009e323c0698c811d6e13dc27e8c95002a02a405381411926322404c85cd0a9e0b2c16285b11936321c30f87dd22d6045200ac04f191e034c64084fd192a13dc0428c850016325c06a8017002a069c0d68c83191602e42178c43193600ec80b8c9327be094c77b403b8ba2022c04c8e7b02f2465a00ac0d3190202146428339002a322c0278c8f01a6320427e8c9509ee002c64b80d5018e050c0d28c9b0de210bc85b8f08802b013c64780d3190213dc0428c850016325c01580d5018e0cf40a181a519361bc42488f230f463c243c987cf026200fc30c83e107c6326400a804503c900560988085190a034c640802b018e092c11480150076035a01fc0d3190203540638f09026200ac79187cf1e3e0214642804f191e388c11a8251002632641f3803f03cb09c462141a582860214642800b192e013c64780d3190200ac06a80c7002e187c0d28f231e12388c78f87cf0262422411a8c8900263e0c1f38c93080a3a8462141a5809e323c0428c850c3e1acc0058c97002e3adc02b80591286321c64884890ae6110c04d91a30d2a48720a1c085190a002c64b804f191e3adc04c814300ae01646438c9105a215cc2218c9b0b721a5430f921d1285050e0a18c890116021464280d3190200ac06a80c71e463c243e78131034a326c1688c871dd2092c12790a8834b013c64780d50c3e42241194143810a32140278c8f01a6320401580d505960b1464d8c870c3e015c77687dc822f04c406bc0531885021604282c719120b4c64580d7232104560278c8f0aca15cc3c38c9081af02141668c8700ae03541638c89014e034c640802b05a6322c0d687ab104e0b5464d80990016325c0278c8f01ae13dc27e8c950ba20d2c73d8c910aca1e1a06bc0b9188602141638c89014e034c64082d3191606b41668c8700ae022c0058c9701aa031c75b8f0d0262035c85140858016325c06d80d901a6320406a80c7002e006c75b8141010a045464d863d0de21244124809b06623ca40d68c8b0eea050c32091a2822b02140d2800b192e05040278c8f01a63204063801b04aa310c20281150c220fac40c881d1d261e640f28245066204fc08b41e5809e323c20280d31902092c09f8048822b0954621804f191e006c12390cb0f2d02160d2800b192e05040278c8f01a6320406a801b09ee13f464a81e5021e021464d82551886)))) (q (q (ReplayFast.packedGroup 6 0x1241168131067a02ee0958c80815311b40da8c43080a00440168c850566093c053800b1d6e06b464080a9045a1f5478287911e5a01240038131025613dc7f540a9805a0cd464240a59e3e011a016c02d05a6322c1d6801080f306e497b8d16805b00d475b81e5013500466448011193201e40168c850c6e432a016c1b51886094c0528c93191201e401b80bb036a310c75b8159190e1f2c3e68f050fb21e44054809b05960b2464d8c8b08e200b2054c1f10152322403c8099090e123c6488c9b1e8209ea0acc0a9014a324c6448079006e004464c81b518863adc7b182cd236a121c3738c8d1922008c2088446815332240088158814b32240088c9904de3adc0088c9900f212047ae8c85006e3d8c64381f10e1601dc64d80bb06120c0c1648299191602943e687d10fb2217c13d8c911d0a13dc7438c9b0c564e5484b8f6f0aca268c64b40a5836a0a9c621407980223264054870b00f23214134934c80f3004464c80a90e16094464781b51886029464881b9191a0ffc647801119320944054870b014a32440dc8c8d077a01dc64d827100f106e622b84b4814b323c00880a900ee326c23d8c990e16094405d81b518860efc0dc80a519060abc1f3881500f21f64125830906060b1414c8c8703e209ea03cc47b1cda07c403c42af836a310c20484b90bae32520dcc059002202a403b8c9b0582323c23d8c990e16094405d81b51886002c75b82710f06102425c8c9503e6175c64b8c830356388c372833103710a9e12987ca8153323c649846d036a310c20280a904a202ec75b8f5d190a0abc15382d5190d0a9e16282a7060d0b5615c91ac859b0b1418242af84a23adc7ae8c851926323c0088c99036a310c37f8c9b0582094c0da8c4301523f02138c1b5055d094600881590132094464c415984de326206bc4051cc502ee0088c9904de02ec64286110022326479e8c9b0c3e323c0ac80111932035c16282518e120c2208dc41b0b7a3f7473140d78152004464c8f3d193602ec642861f191e18447438c9108ee016416081b51886321c0f886850b660fd48618301192e0a6434d827b16821f6c64a9137229102ee30890ca80230044308827100223adc30b86191936323c1658b82802300440da8c43006e323c205890f002200dc01a80330c9e236c5758011006e00d40da8c43191e102c64280330f5a3202008c1b51886097c1288c9b0c9e06d46218eb701ae09546428647058200447b1809b190e02ec16480570f96322c3e887cf1e0a200c42f8791059a0124098811b1902428c0d6833d1eee18d2166c1b51886107c64a8db51eee42d464b42c7826204a206bc0d704e10aee100824681af094464d81b518863adc1608011013602ec2d98c8f08f600e2008c2c1036a310c75b809908d2004401c8c8f118e12342438c93192e3244375841d1ec222140d881f1058d00e62058782802306d4621800b1d6e004406b8039103604c47788fc3025109460da8c431d6e02141658c93013602a4234848f091612446478c91192e3d4402c881b1e3e3bc412882bb2196321485a87cb058f322c64383771b2d0aee0da8c4304ae09c68658c8484a33adc0428c93036a310c2458c91091e323c7a8881b1de23c7c02c8491192e11a405482cb0dae0944642825580164f9a128c1b518863adc85a86b719160cc41d442319c42320205cc46d034e04f420084fd017200349e140b9827a100405c41b5836a41ba05cc1a709fa1702023c46d07f23e5a022cc8f190a0acc01780a908d202340058eb7201e326c24584911922325c02c83bf1ebe011c4f687a910de3c8c30c8ef10f223c7c64c83e503720cc40228e671885011e0058eb7035606bc6418c810172011c62190a7103620747788799009201140988142845306ac64141e583ee002c74841e19ff2325a0d2c24f0566029c0058eb70f261f3c02486650262428c0a1c331025105060538115a7c6129c64c86ef234d035664081ad110d01de03b8c99092a0354086d09f2255035664484851d6e03547d3809b192a00c40198037188605b48518c8f0812235a06ac6fd090a12e464485d727a501ee7938c4280f33d0c64340779932121406186fd00ee175425c4077993201dc0188033006a310c640816d190a09bc67a40779d6e021201cc033014a320c01c80a7191202a4649807b00f2027475b80bb1e36231c7b880d71936323c64b881b0c2a102c7788889008e097c42d8669000a17e41178c8503ee098493a8ede808f002c75b84f709f204ac0ad8c948023029c64480a919263adc01c80bb118e323c205807b00f232047c880110a06325c7b8803504be321430c8339008e08ca008cf911902029c64480a919263adc01c80bb118e323c205807b00ee01e406a8c971ee2120c01a8c8504a2186400887c907cd03567c88c81014e32240548c931d6e00e405d88c7191e102c03d80d501ae3d6c01a8619190903562058819103a3a4c3cc8deb00064f7205dcc43014a320c0538c890152324c03d809d00163adc04c82cb058e0b1464d8c85190e185c12b87cb0faa207406a8c8f081602ec7d98047077e0ef427b81311922323409584572146175c25940d59886029c64482c7190a095c1658c9b0c2e0b1464387cb0faa222c3e8885f10061fd41648c8b014a320c0548c93022a046c098815b192a0cd406a841f06ce) (q (ReplayFast.packedGroup 6 0x322415981b51886093c00a8c8f00163adc097812b048604c41988011013a402c3c18233228a00e464684051e0a01f464c909f0f220964641402d802a323c0058eb7025e04ac12181310662004404e81b51886030c64984050046322c1a38c8504a601243c88f0503ae3174008808d0116187c64d87750a01008e79f8010802b004404683f0802306d4621800b1d6e00440208c8f0046324c02c802d091a123c64b8c9b035606bc6418c8100ee00540f98c95083616f4317401580b20104647802d091a325c0d78015190101de02c8041191e00b42468c97035e32040da8c4300163adc09881510256146c64a402d805a01049f8402d8046324c0208c8f006e06d46218011005a321412780a71d6e01dc6459099190e01ec30887cb1e0a1e44040851b192a05447d64081805a321475b8041191e00dc03b8c8b2132321c03d8059190206bc64b851f0a260a4c04d407b808201e62d98c8e802b008c64980150082323c0168c85002206d4621851b0a4e325464b841b0b7a0694419814080ef01640208c8f035a06c4118405980ee321c0118c930082323c01b80111d6e01642d9909901360fc464582d1015d01660118c93002a010464781b5188600440168c85049e029c247848719363244377805900f60fd430880791cba322a03dc4f7002200b464282b3014e06d46218029002a01046478487192201643d5880510c6093c0118c93091e326c3778ee50532123464b809900ee321c85986bb192a19fc287851926fd01de0118c93002a01046478011005a321415981b51886093c053802922f242fc30888611d0e3e646488c9b0d0a3eea011c0150082323c01b8011005a321415981b51886093c0538eb70902008c04d82d1190e01dc03d917880ef008c0208c8f006e120475b809b05ae01da011c041191e12047e480231922326c0208c8f09023adc01b808100ee42646438685005a32140f8801500220acc0da8c43049e002c3e587cd0faa1f64412880504fa1ae41b486e7096a111408b84308103008c64880590082323c2408015006e00440168c85056606d4621824f014e3adc040917900f218fa040c041191e01ee3088e5a80f30054008802d190a0acc0da8c43049e029c014800b1d6e38d4711800506620cf477182c7190101de64584811d6e06b40d881a91902325c64185271ce2174c7c740238082323c7438611005a3adc0208c8f006e3c4c00882db00460b646458481002a321415980a700163a141f984f719de32042918205003901160da81511885008e0208c8f0902005401b81b5188600440168c85049e029c75b9099190e3944743861100f21f2c74f8c8d1e0a008c3c88f2d082a325428d938d190206bc64b40158082323c03b8015193611dc7f440159d6e0104647803700ee326c23b8c9108d200440168c850566029c0da8c43049e011400a80d5191642642998e8480ef01dc64b8011005a321415980a7036a310c1278045002a03546458041191e00dc7404077802200b464282b3014e06d4621824f008a005406a8c8b0082323c01b8eb708de11f423a8c931936324416b8f12802b011464084690082323c01b8011036a310c75b8f77193601dc64b846f08ea324c6488f131d0e00543658f45190501de0208db5191d01160208c8f006e002c75b8045025204ac2918527192e11bc64992b324f2396a022c041191e00dc0da8c43002200b4642824f014e002c75b8131048604bc28d8527192a325c237847d08ea324c64d8c9100ee3c4c20f825d1f160b443c88c8b1fae321a020c00b1d6e0104040807b015213dc0958243025d01060168c85008a324c0ac8011056606d4621824f014e002c75b8783081232540f28041066202ec640812f0252145c0ad8229192d02ee020802d047501060f28045192606d46218011014e00b464282b3049e056401c807719361e0c1ff8c8d04661f54402804101763c74648847f1a2e06e433f8fda817704c40058eb709ee043c05d4041805a32140228c9302b206d46218011049e0acc1198f050f221f54402881d03ca029c01c807719361e0c2048c9500163adc02080070ae20fb464184f703e632040d78c971ce21b9c35e41f382b604aa0f2c02d190a0114649815900220acc0da8c43049e029c0058eb700f602a427b812f02560cc4098914482b3187c0ac40a980f600cc0f2847308f232440548c9683cb01146498011005a321415981b51886093c05386e512da056630c8077193502a60228c93090606d46218eb71e2602a41ff81f305c612ca054c045192600440168c85056606d4621824f014e3bdc64d807705a2186464387cb0faa3c1440e879107d2001c796407b802200b464281b500f501161ef8011005a321415981b51886093c0538eb71ffa0114202846d19361e0c3088619193202a464382d1013600cc6408159119e00a44378f231e9a3ea43c887cf000a0124088822c82b306b40f28c8a815300b464281b51886004412782b308da029c20287830c3232643088ffd19360f7c02280a919160b5c0ac81e51fbe32020f2c1af192e1bec7e24159805a32140f8805708da06d4621840500220acc12780a70052002c75b886f1e463ea43c887cf09ee01241168131022202ea054c02d190a07c402b846d036a310c20280110566093c053802900163adc054886f1e463ea43c887cf09ee) (ReplayFast.packedGroup 6 0x7a404583a0809309e402441e189923e820ebcf7b25be0de20dccfd9121106d618a927883630e04825917c834b03340c3415b899e39320acc74b047a3b64399873125b505462e391ef0acd050e1c88e2b0f1e0eea005c00b2396050c5f2414f95ba0d64547414d801e080c00e41438bf2472c75641418bea00e209cc3771e8d04be00d821e82531184301411b893a1bca08bc4c51d2d0456090831d2409043e3638fce821b0f348d040d7862a416c092801c81ab02ec11e8241003a03bc93a40bb862a1a0a057c58901ca4102054c1bf1795029e5fe8bff2421020635386510bc21bcc87e860080fb15f4351842d205a43a203dc0c31cdd01e60a78c4a80ef0e2c9cb40718ef205ca02cc4c526f5015e2aa9054809f0e34358845280931a7c95b40458d6a195c37940438d66246a020c56109dd00fe25f83cd0b0e136a01ec2870d3900ee00e85f5051a00e621c869c805b01b404580b709760a42014c9bb0b1216145c940238556462c5c9401588be1194009c0b700d900463aa87392505003e3988729069d003635586b50bca1a22005cb47237a2d4a003c6db0dc6122c34e4005886e4032001c45b00e1000602780030002002c15f82b91916321c0d190b08007004405f8c8900020acc02740018006000464081b50075000e02781b518860004640813f000e3224138800300023204008808b036a310c75b800d000a06bc0d38c971906427c00787911e0a004c6478ffd19363d2c3ba8331074e3ba41d540138022000464081a7190606bc64b8271011a021c0059019003a07bc744822f0a4a3e7a007c011000232040d38c83213e06bc64b809d036a310c02493df0836323c6da8c94800b001c644827100023204008809d011a06d4621802910de3c8c77190490f221f3c00284f7009208bc1f08611223100360008c81002202740da8c4300ae01f464391930fa5001e0008c81002202740da8c43017e320c0d38efc800700046408011013a02340da8c430052322c0d6800d1912030c05f8c93190604e40038c85067a192c12b80031931001e0068c89000e3b7a006c007036a310c007824f001a07dc642400f802202740da8c43005200046408c8b035a008c79187cf1e1e21bc3c8808d007e321419e864b1c46199400a80130c2200f400780d705d6323c27b83f680470044043800b00ae321c0fc801c802b0cf4116400d8022022c0da8c430496093c1228c84800f322c00880870016001c642800d00ae321c0ff801c80270044649909f018639d2006c001190206b40da8c430662008c78b8c88800700344378f231e121e443e78003001e010c11a84050c2201e2006c0110186324c0008c81013a06d462180570012321c08991b51d2632343ca922e800f0004113834c800300440da8c43000202fc641814b002632140038f05001a0cc401c824b1dd2321c01680150e9e0ddc6ca4039802632140da8c4304a60034016801502463b3c4b1402d802632140038f05001a0cc47748c871b2e0002009c00d0022000405f8406801b00340098c84801b3adc00581290022000405f8015036a003400388130022000405f8c830186324c00a84f7013a06d4621800b080a11b47d990a707d6326c64886110c3232649b58c870572205c0d581e080273b7c000400d82e2146c64740078022001c642808704a9001e3c881b51886094c0088001017e320c0618c93002a02740da8c43000e325428d8c8f080a052c0244007883605340244001802a0004647851b192a06d4621800d0836001c649400d802a00046478527192e146c64a81b5188632240168c85002202740d28833000e324c23785bd0229001e644801101824f4a000cc89005a321415981b51886093c00a84f700021e444098f050072001c0ac822f00260fa2003c00d192a005427b80010f22204c01c90a7191200b464282b3036a310c008809d049e3bdc64d8f050116021c0058eb717f22fec649846d12160f94310861d000e004c1e0822d066200740fc8c8706660cd44568c8b11263d2c3eb8c97213a046a006c03900021e447828813191200b464282b3036a310c127801509ee00440058eb70a2e325c23c800d07ca056400980c5045a056c0a1403980021e44644802d190a0acc00a84f7036a310c2028409192632540ac8517001a325a000c1b5188632240168c85049e004404e800b1d6e00040948131009210140864001836a310c644802d190a093c00a84f7002202741988001192e145c64a8409008a0122000c2b3036a310c127801108f200040d58c83213e4f7c06b8665000e3fac3ea4001802202740da8c4300521b940ac8c93080a3ea400080d6805b32240168eb7001609cc094402d802a0044043800b005a323c291852b04020072016c015024604c4008809d011606d4621802d0f2207dc122824b04ca3af4024402d902600540918c8909ee06d4621802d192e11e401c82b70562326c71b8c868073004404586dd001b11e44098011013a06d4621802907d60fb4202800d213e08a4437402d802a13dc008808b036a002c29085291ff2080484f93df049211b430883ea802b002c75b812f005a322400a8273190900560168c89002a323c0058eb7025e04ac0988011013a02340da8c43044e093c01c861f02b2326c64980c5080a078c0ee80490f22075c2db87750e9236540c24039805a))) (q (ReplayFast.packedGroup 6 0x9143a680bd011a02247e9805300620d1409187d30e6a16e62dc8e310bba24c21f6ce6905860af415b8d2b26c236921dfc08300fe0cc427e81190f6e20741f683eb077e100495987d30886383c15e8db090bf20d489c47a58f4a046205cc1af0a063ebc05c485b834e06b46b6484d9bda113466b48379afa113465c47d58d2e1f5241ace3b0fa60692413c4a7106a1af623882b70dde1af2412ce0323ae37d240bd16f0339204e17082ed14d9200e39b8739172d1ffe71884f28feb0ef401747eb998e358c8088d008f531ea46b347dd95ce0d7450a402f805e11ec79047db8f0205aa3ecc74d0faf0c541a845b98b7216c2008c38100211f568f182ac8fa71cd43e8c4cf00391f3e57787cd86ba28723e5caf707222c5a3e4c99906ba26ca224c2210bd6279a100c449040232942268d50827b069c09e81128f6b404467e45b98ef616e23d9c1f7238e1ec698b82208f5f2bdc3d6c35d14451ea60568dd08f4f288c17489fe894f11c437784a68f4b11ec7fa47a38a4e13f47fa404d82aa032c026812a8c6b17b431a82aa8f4313a473f41e3807a122c81a40c58096078c0624799932a0d8c56847978eae2c623cacbd9176614ec5d047938bea0a1434c4791850e0ab23c7ce411dd60d3a3c4c5f50a651e1e0cb82fc8c6f18dc73e424580a2022c12247838672350a3c0c03127111dd626585308ee72d5429e8bb48e4f11c45a4470b97da2fd43288be68e130c5476987350e0b13a41ed46ff83ee088401a934f1da6007407b83da8a872d0c2a1896e8dfb0a1c48d46fb8f76161482546f1870a1abc17081288ddb0e1c92646e592f22cdc2a68ba68dc31cb439886448dbb01b423146c780d6242235dc6bb16f61ac453146bb8d5e1ab452644d989b2298c3528be2884314f47529339084108b611688650b891ae635488be8d6f194c2f0935a8d271504261858f1e311a3e2f083cb09ed112e353844a8d1b07342a487bc83df1cdc35381ee8d131cdc8ac466b893e2a3a008c4c10eae004482085bf036119a635383348ccb127437c464b8a66015a324c4270575049e2d981268c8317b439a463f893e3c02317c62f137918f63bd83a68c6f430c8b746358da24032318c58909821ffc9aa409fa566027a317c0e915fd18ae104801c813f1d3c7778f9a803f027c00f40e78c56039c07280e3154d18ae4bb895901d22592314c8e5135d1886540836312d1187e82c8aba8c3b2c342c289bc8c330e449aa46179f7e219c39c83c70932151c10185cb0322443a30ac1d12689175e4d7836312b1175650e8361158916a67fd85990b51174e26585a50e8e401429845d18ba22624350898e8ba31a9c34f89868b832f640e889f88b7b254c0e989c48b53132c802852e8b43269c5eb4571a00a446a2b3c98b06c62b122a8c77915ed153e21692ac8a43130c5f085208a6703c400e452b823a4dda294c6ab1529064e1c58192817311e47ad40ad815a02e2293c13d278914962c092608807100c6ff45238d4a4c52290c57d21d1146e3978a30820b17e408242cd81860b3228cc1551d39145e2f893788a2707f49a8450f8aaa4dd209bc137220d06ee0dd8ee68a0300c440344ff870a2ca227bc739116112d63aa868c89670c84967448f8d424692228c58508a112063558a4088ff1a84939423f870e08fa23ec385156d11de2c48af488eb1cec92f44738d5e4402237c581155911ae3a785a088d315ec54e4461863e2efa010cd051a8200846ce44579d0a3944231445381664672054c5730151111e22d83d8886715cc74144318e564762217c7571581101e07e805687e71714592856687df0e3c359902087d3160c7c943e7a4b638921f2c5e1007e19446dc810c87c717842f48780878322fc792935487572074023411b8d52046a1c9c73920810d9e07d81708697156476243478e920c741cc8d18867f15fc56740af8e7202ba19ec1bd03110cd61c388b286671cdc32985e10d5a3a2c9ad43058aae14d2180c74d0c910bc61e9928885df0f3425f80e522510bae2638faa85c71aac7c642d981d24c8a0c9c0e90b12064a16acbed17ea1ad45f942cd890a1c12163c4390d3a1a6c39787690aed0b162d48577037a1cac3bb42bf871a01742c593b885771b3480642b98e920d3c9c5835285671cdc39c8b2a855f10e48d884cf02050aae34e869705a21b8a154c4c721e2154c2cc8ffb019a428468b852f0bba3bec8028a77063a49e474342a78cb23b6a149c31106fa0caa13ec35106a60b4c15d427b837a0ea2139c38103960e448be903726a909c621681450d0d09a618a92e484bb169492242598b4a447212bc6b30dde43ec3bb42558b4a094e265904c84a322944408ecc849f16042a383cb09a9092613c9028807f14ec01f42439fe21a7211dd291165e0f245ad41c585ae07143ba84911e960e9c18e817b0b721d3c1f782d7038a1dd41d3817b23a208ec3be8fc484770b5c0e28775074e05ec7a584910b7205dc11d86c1003a09043a7831d0eea0b5c2488353238a1b84290862884770b5c0e28775074e05ec8e884910efa313a11ac5e10e7e1c9a119c5790a82163c74d42318d424a2a117c75311fd00b62f68039222a07e4154802c845b1cfc422887d219108a61c2837b1339080e39c8d12840311246a341ff8036040a0f9c0f3235507c6059807283df1d5c99741e5836e) (q (ReplayFast.packedGroup 6 0x98c78a81f7048a014c734805101163cbc3a680310f6618b40ae802502620cc405e809d1fa649d4944807f1962335c6618001034e4d4c37780c9129a3c2203fc2010266028c012826300a2022c797803100a607dc12287b30c5a1d340988331013a3f4c02a807f19ce361406484711e1206b40d78d6b0272360a03fc2010266028c01582631e2a07dc122805300a2022c797874d00621ecc316815d004a04c4198809d034e0ac46878d0708e21134013807f0f150ac60d38055019224cc78484711099080609980a304c601440458f2f0062014c0fb82450f6618b419880bd1fa63c546688dfd1afe058c685901100ff0a6403f413384c601440458f2f0062014c0fb82450f663c547e98e69017a1d34316815d0266080466283b919650806131805101163cbc018805303ee09143d98fd31cd2027405e83310e9a18b4012815d014604cc100813100aa0ac46748d8b019211ec78481af10b6362409cc341227204e43e9819d056d0ac602a826300a604c40fb82450662014405e809d1cd2069c1dc8dd719fe11ec9a3420182c6374c1dc8d8682bb07dc3068709044104ce051802504c601440458f2f00a607dc1228611013a39a47e98f1502ba0ac410080471032206c74988610266058c1dc8cb482671844198800102661af465c4201856207dc1318f15048a014c7e98e6900a202740458f2f0c220094051815d02620cc46668ccf195e08040b186ef2512253415a42b183ee098c78a824500a63f4c7348051013a022c7978611004a028c0ae846d00621ecc316874d02620cc402a80630562058c15a8ce501923c240d681af1ad235ec1a09139027214343e982b79e8e49dc8d142b588da00ac0d387ab1e12201406486bd1a110ac6236802b1bf635e40d388988403028c085826300a2022c797803100a607dc12287b30c5a1d341109275062a3b5c42f87d880c7011c15b88150bf21e747be829900c505760ae81631bb6358c6638dcb034e01541fc87f482bb04c419892750bf205740008cad19820eac099415d88da015415b8d5f19f6069c9a340a38062098c028808b1e5e014c0fb82450f66184405e8e691fa63c540ae82b10402346c64f8d371a72058c93a8cdf0c1a064469980a3203a011a100c03104c601440458f2f00a607dc12287b302ba0ac430880bd1e2a0ad40b192750bf218341008d551952353415bc44d004e0fe41de804710220f42100c26300a20ac405e8fd304020ee4690420182ba098c028808b1e5e00c402981f7048a1ecc15a816324ea183494482b11fa61bbc1008b5307f234741d78d3c840300c4131805101163cbc02981f7048a1ecc0b192750c1a4a24158862d0e9a02f40468f1506821f4c233843d04022e1215ac2b104c63f4c1dc8d2282bb39a41318053056a34d40ae8dce856b098c7e982b10772347a158c26300a639a47e9936102ba35ba012c26300a2022c797803100a607dc12287b30c5a0cc47348fd31e2a009403f8299077e0adc158936102ba378c15a8dce856f0fb415b8cd71c12361480881631a1d0fb66e78d611986058c3da43bf84c601440458f2f0062014c0fb82450f6618b43a680bd011a02247e992b301050ac66a782b71a69020e29c8082823307dc131824500a2022c797874d1fa6014c9b087da822714e40468089063a020e3e98735033a16e2012c26300a2022c797803100a607dc12287b30c5a009403fc03103ee098c122805101163cbc3a68f39062a1f4c0298ed7011238cc39a4025810601fc018826300a2022c797805303ee09143d9861102620cc405e8e691fa63c5414c802505620efc08c83ed077236440b1927519e218340648d7d02260eae1d587b687db384c6c58cdb02c6404468a4119810601fc098833109fa04643db881d07d6451c2008df50c1a1ec21dfcdd71ace221420087a285630094018826300a2022c797805303ee09143d982b100fe18440988331017a39a415b83bf09fa1e9420083fb1b92183437f43bf856e0094018826300a2022c797805303ee09143d982990c5a1d341988e691fa63c541df83ed0f021faa1f6c26300a207dc018808b1e5e014c12287b30c5a1d341a087d3017a02347348f1502c649d4197860d08ce10f43ea839924810efe15b82c3197e35746e0901102c633e2012c26300a60a6403f8e69077e0b0c15b83ed004a4d840ae8dc0804b098c028808b1e5e00c402981f7048a1ecc316874d026239a47e98f151a7234c468d8c9f02c644e466f819d1c6200940c8855b0b761f1a1f6c3bf0062098c028808b1e5e014c0fb82450f660a64316874d1fa614e43ed82b7058601fc13180530262014405e8e691fa63c549b08155197e36fc6ae8cf90b8600940c887c6877f098c7348fd3077e34ec6b39361075e37121dfc26300a63f4c15a83bf07da4d841dc8d7287db098c028808b1e5e00c402981f7048a1ecc316874d1fa61f6a1dfc15d0772349a158c29904c601440458f2f00a607dc12283311cd23f4c78a9395077e0ac41f6887d02ba36441dc8dda85630ac415e82b71aae32ec6d4901102c633ca158c885056236ec65e8d5b02c6404467b48859bb633246b381632022340a43ece6907da21f21dfc26300a2022c797862d03ee09143a6861100a604c405e808d1cd200c41df83ed10ca21f669782b11a75219629c826300a2022c797862d03ee) (ReplayFast.packedGroup 6 0xfb6366933287d724647658fb887c700847d043d180420eac1cc88f9151e0c5c1978add06be0d744b78a0d01de3e821dfd0cf11450ef63aa8b3e8763150c372404384ee010a1d5c75715f50e8614183458042489a1a0d04703450ce63aa8e48856f008495d42b58482295a158c96f06be2b72135c0cb0255052e2f28960827f31440a58d24827704fc09d8c5484c712fc1c942458d4643aa10ec381067d08061c0863083d7130405741618796178478880939b723382048c5e1097e13da047c6b50a51021e34f8e44806f1ad45664031907e1a9c3288030806b17f4868403386f61862018c5e121b5008613581eb010e14e40b08091011e241448a835d11de00dc1d089070722091410e840b07fe1014100826300420f844818928804300d40198031128219c433793b102ce024c0104263806a00cc1318d3c806f00dc01a83171d9e3b0c83e82150432037449188ed11e624f42c483cb0d5e138c41f8877214a2ddc30489471282193c32e86470d82252a135c26b02c1021e0b0808704d745443a4894e810f021c0f5c90506be2372043c1eb02c200cc018816d01fa021c850859f129d021e0f581610122021c48289151252248c1ae853d11de08544798219127a0f6c3be83cb060e45dc6e541eb82c200cc018912d011e021c019803103d601e446e4161a3ca253c480877b06c6237401a8033069a10c401b81610a1e1db46f84245806e00d4019824484c70ce46cc42459b3634fa10ec035006600c462c83391899024e04980871e89080601a80330f06367a0d6c6a114cd06a634f86b50de5069e8b0872f209905762f383e2827b1784328860082731cdc906407790e23c9403b4133898e38ca08cc3c900ba12648894113822604645ee86611699046632d8655168d044e5068a1d0ca6287a064c28f0d3102b60568c7726523802063c265275502e634b869d05a24d5a056d17f080631c2051c4ab095e026a04ed0cd1b29020e1e9918c80ff1aa4650406392ea480a02ac32120a5005e00b8fa31da5011e88f907713b900be3bc924080572f8c4758bee804f1fa42914025804a2d4c9ac8a22804b47048e1865f1419000601881f704c60144122808b011a3cbc000863b033a0fc2000c1f704c6014c0189317000100269698a8e800300c40fb8263048a01440458f2f000218e473480bd0c66112496c874d043a3c54004831d0f221f4c1eb8fb508c500260fb826300a2022c79780010c6609143a6863900120094018801d01b61cd2012cf151cd20874012937d26be0ab2012c0512596014c0448e691fa63c546b7816303464efa004c03103ee098c12280510a72014c0458f2f0e9a000431c8fd30fb60d1409187d304d500060fb8263048a01440458f2f0e9a18440298131017a027404680891cd23f4c78a80310f6618b4012815d000214e44328817001200ac2008027005e011c699807f1a39011e200804700c63c7c64f8c9d1066170c253402f9952018c6a6402788da100419880ad09fa02e41f58f1f1066009c251802f106d009e29c85bb004e32dc0318df6805f129c2518d5f089a32b2015c74d0c2204c4198809d005634846bb8cb31b160ef41fd8055017200bc6c4885b2272044c7a3402b8a72205c3a6861102620cc404e808d0112020c0158113014613f429387b7103a031c23d916711c5031e6fa83fb1049028e3088d55194e352402a83fb0fea06a43338d40805714e42ee802b09f211e459a892507f6238c6a44083866216ec2df80270057354c70b8cd909fa11ec02a88e2804f14e42d89079126100261318051017a00247e98d7f1cd23734018808b1e5e014c0fb82450f66000429c862d02320ec46f040098062098c028808b1e5e014c0fb82450f6600044328f151cd21d34316815d004a0cc405e809d1fa6009c6518cb119ae330c665802b034e170c9a9840d094e20cc4178f0f10de002409e40278062098c028808b1e5e014c0fb82450f6600044328e690e9a18b40ae80251fa6009c6a2840d089a347c6a7808300aa170c05186ef0e4e24443be890c814704c469a8dc702aa11347e38cfc8107009c13181f7048a014c734805101163cbc3a680310f6618b40ae80a324ea4a2404181a9018e1bbc69a93611b79020e000826300a2022c797803100a607dc12287b30c5a1d3405e808d01123f4c68f83450105031e013800104c63c540fb824500a601440458f2f0e9a00c43d9862d02ba02f40d480c71a8a4d846ef40c7881a11342338b208147000413181f7048a014c734805101163cbc3a680310f6618b40ae8611013a3f4c0aa8d451a3e34d4206807f8b86209a013c055000214e413181f7048a014c734805101163cbc3a680310f6618b40ae8025013a3f4c015810b00fe36146b08d7508e21bbc206844d004e12947a78831035a1e746b58061068244e40c7883502d501fe00082631cd200947e9807f07721ea203fc2631e2a014404e81f7048a0cc40298131004a39a40458f2f0e9a00c43d9862d02ba0ac400085c3034e042c015805508e23c2443780c70f8a20bc7d8818f00fe341c67e840d094d01fe000853904c607dc122805300a2022c797874d00621ecc316815d00fe4cdc083407f84c6014c000853900a2022c797803103ee09143d9862d02321f62000c26300a639a47e981330002058c6e783b91b01000610081330146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c1e88b43167e12742868429087a04e48848b4d085a06bc5a7443d87060e1454782150a3910a61ea84b107a22d0c5a98b23093a14348388383070a2a3c10a8a3e876f128c81a41ad968e2cdc214877b035a0a8449881370566029425f89c9070e410406e843d1d9e2a3a0d6cb370ef62d1c1db842903590ede2c08b42835b12fc3bd84f9026e2d1c49882b3014a2d4c5a1829f151e16fc0828b4f0ae211fc0d683c3208203742ca41ad835a11fc43388a30786457c24a83b6853f02941c1876321a241043f483c301ba165451f82e906b20a7c94d8adc8b7f02942df8a3f070a47f41748763208220243f480dd09fe071c5b145bf850e05dc81584a30ed640d227cc55b126213e22dcc6ad0d4e2c8227cc4b107aa2d4c59183d109f22d0a2b8c2150049150e35786a7147914b61c18a8e89f70f344df41378ef204da1b5c7470ae10a862c48581138909762f0873f1ee504de57d813705662d1c27d8b530d4e2cc4052837b0ef62d0c2c0889511661d8c433883d0fd209742c685a512622cdc87a85c512323ee48aa81c7092a272406e83c3034612ec843805b169e28fc13c82a084bb0dec35380a516622d0c2c087630fd222fc79288b3107a149c56e825d0e9214b451f85b9166e3ee41b580dd0e7e2d342df8777071e150a2dfc2e90d9a16f62918b4e8b73132c12a8577169e109c13c892086d71d241bd80a50d4e160445f8f25116620f47dc80dd0a860dec35384bf0ec61fa41c787770d66229c01a836b1139150e769932b151d14b659885810a4e2b743a4837b014a22fc4468f25116620f42a18b37099609542bb8b4f084e178c34386b30eee0e3c1b7872509b613741e1852c8a8702945988581116620f47dc915501ba0f0c2a18595a10e457c0e392528a5b03741ce852d0a8710f47698a8e8a5b0084843915f23ba48aa293c37b014a22fc7928618806b00d42fd85ff09ed143e21c82ba8a1b19f40128df289f713ec5984507877241ca27dcb470ef613ec5a944fda1a222cc39088750c0d13ee57d837b14b604dc15980a50d4e22cc41e8b2307a22d0c884803f084e401c59b425d8a7224c40cc825d226913e624e8dee826f1de409b44e38be214b2270c8bf118a41c475c886d07860fca1fcc02722e104de5988b3f15f60fe409b82b3014a15ec5a384e10056009400586a106f622d43f28b5309c62b7427c8471147d13e611e857b06f602943b187f3118a212c3a2864f098208548cf84f90dc2191c3bd83df16860d8c4b7868306a62cdc498810b0b1e141a27cc6d70db200841498b9f01ba10f4822908689c70c4c1c890c1147e0d6410a8a8e89c30fe457d8b470af60dec4788b4e894f1a9c996447184f222721fccb3f168e0fe4214c6a716a50fe62bd82b315f602941fc864f004a002c9be85170be20aec3669097047a09dc1bd8763100238ac56e43f98af613041598b4715f602941fc874906f622d43b18877100210a45a685f105761b3434c842704ee0ce42c68777071e0db43918602885302942bd8afb06f622d443b908287f315ec05283f906f61d8c4008add1c5609dc9c88b4c87f315ec26080a50bc22b74189874106f63912013c02710f504de3bc8b2316622d4c59f813715f62d1c62483cd0b0e0acc052837b0d7222d4446887710560fe4015842d13ba1bac22743f9879a447c5a7413796462cc41fc813705662bec59f8587014a0dec0d7c6cd0be222fc75c9331204504de59182b307f22bec2538afb07f219d400581bb07aa2d1c1e68d4b035e0f3459e8b4b026e45a20d7c3cd0b0e11c209bc879108221c475c85870982408c8cd856909c210a427d81af026e1edc4318595216616ec2588df2894f2c9c5978b2b165a0dec2be80a5089111c60528b4d08db0dec09c44499c8e22d21fcc6a90d5a2d12051c021030210e425d84af0146043c145869a848700840c1843906ee090a1dec287239200f21d5d2dd016a0c1a0adc3db097502960528b54829b00840ad40a58ea62d3c3bc80a50bda0ef41d5814d0e8a1b34827891b094e16942b78e850e6a0c74582414d829a1da41de80a5029a15cc827414d814a17b41de83f922c205321fcc021077a02941d585ed0eca053482680390e660a343e9414d877a02941d5818307f205341eb43f99fb219ec161c20d003902960a6877b077a0b0c2d2893101490f4659889b7168d0b0e3bd814d077a0fe429c893109961d1c8e784491d0e15da052c779029a1dec2ad83bd0ea611b430885f10d9a458462083d5096230c461d847107a230b4161900d0d7e3a1444b80a5186d129e3a284498d9a0f443bb43f987560ef40c1877b029a0fe4224855b08da4e4423dc28d003911b60058675187d11260c184cb094600741918a7487f3060c251846d003b008400e414d889200840a683bd098e0fe483483ab08f617b41928a75094b1dec2b0447b87560ef426383f9089b13cc01dc02107b2060c01d414d875605347618a8e829b00841de84c707560d6456e83d10e920c740c1814d0e690fe63bd83bd075605ec226847b0ac20ec40f38c1307f216f2251c0211fe111ee22683bd075611e601081810b4a060c3a3817b098e040418b8eaf223600747ca820524ed11b6146933a889b112401083ab0a660c9414683d106f111263a98b4e887b4e7459844038aaa41a21fdc0ef07c50fe60e881cb12d5) (ReplayFast.packedGroup 6 0x150e2a18e648fa71b940da47d18ea62c3a3e3c0dd05251f1625992e68f6f10a439a47b585663b4a3d9c3db22bd1ea606681028a4f1ea429389c28f13154c7f247758b321dd2154d0670551121e07e90fe8377077c0dd816a88f3009c5aa42b18d9e4504243900c829f09e40a74205840a0a520f7c1d1014f017405341178986045a0a7c42d0986491c2b641458786037427841378ac241a2013c779004d045e0a290e0804f2d4c3c480270b0a1dec5a14027968e009c08b82b103de04dc0a788e1014a2a3c1b08a0d270a2d3409c83c320f20d1a08bc479022e0ac223cc2b1004e11e409b47b1898a196a158c027136a07bc09b80a5168e1cdc1588afb16a62724353877b168607442c288c5117e215c79287b1029e2a3c3d98b3f03623cdc99580dd166e0e3c9b7800124d11ece57d80a5098e41a483c80f1078611b400e846116991ec607e86191da62b723d5c3c31d190ac65a38737004e2d4c1588b9f0d4e1d2418a8afb12de27240e58365141a085451f82e90ef62d0c2c2842f071e40141a847a98afe162c58e41ef968e1cdc0f78539004e04dc05289c9070e11e42aa85591d86053c5a9874907321a9c6ca8b43166e2a3c0e8920106c22c8c50690910472161405288c510da43d4835858d167e488c81c82fc88f32e7c15883171d9e1d241cc834706a211e497f45278afa26fa14fc7450cce1cd20f7c13703de15543bd8027136a14e40528b470e6e272457d8b5316862cdc35381d10b0a48049a28f01112a2c8c2c6858f10122cfc2638527209a0bf456e8b4f084e1d2414f87de8f4708f43c5c31506a604741f1463981fa3b4a0f7c77b004e26d429c85610f122e7c09b84c50e8e02941588b5318da0c545a387370d4e2bec4b78b4303960d942c28f01268a28340f7858d042a20244518a3f1f6e0a7c1c7852920420d3c31c800a8f13009c4e4436b8b4a0daa2dcc2f305f2026a2d5c3f126f9150e0458e6a8a571d143668776808f16ac04d402ba0d213bc2648340804f2d4c0158a3b004e04dc023877b003205ec76380a5168e1cdc5a18a3f166e2cfc1c285790986163c459833910ea109c15d90811699141e2c78ec8822f3b0c09b402b96a604dc013804701f600ac035908703ba05dc00e83a114560ab41cd862b061102a6107801c805704dc013804701f605ec01581370ef63b1c5918b43167e2cdc24e8b38808f009c09b915d173d009e3bd8137014a011c2c6878911ea24dc2838b47173e03ec5a991850d4e009c5918a4f005714e41ec84f4804f1dec02387890a0e2bec5a38137004a002c5cf864f004e1cbc08b814e804f2d4c09b8ec701f6002c3278ec509e636d405483c326fa28fc01582e9004e4292283c789126e23d4023858d0ef604dc0528b470a5603ec763878b097a131c264854316862cfc2bc83391166109c43a85070a7213d41e1916922b22d3415d8b4e8a87150c3d185b88f173b1c07d88f50b1a029476284f30a720f0c57d8b5316861a9c5278b23015228fc746860905d215e443d887307f22cfc3f488a3169e0a94717843900b62b92054d0871ce202a494e452b8f122e7a023c1370f121e2c3a48b9f008e193c012800b0e4a08f4295842906a5011e3c48b4716a61a9c09b8b9f1d8e03ec3c58749126e23d43bd80a5008e12f426384c90a0e14e427a83c316862cfc2bc8e8e8a0f23d45a986a7151e2e7c05285070f462bec5a18b37167e28fc18885790b1e0974453892d06722d343598b4f084e4032023cb9f01f613cc1e18ec50a72029428384290e6a177c3008877116a2d4c5a18579167e0bf40bc904d084e199c5a780470d6a2d32283c0a516a62c8c5a18583093a141c90047a58d9a390a3d1c06b255d1e2e3c4814e85970c1c16482cb0eed1e2609b878381fe1e0623f832e8e4f03fc97447258e5e045a391c12f030d01ce05a80728de30174378470980ba32d2010c0210ffd1bfe0108db68ddf00843e946e580421f420cec02103391b86010878880c70084031464b8042192a35ec021100d078601081e08c5700843154533804214ca04fc021013d14ae010852a8d0f00848ff40d58042035206bc02101ad199e01091aa8cb7008475741f3804207ca0acc02102b1195601092d6836b00840da410f8042043a319c0211e25021601080848c6300847cd45ff80422ee22fec02125b517ee01088d28b87008481e45bf80424b022cac021262d15c601090448a1b008498244ff80424b12134c02104d113e601089ac88ff008495c443d80422362214c02125650c96010832483b700840ed43bb80423e8a159c0211cc10a860108e4c835f0084727409b8042026a0d6c0211c6104de3bc81371661064e97f8350826f2d1c0d7877b054206b409b82b3014a2d4c4e48b430d4e0e1c7df8809032606642148387014a2d4c35387630fd2074418b84ff147e20341438215169e00944784193814a27241c386a7118a1f047df88090ec607443a38f01268a163414f83bb03262a3a1ddc7e903a20e1c35380a5062e13fc51f880d050e09dc8368b4e853f1acc3778777071e0eea0d7c13702f61dec0d7857b0b022cea0d7cb470ef604dc0d781ad16a62d0c14f81991da210a67ff835915ba0f4618e839920a50a7e09b817b167e130435382b3053e2a3c2df810507b61b1a0d7c77b026e05ec15980a507aa12c45a385b916a6)) (q (ReplayFast.packedGroup 6 0x42045f44117932225e44be8969131625cc08b895e953b49c41c942ef94da0bbc4ca420184022e5a54cc7550eae2c2244fc89f152f2fbc4788be4851f0a3c00342ef970a2e844fc8be505de2eca530d36514c12a565858203174505462618150952742044c54a7f94fe29c21c6c98d173615245ea41eb93ea26345cd8bc7071a07aa53fc9fb12b62e1c1c680a694c32f1c8728b9a949712748394a4794961aac35486a7148d292e5258a610d622de2525c6ad0d5e292a53bc9f917422f3458b89950d1a2f62533c6ab0d5e2f9252dcbdb179e295e2c78bb4849b368c1268dd8900f154c403482f94c6197453646958e5e248c2518563034118ee18a88d913ba18ea2a2c61717b1107e417927f06370c6c1f144199c3e2e1424c8bd888270e3402e92d48823116c1568695116d0f5e1eb840d881a104420f8413083231921fec3fd224246042a24a438be22906676801c8ea33a1c7cc904e882b17c493f440d88221d4420a840d18ed1d46634841b1be512e600c828d2055105e03384b888231d4420b840f082231e220bcc73082e384251ecb53164612745a146c18d82138a493cdf907fa249c63c495595de26cc5768af712aa2b62503ce852156413a1d8ca07076128ee70f8b85174226a45ec4a318e720afa003c0070d3128be168828e8ee3128c34c47519bf237bc20e8c66827f1dc43a8413b827604fa513cdf918f20ff4208935d1c21249e2088e511c2123b635a86f49033179435a88828f030c543a6881880f301e44cb40ad91da02b22a2d121124d12364ae854514290fc624683f089d713ac3c04a07940e15342a08978940f260c2a28ba692ab127c39b8954905f1cc441741119712044457149fd8052275c4bb8b9315fe07341c08c11241527b64bc8ba7039a276a4f3c27914a527962c4857b13c508064f88b1115de08045e149e189322e12118c73704612776739832e8c7718ec1a949d98b121d5c1c08392939f1ce445a88770796180439090d0938b127c4aa49c3893610861e3842084a3094408d47758e9e155c09187749343170c214912481eb0f4c07a490192022d942bc8b6e933f267c2c5857d1341267e4cf857f148526fe439888f223e28bc4ee49bb8cce17f24dbc1790039261e763898691ff03f447f49b587a6084401042a985521e224d6c1dd2795269e23f907c934708444cec1ad26f5230e461937a931f1d4c2f18ef291ff0f4c47f84f293134f040d2498783be03ec2ac8a9692db13fc4b649858bd649fa4c0c499153125d6770934f205525b607f8ff692d73ac453a41a9893e06a22d6c49f16d9011e2d68046929f009c599491d923a253a495c92b133517ce39d92ec86cf15641b342b58be60ad209ec6a7027925863a98acc87e715e41f9433f8eae0cfa4abc753207506c63ab81b084671d5411949558b0a4c7a406c585101904a6357812882a315e40a8404f8b16013a12fc25f21ad254e34f92088d471cbc13442718d4609c20a1c37b028508d639b8234808b1a7c02244518d62114223ec58508f9052e39f814a92a319bc477494f92aa074c4f2494b8fd64152471c38706f62542418c5631cf910fe418843f012e41ea393c7450e4d20be2f988e28e4f199c417404181fe1c9c0204947862a1d3411e894386a604941f149418e8a0d3c1cf8818927b03f4974905e926b125483948118e8a078419788110e6924ce1c189fc925700642ce4929892a4a72492c37b070629fa491c59500360f8a48ac667104d24461fd8ece8a43163c290490f837a3be2486d02b02ea479c04d490b8eae1d4c50340f58e5e03d42e1490584162412483c3cd09ed241623f82b7065d16761c18385144d09ee13d859c9207074421749018afa160c5db40b381660ab247fc4c9054120162c6880491e723cc4e7857d13c123ce2c5857f16cd018e2f5874b098a018a477c5eb139923b66f3917318c6103c635406f816e01ba475c47f11c71fac197485f8b12217a0a7c313029d238633386448b6307dc12341c3838616c2444c60b1111237605881a291b70e7c9e848d9a266040a46bc5710345234e2f592a4919f17ac95882c2919b169488d430582460c12463c4cd0341230e26482c291830d2c5ba48bd91620b0a2f7c60f01061ca4398872f04fa032c0958095038217ba412c5eb104903d607a84f2916317b495848ad824a09f22f7c5ef048e003a1cbc121072e0d320b4c0ed02d106863a781a09133255c0e581d11301225e0e88970911705ac0b6804b232d22262728734910f01bc156487d8e621ca443e488582da3f4c0b5487d86a63b741a8486f8c9e21961e980830c1e218e2f7853290c3155402c44ab895e12ac04d485f871603a41c948378b1e20da42dceb125611e163098784909b052436e4837870e4d123e8c7570fa120d6809869a90670f648314831898e46c2417c1ad0e6905260448148904f131c39a4825835a17f240ec1210699206e1ca8397013520661a983150256032c1974817835a205a2dbc1bf0b6d205e29984ee83270c740c9481587b6117a114c3870451204607b8666900f0f647f24615870e1852402c42705f91ffe2638f9c86cf077c1b347f5819a062a01ac589097e00d215fc6b1057d1fae07b801c8fbf199c99040af897e02ba3d1c74d0f451b661908d708daf1b6436b809a8fb703d401047d98d5248023eac6670ddd) (q (ReplayFast.packedGroup 6 0x29e47d8545014e0dac647877b24fa292411481cb062a44942ef8219096a009c0058737111a22549ad88a3170a2dcc5be81a9170115160e58219148e1dec1148027014e0c542a291250bea1fac769490786360cba0e5c1cb11f70864523877b0452009c2a2c3d50962272c0058675165a30cc6f98e1f167627e42a28b8483971dec053840706d608640138a470452002c33a8c15177e49f454c88bf1e4a18641998b8516e643644b940a78ef2029a08bcb1316062bf45888b17161a0f9457f403f975a2e6c5be803f17a9029e053811701fa1dec10c81ca8c332c4c30c8af08f732c441c88aee896b23ec1148b7b17c62f0c2fb842d09691c265f18b1115de435453145f797722f8a08bced30ef6086408b8c4f039510fe5d68b9b0a762f520e5c3d5004e24c42ad84b1138d045e10c88330ef2029c49e8a99042a086435d927d0452002c01381171d1a1a041e485e116f9045e5bd8b1113e22bbc5e88a6300ba1ee2072c69d0d2e1b5463040a78ef2045c05380e5087e08640e540e59da60394053877b0bee4afc2ae82152556079c06e822900ea07bc1778ab715ea074c38445f781ca045c053843e83df079c0f740e5842a045c0538c8f0ef6079c93e8137257e157410c8bbf120e01d4072411793da045c3a480a7062a28e40ff8e7f0e6a08642fb4a39822e27b418a80f7057208dc3f549ed9da6045e3bd80a7042a079c1778219022e2adc0e98af500ba01d497e8cab06be2bcc13c8ad8814f0c6c05342bf99124ed445f40a7814e08643bc81cb8cea2cf2053c2150432072c06e807501ee31a435d82290ef6079c93e82ef03de2adc0538af48397086441981ca84e727b41f0889883970cbc06e82730ef2086410a8a4704522a648978803192a072c46288b3108221d4530813d1652009a139c32f01ee31a410c832f042a1de406e8a3904e62a64114800b004e2efc62682e90e6e2b3c1e482bf1d1e15f44f14c959752262c5e5853f172d072e0e5899483c332541e181e0840f081c72581ff188125ae266896a95272654549898c993b194c5ea490792ce25a41898906846b0c4c400823499373a2c64cc607214a17845f44c95977e3254746490792ce25cc4c6897912ee1d042f084bf120d31364b9898d1316238c94a8332967b157c005802707aa152c59e42ef989a28da053c1d3014d039657a8ab703a632d4675805d01c9072e4fc81cb05dd07be93e895f12e625640f78982992f2fbc5c28af7176629b44798bcd029e2c5a64acb2519272efc3288af106be263260ac1e70e6e247460a4c91972e15245e84c8f8eae1d4c58a4c8d84f2050a645c7290eca1a5a644c38706f626f2592cb25132928e64fc8b1719122652139ca3912be28dc4d2827314b1322657b82731799321e35886ab170932163bd8ae4990711fc7254c8181ee0f8a63ec20b10b600722e7c90504163b4c08185b30b9d250e07b8ed2867b0cf41a64695862a1d3c4a145cf9da606740d091fb0b9e1a5263cc10f0d3131de1058ed318db03bc00e49dfa0ba02ec11c8911243126e62fb9124920303dc18a8c6c911b2c1c4388877111a22d44dc890113be23cc024899e98eb2c7c82d4c738e920e7479841a181a20682637c2d7059e1a62636c4a3224931ae3a4801d023a0d441cf818898d31d242518735270e08dc0d64c678bee448a632c7190d01318e1a381832791317624882aa98b339049c84c55893a3c02628c7450d9a4034271ce8509c5313e3bc8ae4921b43bc48641d383a6072c4f54c4d86be257a5bcc9f716f21bec5eb4c4ba10a4bca624c755179d29fe93e8a7e840f26241038c4098873a1c86182fc98830a440d24b49870a2d2261dc9590b0a260a148c09505224f02618cb4f164610b459f4c2d8dba022c5a88834871b0f3490f810c83d70e340f58a64914f0e144534c138b0e49aa608c37b15fd265e5da8997174614fc5fa86a7164f265c4fd8387164d2ff65f18be513162e5c5d489f10d3e14fc1c380ae97f73efc5fccb9d14a62bfc8c38ae28837409c1d440e581ca294a1d4c37927820ea2204c41b0812386472d8e0c9797262c5cb8bc31622476c4f84b79870e27da533ca6714da1a9c5314a3b89de41543959074938f28ec5968dee93830e145bc44fb938213ec4e341e183c213ca5dfcaef06be262a5dccb1104f2298a426d303109916862d089ce92ff25fc23249fd8cba00a40f38199139e27f2319c0ab0c652dbe5b78afc976f2cb423c457b979e15ec5d14b8386be2bca5bcc37b14712dbe56f8a4d230e2e025b6c58117b5180e2f0862320fe180a4f3cb9d13ce2bfa5b3c49f17ad2d9632884a696c70dec58b4b5b96422cbc5f24b51811602343714b4b8f2e3a345f340b1816205940d1441d98ea107463e8c6e96930e1c4d24b459b1e0ee46ec4b419b260ee46ee4b3d965a37e259dcb93174212745ae4b358cba2eca599c6a717e92cbe35386ad17092cb65948b2b172d27964f28b8f0afe275a572c20b0b2a2b92517c69d145e1a5a595c3c707962dea594c3c907962d7251ece1f14792c9e5da8ba3015e27ea592c35f15ed2c8635486a716f52c763578b0f8bc21a02582c10f0ee12bd61af8ade959f2b3c4e84ae5932e0d7c57c4acf95fa2b7c1398b688d031cdc34045b38b663e647438099106901e60f38078958302540448306956f0d7c4d94aada2e2) (ReplayFast.packedGroup 6 0x31440534017814e005c42d8ae4802f029c02082af062a08f457582b9002e2772157c9050f16010494f87390ef22c940118a99191222643e5869f0ec622fc4008eb9042a0aba020c0a700820c5411e8943057101063c5877900821e2c44c8219042a2a6494c87cb164a1a7c6448bbf0e6e22fc75c876310020abe177854d055e461c5768f3715cd2266053821518a11e2e0538c850e9a08f43c58898868717c4268834291333214053885b8e9a0c5411e834f15d61e060e087809097029c10587268f972e0c4c8454598b2145a1ddc49f046507ae35588a6836307440a140a7814e3b4c06683e2814f2b943bc83bb042a06c4488821903d62b940d880a7062e25ac1f1435f899629d2053c1eb15ca029c12a835f0eaa0aba1afc1eb15ca08643e580a70ef600a412a880314ce2d244598875107a2a4c2a280dd253e0d7c15790e715d91f2e57281eb0e8e08640d883170f9625ac97d88cd030e082c14847cb862e131453a85f50fd63b3a3c7c9390d422c02385cb9d0b1227da2e7c9f90b0a2f622d9c9a50b0a29720f5c1eb07770eec2a2cecf036113ee01192bf118a2a744258ae312ee2e245c98aa9171d07ae0d88911043207ac57241118e72302c0888976896b1a7c35a8956855f2ba41af897c83df2c5c53687cb17b249bc5f741b1920a06c457281ef055e086463e42af83622b940f784fb042a277c2e741ef89f607bc0d88215055e082c10c877d1262165425a4527953a16ca25ac79709b22c9a157c4fb03de06c457280a710b61df44988c77055e079c2ae85af14b6256c6c643fba6222d520f7c1b115ca085411483150f2e0fec91d86db05aa149c3a7878f0a8a07bc105821918ce279425a454587f606c457283150a4e086410589b88a4f06c41fd879709f60864491899717f913ee640885a896b22cc43a8be70e162ab454b43fb83622b9418a821507f6277c3a784b51202149c11c85450e5e1d3c08180cb09f50fee05381b110b6320410c83fb0f2e0abc4cb8c9490b712d40d8c77903611ee63a488da8d2b13644018c8f00522bfc57189e7057d18669388201153200a44989221004d06c610a81b08023322454c802911661d8c00888c4846b1d7c353823484032f0c5d482010b1e2f422a6cad906be25a20d8c923036109ce54c88b50ec621dc400827283c327c42c28bd0806b200c5338229116a21dc30c8763100215340f0869513f22fac5d98af70f2a420c39f831300691a5684089f515e229945ea839105d2240a30ccb131622420458b454d95fe00cc5714011907a215c400854d0022275c4ed8fb913d500462d98619002200cc5764619974a3ee45dd45b397122e3c79b8b928a9b2bfc5818fb9161908d654c8beb17662c5c5d08be515ee11ac25f823484e711ac139861888d72c5c3e5935515ed09ce840827284031ee41004273962207860198aee8363029c0d88273043215340f0825508d63b4a0f0c54d04321dec0f045ad94ee16cc013856313f9153610c8a6704e606c418a82290ef60dac8928027001619d494c8a990bbe30543408b1113e2262c5f2854d17a109ce10c81eb8ef60fd4005827283c3200c53382291532279453b85b3089207aa0d8c1e10362086453382290ef616b22d9c98b19222f2a2d6c027001619d42b18199187e174c5e589fd14ed07860d8821914ce08a43bd836b004e002c33a8a9925323054459887504162a4c4a5853906be25520d8c21914ce08a43bd8b25177e324c0d8855d257e16b20d8c77b0432299c114820b03621fac09b41b1977e1cdc5928c9315324a6434081e10bc2037444c81b084e7079c01386750ac20ec42d982731c0d16ce33a85610762363a2d6c0270cea30fc4fe454d8a9a2712053c905014d074e24d85ac814f029c1058ecf124623ac3d441cb8e5231bc90c40a783a6029c572831511e61a5425a81cb0432216c2358683046e0072235c31503fe319a0e5c0a715ca08540e988f3096a01d406e8695099608a410c89df07aa2edc35d81cb0b6611ac83d48f391e60fec4e348f3814e1e5c10a82290d2a2b0c2a5855f04320f545db86bb138e03741fa8de90406201e5c48b9b07c22cc234acc81138d0a3e5c3858b13f5074e14780a715ca08640e98c7c8a4f2b9418a89dd06a5074e4e381d3014e2b94147874f062a08544ef86950206277411c80d109f7416c58f85b30a6d07be39c89e71835074e27d80a715ca0a3c31c821504524aac76980dd00ea08640e9877d03ce29fa0d8cb1313ea06c45e341d3a5561b6c16a800b0cea201c0f381ef03a6364a27dc0a715ca0a3c18a84b5224a03dc251428f814e0a3c10c8215255608a429388fb0efa4aac5f38c9910e6228c11482d5001613ec4798529133d149e5f38b0b1396149c1e48b8693972e1c5aa833317d923ee93e84fb96162f9c39b8c9a851f271c06e828f014e085410c8b0b04521aec56188fb1586200c585877d112a296c49889cb10ce2a7459684fb12322e4a4e5c9311529271e05384b491f7200c00588b5169621dc9e3908317cd223639b8f48851f029c10a8219045212d406e807501fa0a3c35d877d14b616bc0f381ef0ac20ec40e98d8c851f029c25a8ae501fa03dc25182150432082c33a8545051e022c96e90928a8b08dc11c828e896b3b4c57240a7842a1de405341cb83ce06642b181ef03a635e208cc6530231)))) (q (q (ReplayFast.packedGroup 6 0x45c331930b04b60726498855b169e2bec0a7c2791b51045e91d8219191e08a43e4930b05ca1bd445187f917f5043620f8414807f1de401f40df8bc6197c340403f801a1d1400b803f010f0bac2f5847f104d00fe3bd803f2476323c11480172532453c04380df02861cdc45f8f2508d6009c64782292616197c39b88b510ee0b94839917116cd037e91d8017229e021c1818c8f045223fc64b82ed253212c451e8c1f20e622fc3318eb9167e2d0c79b8b36810f323c00b814f11fe0d0c23c403f8ef200d600686cd0e8a151401a80170cf900d6271904e8023178c2f28a1a801b1de40088c8f19120c6400680170ef600a401a821b10061e3c465889511460d745788af315ee0bb44764035806a323c5108a1f1406282450a8a131446179418984bf0e72021a008c779001a08043bd8319002e086c40188cb006a045c01f80df00220f8c57140118ef61e54353875700520c4c00882c7191209dc818401186261e543538757005204340088381040d04363ca86a70eae00a45cd822b13ad037e6718b96807f045c3ab8035001a08043bd83190052005c10d88cb007e2bbc57889b315ee17841c080918d4e1a0201fc7570ef600a44018017062600fc1638c8904ee0dcc40087630f9a1a9c3d6403f86261d5c01488cb1006149c5ad823501be00fc008838113d6276c4fa83e513a100fe5f58bb304760242008c8b5116621dc41e803f0bc2112c086801081bf2d6c3ab8bd1127627c45ee8ba9127e2f945bd8381097e12748689201149e098c7229073078a0f3c0e481cf0b22037c2f482df1dfd08d65ad875700522e6c4eb8b97045717841c08680822f0034100877b063200a400b821b119619dc4018b1314122b645818b1115fe2c5c08b85e1045612fc35382c7200a32249a7908b1a52305c19d8d9e84030c64006877b0ef2086c11a8200840f081c4f543e389d62b9a11ac80313a6322411a82728633168418c88ea865f083c47542ef87c628620d8c0170f9d00d601a8ae70e7e2bc201ac7410e862eb2006c47f0019004625f8b60801b1de400685a10ef600d2006c5a100221dec1978779001904465c98aff15c6279c0d8400d802e0444177800d04310a9e32c82a685df17b41774111802e037407f802904521f74088835d15c62b64576873921c63ee2088c41f1412044450942ef887200e40fc8a2e82231d5c13140118ef21dec19780dd0b4204444018a67002104461978111025b03bc15041118b421dec114832f01ba04b42ae92bf05de2c9454c81110d5613ea2d0c32f01fa029a153c2e50d6a1bd445188a5111e220402482a715b1053e114814e806b005c01480350eae1536504835d15b1149e5098a23141e286450f8a1d07ca28520f7ca3715c62b7c1708a30801b003458b8af717420c4c39c81ee801b0bb41ae8a3715e22b640068af289d714ec576414f829e27fa20fca19142a14ec5094415943a28545048a0f142612fc3ab926a87c70d745764219921628844ff80290d4a08621a1ca17143228744cc8a150a821cdc18dc1d1106d053e50b89990afe285c5108a15140628240a78a0e85730d7457942199442284c5018a0904f21ce415f4215896228f41768dd50417198c51642078a76276a0f9c35d15ed04de571835d142503fe6438a4d0d5229b2053d14f002f029c00b831701fe08f45758ed301960f8a07fc0ff120a04da07fcae5124603fc00b8317099629d42d280a725f6060c3bd87b1106104de572892301fe241c10a8017062e029c4918745040e17c489983e281ff029c5728745002e0c5c483813703e603fc10586ee81ff005c0538ae50e8a0c5c483813703e61cd407980ff09a104de48380a715ca1d1409b87a9002e0c5c05380f7122904de48380a715ca1d1400b8317026e07fc73f87350be208546204137814e005c18b881115c9005e09b8017128e029a09bc0a7002e04dc10c84cb120e03bc23f865a843304dc572801715320ae483e8ec7042a0864186877b063627044018779004648ec38488b30ec621d44008bf9068607ba15ccc8915322b9410a8219190a1de494c8a670572200c459876310ea2004235831b02861a541a1c479159619742d0431b802e029c2f8831b014e33b41f142b9826e101c00b413795ca005c09b877b120a174c2b1841f014d04de10a8905190a0d0c15c847f026d0ae648282b9190a08541a1c21915ca1de45338a99138216b215cc219042a2b9400b877b08f21de415c890514ce270454c929902861cdc3b1880108d619743e586890786462215cc017014e0c6c20a413795ca005c05384c501ee251439340418cba273a00bc0a7002e2b9411e87a3062a2bac3a68136802f010418a82b9002e029c11e87450db2082c3ea42b980820c54053823d128104de3c0834e8083241410a8779026e010491d8c8f0f1600a4644821910061c2434a8803116620f4498847907963a9459a89ce826f005c09b80fd20c613ac83442af93ee16145eb414393e22f9453185f717a22c4457781d105d2050a09bc0170f1604dc07b847f1095005e0538017055e1e8c57242af802e2a643c580a70e8a0abc10a8315047a2bac76b884f1382086436c929905720d0c40184d90a9a22fc06e8eb91262149a2a6ced3055d0ae600b8639055f241410a82af0f161de4020923b04321a546448618855f11fc76080168083) (q (ReplayFast.packedGroup 6 0x1ed400640d7814e00d40068749002203f473f831516360732053c00d006a005c971800d006a1d2400b80a71dba07dc3eb811d0039029e00680350e92005c36c8011014e19dc46580a9001a1d2418a835302a605540ab80fd002e0c0c62b877b083e2d12053c00d0e9200d436c82a0806b1de401a800d014e0c5400880cd01ae1ec463140d7a4ee0e643a48315002e43341ab88e92246169491182d10d22474c2d186de806b1de40b7800d062a029c06b82411486004400081ff0e92005c102880311b2040c31d89dd0bbe18b48fd84410ef616342d2853903ce00d44e98b070276238c4c185d10d02247487a420584821faa0ffc749062a17ac4c288d881af029c006801702de07dc76e80d682df029c0068749062a0d4c09289dd01ef131435e40a78ef200440068749062a005c07b816f11b227742f58aeb00021dec2ae92bf07b6029a0f2c65f22e105be006801101ee07fc3a48315002e05bc12392e1012a09ac1a8416f8022005c0068749062a05bc06880cb04f905be0068749062a4b9a07bc32f001a0c54008816f0e9203dc39787eb04821f1207bc16f001a004407b8315053d05be0f2800d094a00443a481cd002e13a4029816e83cb00440e7c0f70541073600b8faa8393162426d41958d9a246a053c027004a19f4493408981122ec2008ced3001b003418b801120fa029a008c0110e8e00340e484cb03061af20c0c55509e105be33d813f804e0ff472d840d004d03e64cc8a0f00ba27fa008c00d01f205ec07c800d062e065410786e50022060c14f401181f21de43bd813f040a00a400b800d12ea07340c088cb229e00442ad81e51d9e23247348fcd02dd004651087530021065609f81cd001a005c5a484d9040e1de43bd80290f9e1f7476780dd039e0ae43a988f1032a197c3ca8262840f073400680f9062e005c17591b30ece0de2102c00d002e3b0c8a7413f839a03e40068183027d08062f893ac827f003418b80172726128c1bc869d0ee215d4366813e83e710e464541cf94421d4c0e741ef96f62f0c2168be2836310dc04d40f9839206c400b80f9229d079633c89310ab609320e7ca13142a107c13141c9802e06c40e482b3229d07260e6800d062e06c44c481cf03f207220e7c017272600320e6c1b1002e04b48a74011944200444cc8a1d070e1a8434041c9862e005c148872283633b3c00641af862e005c9e0872282e30a2c04d414f9d1226da09bce891fdd045e1818a21083e27fc50487a7029d04463bd855a821b1b54369809a801b00344d380a681bf005c4b6400d8ef2003201aca7702e200d432f8999142628644ae85491432257450b81cd0f7900d64f88bd117862e5c346898a801b003400b87ae801b037c00b800d006a04443c78c8f19121dec2a6810d100600a40e48763100208041ae8aef0cbe23c2088c5f10d9a045c91e40df826e00d4006801701be06bc3bd81b104360bb4647923b0f9204441ae873915da2b74374863e836317ac8b2832d24fd06be06f8137001a1d1c3bd821b05da323c00b81af0f920d740f741af802e0c0c93e85b5191e32242628205096228f46d38c1f112a1d8c46290731146200441686630dee2dbc5a789c9147e2d0c342845081bf005c3bd821b01bd04de01a85eb001a1d1c00b86cd022e246c3268137043606bc75541378be21d1c295851f0ca9045e366934f272900d600b87af001a00d43bd81b1002e086c4658c89022e323c3c787cf0e6e04dc0e441b186d64a6209bc4a71169045e0068035022e1dec644801704aa086c94c87cf0e6e1a9c1394117806a005c08b821b05da32244658b2106ba2b644d98adf15de1d5c2c5873720e612743bd8aec822f00d400b8a03141e086c4cc858b14121d5c6448a1d0e6e1ae47928032806b005c01a877b022e29b457b8b17144617045f782e11919045e00b80350ef6037c91d930b05720d741538af0806b005c01a87ae821b005c203914e806b005c3bd80df001a00d412a930b05ca2a641779299021a453c3e4835d080e04dc0e88af115b22ba439c86590982087421788a70b1a0fba01ac77b24fa005c06f810d04520bb401a835d15c62bc456c8aed15be1ce432c8757149500d600b877b01be0c0c00680350cee0852086c6ab2615037e18189ff1432280c50489990f4e1aac1c8858503a210bc60681e5183900fe2138f86806b17b4641400d8ef232243bd81b10052045c0068017006a04343c7803f03e6323c00b81c900520d7406f8aee821b200c01485f10d9a1a648b08277269e04345ad85170c9e15343ab82bf15ee1d5c17682bf20e62bb424e8ade806b086c01a41b1865e00d208bcc89001a00d408b821b0f1e1dec00b81cf02e206c439b8a9925321d8c400846b0cbe08060198a02839f003401a81170ef6086c0d89299002e23c40e4c2b9144105c65048b170cbe2c420a1c14313c615f44e841438b1615fc5b441178e8a005c2f886cd0d324d3c9d6403f9006323c5108a03141228545098a1d0bc60c4c5ac40358ef200fc0068745002e1dec01a821903e648ec00b8219191e00a41818229022e4c2c17282b901be050c2f581710c9e198c322934f039105c600b821926160b943ee923b229e323c0148303045224c42ad8c230ec6231483988011082125451e8bf922aa098c1e1846701ba3cac92b8170822f086418186b31c86) (ReplayFast.packedGroup 6 0xdbc1f18b0d15760d545eb43e3802e458c2bc8e8c86df2c2455983551791019e630872f01f6039434c8437021a15c403381a285ff04741a8838f06de0bfc79b8aab26562c0a17fcb0d05fe2aea1b7cb0915660bfe188836e829b29c407d80ad002e17e42d685d1020a05d417f872f099216d43bf83e300ce053458243e38346119c0ee870107c516d607d835708da0e5421b845b11ad0bfe07d801709e6144c3bf814d08da31e4729845b05fe16d22e8c5ad0ba213240d6823725f249922e9c7330e5e1cac11e8e3d0fee12e495345d19616005c2ce80fb09e60f0c5e28e8c8b6b012c79d40b181621cd22d6c0fb015a005c831817b078605e400e81f902822b5430488711e4a168e5f98249163102c62fa81f4815b168c2d687791b56005c8b180fb015a13bc27a84c90786007474681f924ee2a62056cdab01f63b1c2fc83d9004e12c415f873318e616d433a83f5016202b22dac8f1270a2a646308e8d27220f245c045ad8b461d242d3c0170bf21ffa0cdc7370336437456445a381f63b1c00b85f922c6142452d8dab1892433c3408e8d108e1c6439085e107860afc27a853902161682284c0fb1065042e71e810b0a122ed22d0cb4d07922df22bac57517b228f471645758b062c8c8f58b848abb2f6c2c18b86828b0514217454d847a2baa217c737085d152657580cb25cd066e357819a8a7f1d3411e867111c102ee05d840d802e3df21d5c22306330c7c18c40b5816a0eac7f6800e86cf080425d9115081a105a1a5c559102e08dc18f801b094e23a4575401180224da20ddc74d047a19c474b86d90ccd000e07d855903be0d2c1b39313102e13d4397804b0376068c0018105051a1a7229ac671267907de2fc82250a5615641ec84ed09ea41e4399853303ee07e493284311312048428c877d09da1cbc39585350cea09d409f8f348a6b12e431e452b83be03ec46e8366817b3c5402880bd08cd049e04f81268a4f210429242b1856216aa256c23905e609d2062c4ad00d20be406242cfa20a015411c82cf24d10156104834504121de490c80550039147e035851f011a4c9c07688d68a3f3b1c1ed915f0c6648aa093c3a7163e025c093451b8a3600720fac1f5003a08e436c451b864231aa068c3150e9a27749e48aeb01a218b439a44e3847a1d3c2714501824a31d48fd44fb84ca13ec3bf87070f65099603580fb210e076427d803505f6441410482650c560d1408e903f069913ee3a487790cea13c611e84e289d703ec4d644e38db218aa25cc09905ae311a253c4c7137507d600e8321023a07d21cfc39f103912961d986f889270e646ca448580360c7c11b92e688ff0a04882446d844607e4785446b83f2088a226cc5d0d2d0b1e006877e850b1dfc1638179050a0072225c2090fb618aa220c16302ca421a05cc4c702f610e48268179094645843b780b8885f22cc90b8680882b131c20a441f813210dc2068834882b169c5ef440d886e121422f43fda30613ca1f7c47b0d310f8e34c869723ce06c21e7c75706fa22521abc357068905c63c68170858b10e49c141a7898e11320b8c4390976445424a80b70de61acc0d382c50d36169c0b843c58bc217ca1cec325205d0e0614383a886e7178413e436b8076028a1abc28d0b7d0d0e087869a867f12ac828433b8d664032121c43904860ef2197c28726661b441d44319846e1a0a177c3b50b950686390827282d7048c341905302d60b4c11b81a1163e450c29a416b82461a0c829816b05a629a2176c7490d9a08f410042e58be217f2126c5f904990b7e2fc8c4a857f3b1c46042b987a617ba063c0c70cf90ade3548a4e85671d547f142a78e6e3bca14fc5870c2d0a461c386fa850717ac43e40af8a7e02ba0e6c1cd1f39097639b825c84fb1d54349427387020cfa135c75708d9058632e816084cf026431a424d879a0f244a74247a346473211dc39d047249a210fc42902f2087a11ac07f09261acc998422b8e920c741cc835111d20c740c1821f8b86209a10ec3e119a508661cc85ff068d085639a886309dd064e3a483990325083e83c90630a66158204ec7490732027493b42078efa19ea102d133020d07fe8a19372831b401413e416f8e9e2d5c82d41538b0641ca0a6c28d068904ee21c9161007a0aac24880971fe5045e8b08039050a0074372904d01b2099a00fc79f003d0446266874713aa29d2081c1bf013503be21c916105562d4424286dc806b3e240d140119d0a1b02006c00d062a00d4077877b002249dc0bb81030506199c520874907323b5c0c9410382ee0e6400c84b9057614ac244890c81df00343a48315002e00441cc9277219a0d3a008c0350022040c008803501e603bc0068ed70e920c5400b8f7d039a0d3c973839f09960632081c20f056d03be01a801101e60a8206bc8130f4d00d60068749002e00d41cc834724ee36540c181f70fa64332053c01725c500d63bc8034810f0f1c7594035801a00d43da8035014e021c00680bb0482005c10f800d062a029c04386a31635021e053800d006a035c0438ed3041e03bc3e94087814e003401a808704821652043c017001a0c5401a87490db2029c0818517069e3a8c06b808706061dec088811718ae146c2804111814e00343a480d7010e0442081c0170cfa003405380d7062a053458d4087802e021a06bc03501ae))) (q (ReplayFast.packedGroup 6 0x1a603b810b00d201dc08783c300ce005c08a86a117e5045651a8aaf0e6e326443b88b5016327ec2c28bda80d3045403b877f021e07fc17d80670bf2042c2148069016216bc52d8209003a07d417b8189069206cc6b24069873a0a1c3c881bd00d2111c1a140b1898e02c41d9411580ee043c0ff8067002e2abc39b8115146a0b7c08c906314b62f6c4fd8bb516aa150430a4119a4fa28d439b82df116a21dc20c411580ee1dfc08781ff00ce005c55782fb0e6e0984831813f022a1cdc08c819a827f1e444748453236e059a08cd27d18921cdc45f8eb906aa0ccc5aa41158d5a2d845b98a9b16462bf45be8b6906220dca087c74d09e1042e27984c90c5502c639480b080ef01dc3bc85f900ee019c00b899b14ce043c06e810b253204540058675027e3a9c08c413f81e21d24370801d063e08dc1a9873502ae0554274813e822b17e4085929901ba299c00b899b270a0d146288a99022a1c9432788f1085e2b3208ac7490399043e03b85f914ce009c033801713361cdc0859299021e3a9c45a8877022a002c4788b7717d104560338077021e17e4085929900ae299c0138749002e266c39b823d0db2199c74b864f113e23c45eb8baf07762f22087c5f902160d1c02b82ed0bf2002c085929914ce005c4cd8a99020a0f0c279872f0a3608dc932876b03f21a62085c74906ad01de0858067002e266c39b85f9029a431c3bf80770b5e312494c811501ba043c26c88b510ee061c0cb8015078604143278222830f4a64624899b0e6e17e426c88b30fde2b541498b18821f045407880dd0efe042c033814d218e01dc52d8c490dc2061c1f786c50a664a6400b899b0bf208dc1cb846d021e1a1c213804b04ea193c08c86af134a297451f8a5514b207442a08150830f045403b80670fe904560858067029a431c03b8017022a2f6c4cd8737253231242fc84d9118a21b445a87e510ee296c5f98a71214a0f0c27a89090a72016c2e383b905490456033807707c606c439584c9022a061a0d8c067029a431c03b833c821f31e4087828b03621a5a1f1c07700ce0f8c39781ad046e07e493284310d3204847a943e3829a431c19ec4f309de0f0c29c801714b64a6462480ad13361cdc462810510da0dbc91c89fa85ef047419e407782161dfc033814d218e01dc1fe841107c617e426c8737002e266c51a88b510ee03c406e801d046e110483c815702c604641a6864f05ee4862220c5f909b210661e18c988823131c37083b287fb131c00b899b0b661a2c2d3872907660abc1f185e30eba131c8d8861d084e0c4413c88e7217101de263877f0216019c0a690c7002e266c39b85f920c60f0c1ab872907660f8c26c8a35193616cc34582af0c3a01dc85243e3802e060c3c3801d029208dc1cb930308661b7203bc07713f50ece8269161007205240df86fe873f1b840774357802e1ffa14bc3fb17d9053600b81590efe19c4392814d09e6144c74b410b80ce0a5c085435596c22dcc79b8b68868b0c6429942978bf21aec00b8185133649f42fc80270ef20a5a17fcb6107c22df214bc5f90962002c33a8181083230f20c2d385047a1d2436c839f030909965b08b8516e62da451e823284c317e41ec41198e6e22d443b9083085e2b22085c0670bf21aec00b877f02160534130927d014a27ec5ed8a71170e04645f6426181ba49f44cd8737118a1f040c0836f17da194c3dd89c88303041458785a0829b03c40ac86710cce3a5a085c5f90d76019c00b810b030205340ffc319098a155446381fe829b49f44cd87371892066c0a68b0e83372d341aa8bd4830317e4419410ba4fa17e435d8017133605640c08a5b07b2042a0c0c74d0b4d042e39b9063189222cc424818109e613d425e87250a72193c632810a820b1cdc0cd90dd14c9019e0338ec7002e17e408281bb0e921de4104862b089606b41a28429023a05e436c83c30e6a153413085df0822002c302929d10e2125475c8f2505fe1d7c1d9860110e221cc75c8f2511460bfc37c8b6283b3082440b41bb81f6421c0ec806b04ca1dfc17d910504120d1427c8441095a235c14b84ab2215041603380fb0bf208241ec802080cf17e403381050ef2299a082c067015b1abc53840679d8e005c2fc80670c9e458c0568749020a06ec01386530ffe07341ab87250eaa29945d6858f07f9041600b91631d8e17e428481050c9e1cdc2fc80270e4a194c1b78355978e2df45d68499046502b60338ec70bf20d541f18a3f105e194c05643e38376005c8b180fb1d8e0f8c52d8c4907fa0d5a0ddcec7230a06ec1b743fd81f6193c76387370af222d48fe88bf10ee219c75c91f10672109c11184f50a720fca111c0170bf20f0c28982231d2e07e434e8c9887c7005c2fc906302f61ffc23583c30a261d3401c8c9910e23c942d18ad486df32745a143579d8e2cfc32e8653179a06ec5e34355802e458c07d87370bf214246d58c49116a22fc43b91f10bf23ae42848dab1d8e296c2b48bce829b194c5aa410581f60f642794067802e1cdc2fc814d0e92009c8b1806714ba04143ff8a58820b3b1c52a85410eaa15e4261858f046622cc24f884914da3b54056c1bb14c9019e0a680ad00ce04141cc835680cf05342fc80fb015a1d240e6873318e61ee403383fd0bf2005c3ff8a990992458c1e193e90c124994438838f1e4a) (q (ReplayFast.packedGroup 6 0x3ffc5478a9b076a1adc92c89708097005c001805500c206248b182fb0ebe0764025883f031621dc7ea405580c21de45aa8bdb00c204fc00180ab015a05540d28653046217841e58547037a1d6402a41f785f60b3a02ac159002e272c56a8bf300aa27ec0fb82d8837b194c1e581bc834b02ac0ac8bec815b02ac0ac813f16da499c11185e10e6e02b40528a3f0d5e3d22056c22317b6194c2f08017015a0692111c73717aa2d3453283cb0a8e1abc04941ff84b2008a02ac2fb08fe01520aac2fb06324c240148055220a08e413f828125d649a2055c5f90156088c09f40ab80c21de45aa800300c20554497893105f6012c5f680ab03fe2ed2055c5f9261200a42c084fb06de02aa025c74d047a1de433893b70db2012c29f86c90d96026c090839724320d32132c31d205d06c603584fb08ae381a0aac00300c204fc3bc8154834b160408281b10c010556132826b17b624c42c0815504da029451f86af034909b605686530379055653286af02a909ae3a6823d0a69099649885f909b228d45b681a4827f000c49780618006018409f8017031306241e5852c84c30e0c56a424d892a2fc2123c87f110226fc4528495008908de0c281a88413445420f8417097504fe09f806100060822048c6510bc2024210cc4bf0652098a104c5f90412086411186a70bf2002c5cd85e1174609641e8802315321a0210cc2090bf2002c33a83c3044624c42ad8b9316622e245cd83e1093e289c7038e591c2104fe11e8061027e000c10c812324d21a0c98e8e3d25e20c342718209071e1d3439b8eab046e0f2c5a18afb147e160486082e5169d08de353873717262cc45298aff093e1974174875720e643e401180391739086603083c3027e000c2fc82090432088e1e58478843308f43a68219021e294a10cc73716622e4c5c486a7093e08cc5c7865d1c5e228c43990cf22e200a41b38b9c841334445d041ff8bc2194c8aa81f7907e21dc30241f59082137a0afc1230c6e486c9b98e8708990186001801700c2061c0c4815f033507660c48761070606048aa8aaa83370e0c55d415f802e0e0c0af8a8e82ab1cdc21f809389fa1c6c38e90f30c0d02062f087370c02437443c871d241d018600180170bf2066c0308675001602040498bd5015605541358b0d07a22f6a0aac02304b22f6a055cbd51686156c49881d9174d024e35385810126055409c903281031a9c5538b9316622e6c24f813d01022dfc438887317461ad45298f2511462e7437c8115075a4cac57f4061833604fc00180ab03ea46140ac8b4300c208c45eb82ed17b501864988ba71686005c55d874d047a1b6430884450bf21624014806114ba01ac27d84570fbd01863539071177612fc174915b16fe46ec43c887b092e128442087e909be0a9444e80eb00c20af40bd879b161a203c29186be83eb1a9c00187370b02024c45a88b310ee20f426a81591261024e38d871d014a149432e809281571a9c5c98b31093e19745bf8a5309c62cc45c987370bf22e241198b8f01561a245ce85f104860bb42e983b2815724c42ad823d005201ac27d8e1108ae02ac0bd86471ea60c020cdc13f0006005c2fc8ad117b22e845a985810a8e066c33a800b17d61a245f781bd14ce07d45fa83d10476095428f8bcd13f2466c07488430f861eea0facbeb17b22d4c5d085470ab62ecc0ecc3e107ea381a0dec5470b0206948b481b18e3a149c43c419b97b22d4c0018ba10a8e16042fc819b034a299c3c784e305da2fd20d2c73709f9066e3ab8bf5270a2c5a0c5c383159106261c18aa6830f0e0c56841859142052a0afc761093e445c2a3886705dd04fe25885f900060f5400b8bb726122cbc0858185047a057c09f931d124a304447a818707063ffa0c3c65d20ca228c252415f8ab624c46f7413f8bf2000c5db83d50962042c6179309165e1cdc459883d116a21dc0c2813f0a723a3427e939902bd061633a800b1be5060655d91af154d055639b88b5116621dc41e815f027a05520afc4d51741055626a8b9a829b30cc746413f89620f540ac8137976e24c40858dee80ef1d242494067849a2d7a001c0670efa019c001855903b1000e03381370ef617e4001834b0ab2205c11b807701e2005c0058675027e09d4025815f0a320d34218814d02aa025c0d241559036062a0a6c59b073e3e9416a8b40827f156440b8003046e17e41a581fd00160c6403b82db04da04fc1238fed060e499496e84ed05aa0f0c8dd8bf4827f0b6c2fc867500161564263859b073e41e472f82d50786386c8dd8c7f08122d4a09bc0670ef6019c09b8003002e458c2fc8a670ab2002c17a81431892060209bc01702b207da03bc55921fe417c0018817046e23a42184003800614aa033c07700d2019a085ca3d17b227845a9406981e218aa033c0670ef201a2033c06700d201dc2fc810b023204fc10c81370412146a09bc4290e92131c09b413f8e9213c208cc1150e9210a4104801d0a3606b408e904d0eda0d42085c06900ce005c55785f9004e1cdc258927d165e042c08c81ff001619d409f868907860f248318264827f2e045eb89f7175e2fbc24c8541187a18fa08cc06900ce0612085c069165e019c93e8017155e17e401380770e6e042c0ff811504c2418c0cd8a990666099208ac31d073240ba085c2ed0d9a4034201933f2085) (ReplayFast.packedGroup 6 0x17e43bc8024813b000c017809c83430d844ff418d80222c544fb8bc909b21cdc0d08680828b10e41d993690e621ca40c6409d83ea000c0d2809d15a228040de81d9154e051455d41d983ee2aec5688ec701f619ac55581d90af2264a0eccad10d4e2aec001845d0df222ac43688a303b20ed42e585c90a72163c8348ab283b32b443538737112a07643bf41f780062a041bd875708ba2b4455d86a70e6e19ac83986f90b0615e44518a9b156621cc142917123e506f604e81a5037a2a04557868b000611745688abb0e6e1dfc08a91f3045e2a3a0dec09d15762abc345800308ba2b4435387370eae07da0a2cfff037902760d2809d028a000c8868383049e15e40bd925c849f000c127877e828b000c886809d034a051412b91ed06c20e0c35390cf10ce284c5048757085e3a3c13684d707860f340e38d59246a4c020a2c003221a069404e81f50bf203ec13a85831ab201ac0a28d2d003a00d43a48e8884eb000c1c1877f0e9247b435388f123e60d8476385f914121d5c34085e1143e19f4158426d8e6e284c504837d0ec63a343f983cd141e1f1c84341459c76460a04ec1a50006443455788d50b0a02740a29241049f045447891f2828b000c8f686a704da000c557824e813b000c88691ed028a1dfc04e83470306129a0a2c00311aa2abc0a2826d8eae09ae1b08a08828b07d41b086a70e6e16143b187c30006051450b87bb01ba1eac83141458b0a1cdc35388c510ae3cdc968855502890986001924084bf28642c2899884af160462d424f805210bc62d836101d22662118ca190b02284a0a3c14711ed088e0748a1284031d3497b8e41267906f60de8a8e83ef19ac83941458d4e051474741f58006258a0ecc11512c106f61e59117093e207c12f8424834b17e4001822483271314230864a82574b9c76e85b106a20254095404192fe12c2001c01700060104557916306f618840c5c1770c5505ae3f8908082b72db45d140e797ae160c5c040cb811a10dc25486dc815b2f542c18b7c81272f642bc8bcc80c32f642c18b8480970ee4905404180821dec0b54041802e000c025818900c201040c580c50126056c06580ad02bd032e00b8003018a06242f085f9022a1de453380cb161e1d5438e88a902f60954073838d18a5062e001819302d502b65cf8653046101060b58017000601843bc804080c30184056414f87920f9c35b40ad802e000c02580ad029e062c0d24189831226320d2c74f002e000c06587990d4e187c39b85f9173e19d424f923f073206943cc861f173e127c3aa8753187a22a40af82550961069644a90df20e6219c1dc82568317187c2c285790bae05ec454414f815a005c001804b01961e6430f814f173e127c35387370c421d5c459925110ea420c4c6414f898a1d3c00b80030c3e16142bc85d7029e22a20c4c3631591032e3cc813f0ca20d8c4c640ad802e000c3cc86a70096187c39b85f9173e0ec433a800b0ac230fc91f8749090a13e431f85d68097018400180170196012c001801700831e640498b9f03321884056875700822a9a025c04b00c31de40b5404b80964e143bf404b802e000c0258b9f0f32187c03086a70006005c39b849f031218843ab92508313127c32e86a70e6e25a44b28757117e41cc79283ad265505ae001815b802e48fa030c4c50006005c230806115761a2c2bc89b7156501861b18983187615e44db897c8097000c00b80cb00c2012c1358c8f002e000c0af86a1173e1de40ad415fa46e2b320adc0930e6e22cc43a883d15aa0d8c4c1824f12ed012e00180610ac219c43a68485047a28ec025801c80c3005c001806101974e1491f40c5a1da25da030c01700062e7c3cc865d07621a9c03080930c4202b43ab89cf154d02b61b1862112ee1d5c020409381260d8c055cabb0b022a9a049c9830b0225da030c017000615843a68485035a13bc02584f90201012e19080cb0a99000e0258003002e1dec130400380961dec025877d0096057c2fc800b00c2024c0018ba302b602b4062816b063a0a1c81793c1072a206c21e84371029024e025877d00c2000c2fc80ab0bf2299c5d1815b012502b62fc8bb70159057e087815e82d717e43c78a3524ce3a320afc04b0efa056400185f914ce2e8c0af8093a4ce1cdc3b9809282bf000c030815b974615ec2c4817b13f505562c38b86827f2b443288ac880c3012c3be80610ef6012a056c5f9001619d41ea8b2f029901865aa8061015a012c3cb85f90016000c00b83cb027e155c3ba857b1d1a1e3c0af873302d504fe1e58797176a12fc622853d027e3a94020883915a22c5c1e28bea827f2ed43ae83cb0f2e12fc6228ad516320c4415381378bc22fb2056c00317450186025877d00961dec4058b550006012c0308ba307961e5c0ac85f9015a1e3c7468bb50b0e162429e84bf07962fd44fd8b8717e6077c8438acb01ba07d443c40ad800601845d183cb0f2e02b45998e8c815b161c2c4875d02b21d3411e82010d660f2c00190c511461d745fa857b13f62e1c379843912510186025877d00961dec2fc8003002e2e8c5fa83ab00c102ae00b83aa80c32ed425f87970bf22d543b98a7116320f2c32e8041182643e45bf857b170e2fcc24a815a80831a9c020405589620f542ad81368097005c03080550336000c5579163009605640fb818b0706))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c24090730d66193c32b8a1f0bd60ad40ce404b94021cec4b1849f0dce28542a0823324ba012c6ac84b11842374c31f855b11aa131c0a283c3057d012e24f8a010e7628542a09241046649744b1804b0c9e195c4378a1f18b6156c2f584bf184a2a44307404b8dce012c1178c2b23e6143c33d400f80f6003a061c0fb035a00842778429111101ee2c185810b0a000c03d80ad0186056c0ec88cf0b4a000c056874f04b2446c06281251341030e984927d1d8e314a056cac513e22e5c1b18ec7131501ee2c0807b018602742c0858300f6030c0ab8189031a02b4073816f16c106360af815a83132e245ce8b9b02df195c11b415f87a6083410741578b0201ec06181570c9e195c7ec80ad07a62e6a0abc5810b0601ec0618a07093e1b9c0ab9309096236ac93e82ff098e38043068b7482af15e42f68581093e055c71788a30fc2056c0d7803882b715e4011929711520f4c07d820d0041055e2d98a590172294a061c749000617643ff8b9680f7161403d8076813b19bc60c407ba47e056c2ae8bc502ae27ea03bc00317cd003e24f81d90e92003c0fb849f001e1b9c03b86ab01fe48ec532818d0cae01ec45e8a5480f70f8403d86b3045a16342c78a59013a413203dc5ed209e458421392ad14b101de24f800f0e92458c03d9293159228cc71788a3114a223c44080c302de2254388871314fa062403b83d1251a089c2f686250d6a057a0c4ca7d098a28cc5408049159a22c435e416f8eaa1d5c4b08ab3150217b418e835e818701ec519849f252638bc455886d114a220442488211592030c55587110e261c542a083e11daa172c21186270c46142c2c981d505823bf203dc49f001e458c39d816f0cae062453282e900f622f41e88be9191e2c4c13c8e3e80f71cec24f8bad04662f1c03d817b13ea11dc1158b9a80f7127c39d854114ca2c4c3ab83110902482c35983af218201ec5f4416f8e76127c007874922c605bc0c48a6505d241cc11787550eae2fa45e38b130bda05ec18e83d113ea209c5d68477173505be39d849f001e458c06181f5063a0e6403b83d1044e085435986b52446057c2f6816e83eb1cec8b1849f03ea323c83990df0d6a43da0fac73b22c6127c0fa90df0eae2a6412c86208187458c100924f093e030c64786b521ee41ca100c49f001e1d248b185ed04020c741cc807706a21cd411382150d66488c827856f0385085686f86f30e361c5c54541c3a446413c24481c28403030c0fac6b300f5030e24f90df0de61c6c3ab8717114a2c0c440918e80f717b43a4891b1c8207d2025c49f009641ca007c74922c61b9c0018937158a299c53182e900f64e1411e8b110eae0c443b1848120e62004359864f0c8a145c00785f7270101ee373800b0cea41cc61e8c2b018601ec16541fd8e9a07de2f5823d03eb12cc16141d98dce1dfa0d7c2771139063629c88c30a39055e263815187a60afa0a6c5c51d3621a438e884917da3b545da41459d362014884413786221cfc25f82dd05ce0eb414e836d0ff61fbc424889b0526455c2f385e901c203ac2c985911dfd04be2f69160824f0f0c9864121898e10a410a40d58786214443483f2819717b41d9809d899e0b0a04ac125099a049c31840258bda10a441340118b1e0542001c09d0bf209fc00180d5014d000e04e827f0f6a025413f8011013a000c3be85f901961364006812f1dae2d243a68315127a3b4c20685950d7a00945758157024222e40fe874d069e093c0fc92851e0e10f42ee40cb8efa17e43a683150be21cd476b8b4914ce3b4c07e91b31cfe00e4012c3dd158617e433e8bb7004a053204ac09d04fe1ed404e827f1dae004418a800d000607dc07e8c6d03fa04dc2fc91b30efa2d242fc88cb0cee035c1818a671856051407780cb0d3226247d28094828b2b0c74686810bc246fa05dca35017628845098a0d0d42178c1e5888c815f25740578998826f17e43be88cb0cee035c18181f4815f28540578a128023027400887b504fd044e12f80bb11e2288205dc387133101361b28972802302742fc8145017602740a28ed7026e193c136800d000617e4089874d025e06340088ecf0d7a103421888e1144a01343818c56802300a45a4864f013a003400187370bf21e5c100801114e213643b18b190fd2148c12d8a24831b051431c809c828b04dc001809d001a2894330836512dd050613a89fe8227000c09b85f9022504de04e85f904fe02ec001809d04fe3b5c5a4826d001a1cdc0a2802911e204dc0088ecf0b2a03740fc8a7125ee1abc12b40118e9a0274006801117e504de04e827f1dae000c1368145005217e45a4800d026e3b3c2ca80dd03f229c451281af0d5e076438d8a3513f61bc40a08b86826f2d240148797026d051676b8b49001a17e47618797028a1d34175929914b623c40c641458f2e2d2415382b10c3a49f494c85b305c20fe42638145055d0ac63cb8b49026f29c435781370d010a9e12f89ff163a287a13fc09d001a000c98d8a2484eb0d944af426d858e0272130ca2306ca26520fac6db03e9095e51a8b78849f12e41d341f79da6027204bc74d0a91025683d9005012a025c99280070dc607d616a8ddc83b31cdc34088b30e42178441e8b9b087e137204ec09d0ef609820d2c58b271d027604e81a504c106f613c87571c7e0eb486041a58006) (q (ReplayFast.packedGroup 6 0x255c86381fe8053003c0ac8b9e804b003c547873b005201840078a3f16a602943558389173e0ba40248763004a1fa45a6938505da16f457d40498af216042c1804e804b2d4c51f82e907121aac0528913122e2cdc39d80251662020c57d929b1c7d00960528b53147e1cec3a4804915f60c741cc8351249e0324012810b03861acc2404049947e0e2439d80a516a61aac45a8893117e2cdc39f82e9062201245a780c9004a042c59f90730902130c3c24083897e14ec2c0873f05d20e243ab83cf0432098c86888a301d603840ae849d0cca184c2404061801e2d52027cb23167e057c5984029801e008e0018b46801f003c0118bd90ef22f6c011c00f00523aec007802300521de412591ec8053055c011c0290006003c01185810ef2288c03080928053008c00780030052288c50e817304bd00a6001800f009e16042c280610106000c0568173041a00a432585d6810701dc0b9927d02be00a2030cbe50b9e01845d0815f01ea1432027c093252e05cc2ec4023801e0354041800f004604243bc800f009e1e640ac8258809f003c39d8a6d0712013c5d085471766023c91d8bef0ea6039c1318b1702f62a0a047cbb30ab62e842a38a6d129a25240018be50e9217b41768beb140e0f84047817b162e025408584b11bf90256503854707c230dc25f83890e76082405a83c3026e4342047ca83040a3432027c00f009e16948218798809f003c0018be50e92057c5d9810b01fe15040128bef0ea6426c10f85c0804b1d240124023944a020c03b8023011e013c0b9809f02b208342fd80950585027e0cc85630189023e03b800f17ea19cc60c8077001e2fd4047820d0bf5023e1fa820d011e0a545da855b12624b1c6d78bec811f19cc06590568047020c03b84c700460834214801d1636310c092809f03061402027c00f17e9008e04184c700ee008c29c83b11d8a049a011c08300ee057c39d800f17ea05cc1068147003a083c1e1923f0306008c2c682fd084e1e5c53889fb009e2e1a011c20d003a060c3cb84c708522c6c0b9808f2556008c24c814c811f131c339820d003a0474214853302fe060c58d8c43004a4af40e5843b0ae60d3411c80010136023c06081668107003c04180d5a4622b42041c0d50106003c084c7791445039e18883890e761a940de40d581061de406a40c5818a079c2eb810923c1035600780e70e7629b45e683890eaa1e6406a85390a8e15045d08bb311863b1c821810b01fe17049d140d594da0e2439d8145174203541e88b1714da056c45e923a82b70c441c4873b037a22f45f7415189821d5427040d59766163c2378b8502b6163c260873f1daa0f84423884901aa3aca0a2ca6d028a3b1c5d9858f0986054476a815b813a2faa0a8c755108e2124428889510d2321c1e983f2828b1d5453685c1260e03245c240e780061de45f24083944a003c8b1923f00ee020c29c85470a82039c0b981271262056446382c2824f083400e8533023a222a073cba117660564863408398921cec3bf81730ce608345388bcf13f607449838b87010610a400e8ba3023a130442f854d0d4a2fb45f988b10ea2296c2d7855b07f63812047c41d1c15020e2998082804718544e8400f801e092c886808f001e092c2c08c5b001e023c2c1824b01ce131c4b1802306c21a2c0a88a9a81cf15e41259318811f003c125910d01ce003c1258127011e055c24f8a7d0cc6092c373830301ae458c62d814520e6151c2588753184a47cc12a855a82af092c9204127893e039c53e800f0cc6092c093808f8d56023a093c6e701ae458c83987552631039e00780e70243092c88640e7801e198c12586e7093e008c4b1830301ae458c04786ab024219ec3a681450962039c26392a081cf218435586f911461f8409380e6828b308466e41278d560f4c17182a504ee016c0ca8908824330ac614907281cf312452d85af184e41ca047c1a11465008e1258224801f003c011910c80f7064c863402380f6003c373861f0046056486381ff0efd008e52e82e900062f443738ba7013a2f545ed865707c2039c2ad893100524c24011817b016a2f5c0a588a1011d02d62f68a07007210e40978dcf1c820b3405a846281cf1d243ae80e7021636ac93e85750242131c4528539024e2dd2073c749041a057c061929880f7003c03d910c81930f4c1068533004101ee0078abb0c3e01ec0ac8bd501922f6c3ab83d11619032652e8abb07121aac39d88951146187c03d831900062f4432b808f03d62f6c5eb86b307a208ec2f680c880f7297435583890e76000c5e88bdb00f6156c4988b9301ce4e1495487a5032a2c345eb83110379039e1748ba701ce12fc355838917aa195c1f08157154a05145b941578ea630dc5038bd6828b0ba435583890e76434483981eb0786125435a84bb17ad039e25f86ab07121cec5dd875520e21d8c55283c30fd22dcc152805b0372119c327893480f72f6c3a48ba700062f4403d87550eae1d4c5dd8b0d17ae131c18e864080f71cec0018bd10dce01ec5ea866f255223bc359810b090101ee35583890e761d8c3f48895114621fc32b814b0a522f5c359804b8bda06bc34c400f8006003c02585790b06287412f8231142e283c1e984c701ea14345ba404b801e24cc373830312c6127c0018a0113fe035c50e873b0d56012c0ec83d11412) (ReplayFast.packedGroup 6 0x9c4429885510ea20ac67086eb14d501fe32e83c900fe43f430440af981a07c460040a7801a2be204bc2430bda1bf414385bf064a0b5c9e083811c660a8a044c0e312ce03740748ae3012e2b9c053838b011202b657b877915f1029e2c2857f15da43fc57440898d562b740448aed0ef64dc487f83c307a6312447e8aee81131aac39d849f04662ba483183c307a60224577409781ba03a402b8ae28113127c32e8b7e80f701ec04487831719022607d81df034501ee03d898712cd01ee035813101be2e3203cc07900f627aa03cc079002e2aec2628ec520b101ee03d801d00f2005c82a818f0202022418c8aec8113005c19889aa80f701e400b8abb20aa03c482c4079943201e41b2898280f3101c0904077802e4d3c1d482d32055014e04c8f56809b0ea4164902a808302fc184400f811239ba001c4911ef1000600180410002003c2f58268800700040018041002e084c06082688007010400080a700060002020c001009a0104096800e809b01343a6800f0bd6000418a8041012e090402986ef16361e84307405380020c540268041012e003c12087eb09fe0342026c001002e013476b83151da603cc0958749000605cc000804d1dae4d042a58001002e013476b800304364d0406b83030abe014c33d8c5f1bb20fd4516840b1b9d013600780010082005c10d807700f204b403a854b0abe05041fa807b015a013203cc001001e073c02040778002003c0208213015e086c636800d062a005c4ee855f00a601e43be83030cf601dc51280ff18ad02be00b80fd133a0ae41038560815b0d944b78979131a25641f0805d19a501ee5068a1f142a03e4246821c80ef19ec2a58303045205043cb80d704c21aac6ec820b015d01067698000801f00040068076801307449804003802e000c50e836513150006000877b024d000600080ad001e01ec07a8123050608440ce4001815a03542f5800f0082084403d874d01ea039c00488d3000202f406184f907ae00bc25840c38e9a030c2ad40bd90ca156c08e404180f6443406a80f5015a039c007866d001204640208d59096202f462d855b135102f610880fb00410106056800f01aa01ec3368119042203d4073806b017a457c02084eb03ba156c0b4801c81ab03d400780ad01ce01ec108807101a9046630680ac81cf039c3bc812681cf003c056821101cd043e2c682b681cf039c056810f0bd60672073c0ad021e17ac3a680f502320494073411d803a04748998884824f01ec92041258ab604660568825021f01ec07a80d58efe1d2406a4109893e453207fd0cd25c20de206ac42901a903d603d896281831cbc06040e7840a01ec00e811d11090386108801c81ab007408e86d925c20d42060c74f085222b400e40b38166221a056c07b00061752049c69f10bd01ee007821700064a0400782170182003c10b809301aa000c56283830ace048c5f28bd116f612742c18b5b126e003c14c8331168e12c403d80ad09a629ec59583d5185e3524101910f2022426a03dc003168e2b141c18b7b0ace01ec5cb8bb707aa30bc14f40d58126003c001856701aa1dfc1e8823b09c6096428f40d58006024c2b383190c962e5c5628be513e203a45e889f1168e4e6c24f823e8127024c10b800e8127000c9408092816b0dec1c18a80814b17b408b4093801e085c0018093014a02d402a40c58b1e4532052c00317ca02d400780a50962000c5a38bd103a6043c06240cb8eaa141a062cba9168e19d40058bdd07c238049a48fe105fa38542c78bc2816b02d4060c003012502d60018be50006003c05280b5168e2f445d4849f0a8203042ad810f00062ea45e88b470a82002c0d883e117b903060018bd1001e03ec0dd9087085231cc59c8571082a2f0a05ac003126e2d1c5e88ba90a822f9424f80b50ab6030406580c48183150433a800b018238441f0935d1c0d02d60018bd1168e2ea42a08937093e2f9c05a80cba70a0bb43e889f10f1e3c0205ac00317ce003c0528119016903060608b94818b2f4c4f98bab158e2e6424f8476818327bc23b8abe816b2f445d48b4717ba05bc5f140a5801e085c0018566813f0f84043409d810614aa04ac5591185020e07d83d326e1003e007877b2482025404188cf001e1dec0078083247e155c46383190039020e04f809503fa003c3bd8ad501061dec0074083813a02545fa8bed176a020c5aa80a502aa2e8a052c3e10cae2e8c4e18b8681072d54538916314fa02d41748657174614f406080a502f6020a060cba30d5631245e7857b20e21d8c83983c30fd2093205acb550d56195c05a808f146a0b540f58529030a1c2a05ac9b1189227ec5d1853d10bd02962f684390072099c0bd8c60813b003c3be800f11a2025404e800f0ef6003c8b18095247e1564461852b00ea03fc39d8bf513f62fb45aa8a71052e2e1c32b82e9093601740d28c0726ba301204fc77d001d0256001800f01271dec5f3408f8bda03ba041c2d514fa1e5c5fa8b5515aa2ed45f68ba316322fcc14b8c450cae12fc18885e5110501863aa858f056d013e2f6843901c9012629d858f02a100a63aa831a804b28cc3558ad08047288c35589fe801f008c00780088047003c5a18023001e1de45aa4023801e2a3c007802500461cec51f8b530d560e240148b4d00c22e7c1e88afb117a2d3c35a85e504f2))) (q (ReplayFast.packedGroup 6 0x2dc20d2c00d01cd059e0b380808343230c3be867310ca158201fc57f1e4a3ae401f90288097160c24e86ab070a120445a86b30fca012a0a2c0c1150a2602053c35d04960514053419d801a2f3a0ccc77b1575065e3b78696832b00342ce817b1335064e1118a00831b003404d41038906040a0c4ca9b135e017451941858d3e28a20b9c58f1c4e130c39f83e10a822f820b8c657018105b614383bd121e1a6a0b4c0170239057e3bc811c82af17947e5815680770f6401d84392361015e07b8057010203f40a6405780ae020206dc0db158903de040855520aa03c43a380f682bb0034090c2170135020e4d1808307a641e4090409782ee128c2df890f0d3100f604b803c82b70f846fe413d8e6e04f2002c0050b55056600089b2829f194c0a741578cae06a20aac0010fb9054e00087c8829b00043f64147800244c206dc0011569033e06780da828b000453740058d9e00120a0c00114a104fe32c8250827b1a844c7413b800248ca09cc6a90cc904de2c190d2825b1aa40964135884e4422098c6ab0d5228fc01a8b22825b12740a9412b8bca091204bc035012d049e5b288b4808722740218528824b00044d541138e760e2435588c4809b04741938017009a288a086cbd91e0227e2082c001021a0414502410d802e29e41ac8ad6820b0d7456b41018526000456c4037806e2b4206fc10d076d02ee88a810120c502a65a783e1175d028e0718a7281331cfc5da407986b20004579405180022ac2026c35d014d00be026802f01450136026802f00f10136026802f015205ec00080150872060c150877900a21c1c04c846680a31de4028809980da022c13d40518efa013c3bc831700ee005c23384af0e1a014400b8c5701762872026c02f20c6013401780a300f302a40bd81310029013607e8080805f02a43be817b0ef20f0c09384c707a60c941b5818300f200bc0268667036a01dc8d9841b169228d426c902b01320b5c46f864f020a1f3c344811306ba037a082c2af1d1a2f8a026c02f00f21de409380a907a60dac1928679020a0bf421a8d1703ae1c3c00091b300990416093802f0efa1de4054817b025606fc4268407010100be017807981521df43bc812707a60dac0c1832502f6005c3c38131037e01e43d8884c80f31df43bc812707a60dac00b8131015205ec19283c300f2193c38384630dba016c045800113360ea408282770d1616cc23981e080f3049c263877d0ef20f4c1b5801702621e1c0df80a902f6060c00e812d09564c0c1449285146a136428a84ef024a01e2082ca3509b204145f34127824e060c16183da825b02a40bd87790dba4ad409641318256065a093c183024e0f6a096c4af2492118a095c4390865049e150809a824b037449b82910c5102a60c1862b0152026a053c001014e29ca06fc00115da013c2c280df136502260988080805b00b4574408181120202091c21113d20072090c90900da2b4c00a411d80022e2a080c0cd033e040208cc77b009d041e4ed83e1139103fe0008ae106b20d745508017142103b62b2844281b70cb408340ab878648aa027c001009e0d64055801706ba08c2069c5e5096900d601a9087019a038201ac0d300d606cc10d803501da01c42f683a50efe045c1a0909501b61cd43b28c8b222210dc2b8808081db00d4035877b0bb61f8c885828103b500d6035803508c6084410b80e102ee05e407f88b701324414038804081a7046407680e0806b00d410b8e56806b047408c81df00e201ac070886501da05e406980d901b61b1c0b6860b0ab629d401a411d8c1a03840bc86c68233086c9e78071058e020207fc9b7088500f61d2803c81f31aa462a40f5800247e40068bec807f09dc01f856c81e71cec1e740ef8e822be2044c0170111013618b804c81cf000455c40e3936603a457140d7800247dc55540d5827e2b12061c40f01830304547800111f103060008add002e0d74506403d8bda090c1439035007a16fc19288bb27820cbc71982e4812f045404b40bd817a2a24000835915b502f6000801714160d7456d40b78afa02f2056c0010ef21fb2052c21b013700045de40898002453a040c001171901ee3538448809f2b8c2c08aec805b02b40608af90dce00b404089b302f62b643ab8aed009e0f0c57786a70e6e10e400682bb14e62bc41be865121ba160457182850171013e373802d010226cc0278439245605ec104404f805a2bbc21c86e7010226cc25d84950d4e419c03d8ae715c62b7429e83cb0cba182443c88731046228c70e86f306762bc2016caf90dce00b44d9808902f610e4915804e81131b9c01689b30ef62bb40bd8ad90eae0034539873b08720aec578812f0d660f4c5718add014a160432b81eb146d00b612a8ae708720aec578800d14e604bc369818f018200b426384cf07ee2b8c0838add226a156c55e408181822bb457b843901862bbc3538af9001a0aec12a802d14e62bc457384bd098e0e2c3288ae301d214ec0408fb913b20f0c41f817115b100b68268769001a29cc1c5843905762bc40c780c315ee00b41e1812f0d362bbc13b86a7027a04e492a887b0e3e2b643f98287146e0224195402da09a06fc21c8135005a12ec88a8aef016e1a9c04d8af9001a1b54539869b04ee0a2c92a8ad881a304ec07740c38b0a2bb4060c77b15f102f62f1869f1c72) (q (ReplayFast.packedGroup 6 0x7de345800106b204942c289b283eb07444d241f3814e2822014cabb155626bc2a0802883e30034744822083df06f451941ed86220c3c56c41e9814e28020f3c5a501bd079600d845b003a033401041e3814e283a056c131015907860538a1283bf0d6456c41dd890e020203cc07917e5076e31f80c080f3003403c8acc83b3047401281d78d5606f20eac377248505e60bc80de83a7131c06f41cf8486037a0e5c5110861071e12980de8387418c06f41bf884e02ee2bb80de8077131c05d803b034d05a60b48a22837b000494341bb864e06de3bd814c835b0c9c0a6419d8a7a03020cac539112e03020b9c75509864ecc39f8eb481b7036c5f3416188d203020afc73b070622fa06dc00d01b5056e39b866882af2aec79b8aaa82a326cc3a189da829f2fd40f28bf2828b297c4958894828345c45f240c981920202033c067018104c605381ac807317b421c812f00720b440fc86e5003a41340bf818309221da437f8a2f067e0aaa052c2170149048e121812282130f2406040bd862e02f207fc65d0181037e0ce8140818b1e4c00e40bf853e030200dc5f500360a34191803903f502f683e80808153195c07a409f866e0d6a04bc0bf03d1019603282651036078c0bb84a28127051455d408782ee11ec04b4049810e1e4417c8048810f0194024c17702ea037a007c77b001d00c6006815e801f0124007808703e6159401881b7009e003453e874915c600b42a8874501ea17943a987470e922b9c25f873d0d3e024c0bd8f7f15b1021e0078031031a1d1407a804f001a29f43a4804915c62bb456f808715de1de457b8217146e027c38d85e500962bca04fc49d0d521d1c3a48ae7097e1cf40ca8477136605ec56c87572775021e3a3874915ce1d1407a83e50aa101261ac8030806f03a47c04027878e0302007c74501ea06dc02787470e5226c400780271cf22e245d28b61017a0f1c23484db175e20fc3bc882b0f1a2ecc35486570469009e007874501ea06dc02787490e7a009c5718aed15d22b7c2c7809f15b9009e007874501ea031401380370182053c5b440378e8a03d401385e10bf20314018830f001a29f401b4027818a003c3a389b1036e009c5c78b9716ba163c3a280f50e8e1cf4598880702e63b54290842710922e7493d88691b662e82013c0c5001e1d1407a804f004e03045b4849907c2108432b87791799009e0628031061e003c3a389b10e8a03d40db804f001a29f439e87290eaa163c0438b7b009202a43618697084e05cc01340a997ca0e0c15b404983de01241594087806203142c7830f001e1d1c4d8874501ea06dc027800d14fa1cf407f81090bca2e045a780a9010d04262c7827d18620aca07fc0c50e8a03d40db87470ab6281c08480c0818b00c4007874713621d1407a81b7009e1cf407f8bbb16e603142f085e517a22f5c3bc855b140e2d0c258810b02b503163aa830f25de13da024c5e10bca2f8a007c00f01821d1c018874501ea06dc0068a7d0e921cf406287790091031675389b1009e195c0628ba715da2f5c1f0830f1031031675389b1018a2b9c5d7830f02ad031624f816f173a03145e4404997de2f6457b8bb3179a1794187827c801f1d1407a81b70e8e003c024855b140e1de45d98bcd16a62f64084c3e10e52163c0b98427032e3812024c00f0e8e00c43a280f5001a29f43a4804917b22bdc5d98be5179a0c3c2f0827d16a501260248747136200c43a280f5036e013c3a4873d0e521b0c99d855b004e1a5c7148427269205441f08131186e36847048aed02122f420a8cae7174a2ea418787550d1d04c61f081731d7e30dc6d08bc315d2042630d83cb061e13da024c0310e8a03d40068a7d0e921d1c07f8b8915c62e3c5cb830f0bc200de13e8026801f1d1c018874501ea06dc0068a7d0e9200dc07f8b8915c62e3c187800f172e178413e8b30801f03fc5c48b8f0b1e1b9c2ad8b31100e281c24f8e05001e37f201bc747001a035c37380310e8a03d40db804f001a29f401b81bb00922f0c5e88a6714c6163c1c48150809306ec0068a7d009e06dc3a280f500621d1c4d8855b140e06fc0248161018229644f183e10d5630dc42f4049801a458c02480c114b2195c1f0849f0d560ba40de40498b1e01240848130837f1d143a3818d140e156c0dd80f5036e29745a1865707c2381c174826f1b9d06ee0068125009e1d1407a8037031a06ec10b8bc283771d1407a81b7009e05862c78109018100de0b080c080631d1407a81b7009e003453e874715762aac5538779023a00dc56280d50d4e0f9454d803114660a6c56681f31566458c02440318e8a03d43a3800d15562b1401883c307ca2a6c3a48a73037606fc24a915f1c8e003456286a710aa3cdc5598243155e258445a41bf801a1d1407a874715560f9454d8729037e20fc4358fb90b9603740e3908703a226ba0dfc6a70f1a2d9437993a5159900c60189154806f063410b8779001a04745538747155612fc3a280f5036e013c53e8729146600948b181bf12c200dc868921303d506fe1748aab157603d40278a7d0ab6281c547865707c2127c0decc3720e506ee54083130eae12fc12e402d805a2bca049cae715e626cc25f80928373003409241b78e8e24c20dac6a903d906ce3aa857f112906c633d89cc835f1dec09241ad802e003451241a9836e) (ReplayFast.packedGroup 6 0x20a060c3ff018103861f080c081bf150406040d18a8e0302065c56509a1031621c80de817f05fc06f40ab8306037a04bc17b01bd023e26780de80fb132c06f407b87da0cba03bc755233101562bc80ca80771d5c1e0402995aa00a40c1807680532b543bd80df00523ffc06f8ad50ef62aec3bc811d00aa02c44d78ad5005229f43bd8abb007625840128f0080ab037c0148aa709822b5402a877b157615e43bc811d007601e401a80db091e0302014cad500aa1dec55d8779007601e408e80f7155603040b780f50e8a07dc56a8779023a01543bd8abb0182127c01d80f7155615042bc858f0b8a219c43984c312f6109c03c802501b624dc32e80290156447a02ac03b00f22b543bc811d004a2a6c04b808f126e234455d849d00aa037c216807b01ee2aac95684c30b1e14e403e833901020f0c8f48aae80f72a6c03c80df02c22a9a02acad511a22aec54d803b12c2009402a80f702f601ec553405591a2023c56a8779018a02fc02a40c59556234455d808f01b62a6c56a8779023a031455393a9150d031656a877911a22aec04789371536047401d8961098e05ec4d78aaf01f22a8c88440bf953600ec03c842d01be109c4688abb011e24dc56a80970ef204744b0817b05fa26bc2c68aaf012b07440da408f82ba2b5203dc9af155e02fa01dcad50ef204741f6811501ea29cc06286b300f62a6c01d8713126e085c3bd8a01027e2aea01dcad500f62a6c04b80c50d661de408e803b01be1d5408a8a7307da025401288951146034410b808e81a32a6c3bc811d01aa046c0cc407b95aa1de408e803b01be1d541f680f5012a00f403d40c595aa1de408e803b01be1d541f680f5012a1bf403dc0db126e1dec55d857900f500ee121803a8163127c060402595aa03140589231023a1a9c06d85ed0d522a6c01286cd01a2085c0d840d1816248c408e80250d4e036c06880ef14020d7453988b101c103be918811d0d4e036c10b802481a302c4918811d0d4e036c2f686a91536009408b80df01a21dec0ab40d1816248c408e86a701b617b455386a91536009408b80df10a2219c0cc8aab01a207448d7858f20350316918811d0d522a6c01280b10d4e036c01e8a810bda03443af891b018a09dc56a80ef10b22144400886700660dc4539838f0e9222c43bd91330eee2aec4da858d03022462077d231023a1aa454d80b10d4e036c0978ad5209e109c06f875d0ada408c2618aa701ee2aaa02cc0c1157614e47ff854100b22aaa058c0b100f103464d79231023a009435486a7153600d406d40b18d4a1a84519812101b502a60548299157602e405880d0817300bc02785790172037a068c0a901a224dc53e85ed019206c2068c299004a0474540837f0eae2aec44a88a301824a4c8f540b181524e4413b82990a8a193c08e8abb018247ac45187e1113902a608e829925922a040548e2b010502a652287fc812f160c0cc4095955e2b5408a804908b1023e1ae8a008107000453940738ef22b0400689af031207440398097096e32ca03fc2f3031901de315818c807700ec0c184a28077048c06d803b0d5240d4359807f0181018e0748045864e039a01dc03b012a2a6a01dc32700a100be0778081008a02c401780df0ef6121c0a6402f816201142ac80630106036c01780c1007615fc4ed89bd098600044d9831300ee1974083407780f2036c01d815113660114058813d07864dc407e80a880c700bc02280b1010215643bd82c5011d00be058877d008a00bc0588063002e003418b8001010201dc2ac88ff01fa19f451d4063836e02c201dc04501621dec01d806281530d644d7406380c60114058855305ea050a031c04501621e242a9802f07a6050c03185a8812b005c0f1403986b20562017c0ef01621dec02280b1007602c43be808f008a0254017803901620fd405484c7058a413421c85cd185902560228095016100be02281f9008a02c4017877b00770aa4047402f81621dec01d808f005e0fd4054c2d50db60a5c0aa408f81be15fc4fd403b808a02c44fd857f01be00bc0d381dd00761b84068403981ea0114058808f01de1dec060805703f600e405480db13f62ed40a5857f039e01e20fdc04501621df44fc857f01be077408e41558cea002c706408f811e03be058877b051d023e04780ee820f1df44fc40ef81be15fc058877b13f5023e058877d01621dec00083a3224e011405882a907ea1dec060829717ea00e48e586751bc901160008045011e1624472408f923e01160538045002e26bc2c48aa6808b26642c48a12807302c40fc89e50ef61b9c07a8081018202a401c8155011e01e436d85e5020e03bc1fa80990c4621fc440888f114a42740228427092a117c3068e0c81df17943bd8ffb0eea109c07788912139041e07a85e5018202a44f280b107be041c7fd859909960c142ab852f084e254c24a8401080a17747c28c7a820f041c07a408f842e023a0aac6b3025e0b5201cc081016207e44f2877b0dce00e416a86e70cf6030405480f5016227943bd80790db605547fd83f51c1a041e4038589020d055607a85e50dce19ec06080a9084e3a1c4a98e0d08020f8470d855702a907e605881f9012b02044328095040d07e61e980b112a2029c04089990ab215fc83c80de83ef17ac0709133136902c6058800d03ed052e0a586b5048d)))) (q (q (ReplayFast.packedGroup 6 0x1fc1b480b500aa16ec02780310ef2042c00c807900a2039c3ab88bf1e4a22cc41e88b51056019406880270fb20adc10182d9221211548aa81ab014203ac215859710ba1e74124805e80330034028800d14fa0154018800306d202d43ab80190bda039c0908027026a039200cc0550b761de408584b1001a000c1b480b50eae29f401880db07aa2edc07f8df32212192433a40078eae0c4412e4003801a1dec0928031000e033c03f800d0006012c4cd802f00c622d43f2807300de06f401c805d0031018e067804b0006003439d8063135d01ce3bc800d023a01d454d40638b76063c3bc800d0e7628cc08e818901260ba40e88073015d015600681ae80330ba41524007801a03343bd804b00061de40068007146604740c48abb01260ba408340078ef60034092804b0072000c0de803100de001c06d805d0ea601e438d875b05d2104c09487e7237a20b43248450800f1d4c03c877b0096000c3bc800d000d000e006801900062bf4540826b001a02d43bc877b020a2c5c03c821701b6160c08480ff0d11000e03c80550002003401480030e7601fc3a9806311c9022e3bd814680c700343bd829102490156031807901ba015c001800d00520e0c017873b0ea601fc3bc88c510ae21b4037877b0116015406b408b80ae27e45ec8195022e10b408d405580060034014838300fe1d4c39d806f0ef61de402a808b09862daa045c02f118a20b406e81d3022e13cc29c83c30216443c2278191084e27ac08780ba80ab000c0068029070601fc01787530e762314436806f0ef60374092849d07d201540454063800201fc03c875300061dec0dc800d00520e0c39d802f118a1f0408180630071040e001800d00520d643dd89b280df00340284019819e1dec00c83ed02ba036c01891bd00dd033e00680cd950202ce00081de80df036c1f680f50bc200340148383005e24dc03f8779023a0144092849d204a22d403782db077e04e2037c28701661e440378c210772303a03fc779001a01fa055c73b0ec61fcc00080bc8117074c5c8407b800204ac9318003024e040c14380db005e022c443801b064a007403d80cd015603d43aa8ecf00522abc04892148117022c0018f32811704ac001810301160a1c3c881a916e20b249e081c122f6033c0b3412b873a040a045c325050e0e0481793c101162dc416b88870f22079434d41038006049c06d8a35020621d40a68017029e2892093c21b0299040e0178bf502b627ea077c0ff023901060258040812f2a9c00b81e08083032c0208779035901060208097019501f6062845e8083000402081ad0195010606583270e7600bc02b877b00fa028c51b89b315da1aac02081d10e3e1bb203ec0cb037a032c18780390083015c0d286ab0ef60c9c4cd807d0eaa010409d885e80fb0c9c355812500ae0694074873b005e01f40f380bb084e03bc02881c700f21d4c5e040ef80ba1efc2284023814e008a065c13100ae2a9c4d7802514fa01642c68ad50b3e079c55d875501a2185205ec32b014e0c3c50140b78bc22232054c4bd03a6163c2bc8338812f0c9c08e409594661dec0544087954e161c0128fff004e4342042c0b50006458a03acaaf135e01642c68094800f01d439d8001023a049401c8359037a0744003812f05d22ffc2a18c0280ff0474354805080cf1d243db4065804e050a029c01703e5012e00c800115f20d6405e8ad4809329740588a6c80330004001877b010e0062003ca3715ee001c576404781222f62020c4c1034900860588e2e800f012c56f40038002010433f80070ef2000c1cd804700d6025c0bb8377220a18ac02992070041011e003800d005206ec0038041001a00a43bc80a5012e036c0288147085a04741c187530e6e042488440038742000a010c0ed08c5000e05280db0082001c00680291456025c00191050ef60ab4914819f008e0f0c0108bb6808f178c350875307062232001cedf000e1de43bd82db06f21cc4396830d0e66025c0ba80a501b601042f186a10ea60034014873700fe07c42dc82f900061ddc36b848b010a03d494e922902562e141c1812680071de4006858d020612240018047253a03d4914812b02e62d82020c00700f201240c6400781de1df40ba809702ee052c0ea837500ce01e405b839500ca062c3c880410612068c25183b7000e071417291cd09ce032c9f481ca816f3be41db40678296075404b8175014a036c0008b71220a05440338057170e02dc5da415181de1df45fa414b82ee0e84515801c81df02b43bf4067970e2e8c03380ee82870344838412b8e761d4c91481430256224c44788b51146061c54f819a82871ad408e413f833a098a09ec0a7144a005c0a6412f946e017456f41238326266208dcbd91c4e2eca08bc1d309dd03f652b8bda81f3074c05d405991a2029c07e89af010603e4540811702360164519411b8eaa1d4c56680c5015602ec397847b0d39045e4d78abb010628cc4cd802f004a2a6c0c4847d0f861d8c56a8779023a0ba424e810780e630848ea8c0280b3009455d93af114602c47178f0101fe016406d40fda46205a207cc9af010628cc4cd802f004a1d5c3b187c315aa0da455d8779015211f454d40f78ef62aec3bc811d0b1a079c0c08db2816f130c08480b681df130405b408380522a043ab802f244a00943b188010066) (q (ReplayFast.packedGroup 6 0x76c4d9401d801a012c557802f0ef21cdc5ec8aed06c2009450c401b8012003425e84f300d2026a00bc003002a0024025800d022a0a1c00d816d004e14cc21b822109e618ac22d817d0b720ab200ac00d0006012c557802f00121de406d873700ae299c00a873d0e8a03d400e877b004614e400b875501ae22fc02380e10986211491640178e5203140cb80168047000c00487290e8a03d4395800d00962abc01784ef09da03c41e183ef016e1dbc3aa8016803b036c00a877900121cac533800d00962abc017807900461d4c01884ec802b1de4533800d00962abc01780db0012073400e855909ca00b403c8015084e00cc49040158006012c00a403384ee009a016c00d0006012c017800900ae1de40e9875501ae13243978aaf0e6e0fbc00a86cd084e03d40548046803b00240e681d30eaa1324397877914ce00340258aaf005e036c39b8057005a1dec40b828d117e0fbc9c8869d1d721acc0058427023607ac00e402d801207340e987550ef2299c006804b155e00bc06d8079005a13d4018c3c324d900b600481cd03a6000c0258705005a02340368015151a119a016c00301da0052013c733278204ca011c0090ab214e43bc800d009600bc06d873700f21d4c0a288671146049408e80b10b9603fc71781f4803b012486f4017818a03e2007c0e127790026056804d001e06b40048023005e003c01c873b003a19fc000800306b200b43aa83350fde0e0c3b180e3015a0404195830d002e0a1c009880d028d005e00e867f0002000c0078359005a008c0718017001200bc193875509820e0c1c98041033a035a00bc045001f025c011800f135e005c0a9400f82620e1c39c801d004600bc0568009010600cc56a800301962aac25f8027006220ec0d988d1018a060415d81c90786003c06d80d5219d00c601187390106032c55584bf146601642c68809108e3edc0008031014500ce39c802300b216340658aab11a22aec0c083ea803b008c017800900f21d4c09e800d155e007455380cb155604fc09e80790046003400e89af155e2a9c53e808301962aac25f8a3300b216340178185108e202400080a3004e3edc018c19d013d009e00681d10331007609e800d01ce04f4011800d14fa01e43a980090ef6007401c8291028d0076011801c804b0e6418e8079270a03d418580d2804700040258025015a008c0dd877e804b008c056921500461cec1938085001200943ab8119116a1f9401380230012046403c8359006209dc92a403180061d5c19380850e7622d43f2889511464e4407a809101b600d451b81710085009e001802701b600d41ac8471146d009e0118119064e021407f88f0804b077c011c0230096014c54040238262008c468804e804729cc1c8808514fa002401d401d81d200e200cc0a700321ac4507801700a1006605389ff002e07ba004c13d001200c2009c77b00f5003e062904f0bda1a74168807d08ca31840258012801300642dd800912621a9c06d80230422007426680090a7200dc00786e70d4e036c34f80790046009c10d80250102047c298858d007a17b495881ed022200642dd821100661d743af80d10ea22bfc15d9391084e09dc923856a806f006400485bb1b8500ce2f680c5209e1a7400e808f01b202fc05d87350dfe003c0a4874b16a1009e00480190d5203445ae40098d52002403f8b868013008c00c85bb0d4e036c34f80790bda1b9c1088009018a413c00e808f01b202ec39a84910ed216dc3a582aa80131b9c35380db0d3e01e4011821b004a00d401e801900aa009c57f89bd006620ec4338008804f00dc3fd87ef0d4e036c011821b004a00d43af8026806f006402a805d255a1a9c06d869f00f2008c108821b004a17b400e803717124cac958839115c500de35380db0d3e01e401180190422007402a805d255a086c01280350eba13044bd858d205209dc02f803f006d017e4ed89fb099a003c0409391023e1d4429b4027842e009a02ec69f00f21a9c06d85ed084e1a7413b80230436009481487fb0fde085c35380db0046086c01280350ebe009a02ac0b1003100ce57f862f21c9009e00080a7024602f2011c1d7004500663558019037a008e3738025002e008a00cc6a701b6006410d80248033022c0d6400380aa00c4037849d0032015c2dd800d00060da405a875700fe1de425880271556037c02e81d30066109c742805f10ce0fa46d981d1135e05e45ba83c3221230d42818937181242342e1806680bf12742c180570b7620a444a88af187230d41e180c10ac2070c0b18bf68067006402a800d00060da405a803100de015c0138aab00ba074c06f8757017616346d982b710ce21a43888715126e1fe442480330a0a29cc070842901ea2514412405d81be1274030854f0b1e130c956871100f236cc21388690576212407a80e10a09009e02a85bb0ef212c4018806f093a160c00c8057001a000c1b480b50eae01fc39d80f3026e228c42b8027025a1bdc327817101fe1acc07a80db0e8a17ac32186451d0a413c03c91e300ba04842168e271b6209e452a405d80ae3a140e983f10175009e006800306d202d402a875700de1cec00c80570062035c06f83b90fb10066006800306d202d403f875700aa16ec53e804f118a21b4018801915362a9c0438065004e12f407b81bf22110066001800d14fa) (ReplayFast.packedGroup 4 0x19d40058005000e0024001805707ea03d400680b50ef2029c0448081009a035c0708011005e1a9c3ab8b0e80230a64222806b01f633540d1802b003e059463840078026033a002c013002e02cc3bc800d023a004c00b800101ea036c0068779002a299c00580b503de0c443ab873f0012000c0708007010205ac30184bd01ba1ad482f8079028e02e458e400180361d1400480030ef2015c000801100d6115c00e8079000a17c436680c6803b1dec0068013016a036c39b86a1003a01dc092401d8012074c0f881790c550046006801300121de406d805718a2005c03c801101de07bc3bc917110e6228c0268021028d004600981bb002d0006009800900ae00046288079191e1dec00681250026005c3bc8a67005e003405a80db0e6e037c00880ff016224b40fa909a8023036c39b802f001a004c05a877914ce22d443b926d0282030c086400180061de406d877b00021a9c3c78bd90b820aec06f842700220312000c0db001a004c3bd8737010600040a3835901be2b643ab8022802f000c3bc800d0129004e040800d00962abc017877901b6005c03c878f0ea6178c00d80130786223200dc00d002b002402b80d6802700543bc801300960034014801700f21e3c06d8737155e00bc3a988b30bc6006c23a801d01be0004011c77915ee))) (q (ReplayFast.packedGroup 3 0x7ba005c04b005e000400483d30eaa015c3bc877d05e2068407e80f5013207a4055873b02be037444a884509ea219c29c800f174e24644ed4007800a458c003804d00160024000864f02e223bc07a4007809600bc3aa88b50e76002400080a701922802002c005000d002e174800100121f943c682a51c5e016c24a930e800f07bc000800900ae033400387790efa2ed456a80fd00e2130c39d827313f5001e0a69163019a000c00b800b084e36b43f280070239002e00b804d0012015c06b87550226215c261856c800f0ba4000800907a6492c2324005805e15e40008009010202740924001827a036c3bc80130002) (q (ReplayFast.packedGroup 1 0x4c40018001001200140e990610102026c07882c2800b000400480050032015c00381a10135001e0ec8005800a000e001814c800b00148b1800b000e) (ReplayFast.packedGroup 0 0x1014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38883 : (runProg 6 (evenMask 217) (s38883,get4 s38883 0) p38883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h66 h69 h77 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s38883 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5086 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z6057,Z1823,Z1823⟩,⟨Z2581,Z7825,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z315 7),Z3787,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1053,(R (R Z5338 u60 60) u124 124),Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z6884,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2723⟩,⟨⟨(R Z487 u66 66),(R (R Z4306 u60 60) u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R Z1229 u96 96),(R Z5550 u63 63),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2206,Z7124,Z2206,Z2206⟩,(R u128 Z2912 128)⟩,⟨⟨(R u77 Z641 77),Z4884,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u62 Z1510 62),(R (R Z5748 u60 60) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2360 62),Z7470,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 (R Z914 u66 66) 82),(R (R Z5188 u60 60) u124 124),(R u82 (R Z914 u66 66) 82),(R u82 (R Z914 u66 66) 82)⟩,⟨Z1839,Z6515,Z1839,Z1839⟩,Z2633⟩,⟨⟨(R u7 Z336 7),Z3826,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1100,Z5375,Z1100,Z1100⟩,⟨Z2049,Z6909,Z2049,Z2049⟩,(R u62 Z2777 62)⟩,⟨⟨Z525,Z4574,Z525,Z525⟩,⟨(R u121 Z1277 121),(R Z5660 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z7197,Z2228,Z2228⟩,(R u57 Z2945 57)⟩,⟨⟨Z689,Z4929,Z689,Z689⟩,⟨(R Z1600 u96 96),(R (R Z5786 u60 60) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2434,Z7614,Z2434,Z2434⟩,Z3382⟩⟩,⟨⟨⟨Z162,Z3713,Z162,Z162⟩,⟨Z958,(R (R Z5257 u63 63) u100 100),Z958,Z958⟩,⟨(R (R Z1922 u69 69) u97 97),Z6699,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2659⟩,⟨⟨(R u71 Z369 71),Z3874,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5404,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6984,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2852⟩,⟨⟨Z555,(R (R Z4702 u60 60) u124 124),Z555,Z555⟩,⟨Z1378,(R Z5689 u100 100),Z1378,Z1378⟩,⟨Z2247,Z7260,Z2247,Z2247⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z748 71),(R Z4992 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),Z5825,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,Z7701,Z2463,Z2463⟩,Z3456⟩⟩,⟨⟨⟨Z269,Z3756,Z269,Z269⟩,⟨(R u82 Z997 82),Z5300,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1972 u110 110),Z6837,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2682⟩,⟨⟨Z450,Z4058,Z450,Z450⟩,⟨(R u32 Z1193 32),Z5466,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2161,Z7069,Z2161,Z2161⟩,Z2875⟩,⟨⟨Z585,(R Z4783 u63 63),Z585,Z585⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5723 u60 60) u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7437,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,(R u62 Z3193 62)⟩,⟨⟨Z799,Z5033,Z799,Z799⟩,⟨Z1773,Z5857,Z1773,Z1773⟩,⟨(R u57 Z2509 57),Z7777,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z891 82),(R (R Z5113 u60 60) u124 124),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1827,Z6213,Z1827,Z1827⟩,⟨(R Z2586 u18 18),Z7829,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨(R u71 Z320 71),Z3799,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,(R Z5354 u100 100),Z1060,Z1060⟩,⟨(R u71 Z2018 71),Z6890,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2741⟩,⟨⟨(R Z492 u66 66),(R Z4474 u100 100),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R Z1233 u96 96),(R (R Z5564 u60 60) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2212,Z7151,Z2212,Z2212⟩,(R u128 Z2922 128)⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z4891,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u62 Z1518 62),(R (R Z5759 u60 60) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2367 62),Z7480,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3672,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z5197,Z921,Z921⟩,⟨Z1873,Z6525,Z1873,Z1873⟩,Z2640⟩,⟨⟨(R u7 Z341 7),Z3830,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u82 Z1108 82),(R Z5381 u63 63),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2058,Z6916,Z2058,Z2058⟩,(R u62 Z2786 62)⟩,⟨⟨Z540,(R (R Z4614 u60 60) u124 124),Z540,Z540⟩,⟨(R u28 Z1291 28),(R Z5665 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2234,Z7225,Z2234,Z2234⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z713 7),Z4942,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1604 u96 96),(R (R Z5805 u60 60) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2443,Z7639,Z2443,Z2443⟩,Z3388⟩⟩,⟨⟨⟨Z166,Z3719,Z166,Z166⟩,⟨Z969,Z5264,Z969,Z969⟩,⟨Z1928,Z6744,Z1928,Z1928⟩,Z2663⟩,⟨⟨(R u1 Z389 1),Z3878,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R (R Z5410 u60 60) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6991,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2857⟩,⟨⟨(R u28 Z562 28),(R (R Z4721 u60 60) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1385,(R (R Z5697 u63 63) u100 100),Z1385,Z1385⟩,⟨Z2255,Z7267,Z2255,Z2255⟩,(R u121 Z3057 121)⟩,⟨⟨Z762,(R (R (R Z5000 u60 60) u100 100) u124 124),Z762,Z762⟩,⟨Z1724,(R (R Z5833 u60 60) u124 124),Z1724,Z1724⟩,⟨(R Z2478 u64 64),Z7707,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3472⟩⟩,⟨⟨⟨Z289,Z3760,Z289,Z289⟩,⟨Z1003,(R (R Z5308 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1977,Z6861,Z1977,Z1977⟩,(R Z2690 u60 60)⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,⟨(R u32 Z1197 32),(R (R Z5486 u60 60) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2171,Z7077,Z2171,Z2171⟩,Z2881⟩,⟨⟨Z594,(R (R Z4824 u60 60) u124 124),Z594,Z594⟩,⟨Z1447,(R (R Z5730 u60 60) u124 124),Z1447,Z1447⟩,⟨(R Z2318 u13 13),Z7453,(R Z2318 u13 13),(R Z2318 u13 13)⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z808 u96 96),Z5038,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1789,(R (R Z5864 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u57 Z2522 57),Z7799,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z897 82),Z5150,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1831,Z6333,Z1831,Z1831⟩,⟨Z2613,Z7844,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z3805,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1072 u69 69),Z5363,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2023 71),Z6895,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2758⟩,⟨⟨Z503,(R Z4501 u100 100),Z503,Z503⟩,⟨(R u57 Z1242 57),(R (R Z5575 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z7163,Z2219,Z2219⟩,(R u57 Z2933 57)⟩,⟨⟨Z663,(R (R Z4899 u60 60) u124 124),Z663,Z663⟩,⟨(R u32 Z1554 32),(R Z5767 u63 63),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2406,Z7485,Z2406,Z2406⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,Z5205,Z941,Z941⟩,⟨Z1895,Z6615,Z1895,Z1895⟩,Z2645⟩,⟨⟨(R u71 Z361 71),Z3839,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5393,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2077 u100 100),Z6939,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u62 Z2792 62)⟩,⟨⟨Z546,Z4658,Z546,Z546⟩,⟨Z1341,(R (R (R Z5670 u60 60) u100 100) u124 124),Z1341,Z1341⟩,⟨Z2238,Z7239,Z2238,Z2238⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z725 7),(R Z4951 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 Z1614 32),(R Z5813 u63 63),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2449,Z7673,Z2449,Z2449⟩,Z3425⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3735,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z977,Z5273,Z977,Z977⟩,⟨Z1948,Z6762,Z1948,Z1948⟩,Z2667⟩,⟨⟨(R u65 Z422 65),Z3974,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R Z5415 u60 60) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u97 97),Z7017,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z2864⟩,⟨⟨(R u28 Z566 28),Z4737,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1390 u92 92),(R (R Z5704 u63 63) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2267 u60 60),Z7278,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3069 u124 124)⟩,⟨⟨(R u32 Z774 32),(R (R Z5010 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1735,(R (R Z5841 u60 60) u124 124),Z1735,Z1735⟩,⟨Z2487,Z7717,Z2487,Z2487⟩,Z3503⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3775,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u82 Z1012 82),(R (R (R Z5312 u60 60) u63 63) u124 124),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u7 Z1987 7),Z6867,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2699⟩,⟨⟨Z470,Z4218,Z470,Z470⟩,⟨Z1205,(R (R Z5501 u60 60) u124 124),Z1205,Z1205⟩,⟨(R Z2186 u122 122),Z7081,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z2897⟩,⟨⟨(R Z598 u92 92),(R (R Z4848 u63 63) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1471 u13 13),Z5734,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u77 Z2334 77),Z7458,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3255⟩,⟨⟨(R u1 Z823 1),(R (R Z5045 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z5870 u63 63),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u121 Z2544 121),Z7809,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z905 82),(R (R Z5176 u60 60) u124 124),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1835,Z6465,Z1835,Z1835⟩,⟨Z2623,Z7848,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z3822,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z5370,Z1076,Z1076⟩,⟨Z2041,Z6899,Z2041,Z2041⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z518,(R (R Z4510 u63 63) u100 100),Z518,Z518⟩,⟨(R u121 Z1270 121),(R (R (R Z5586 u60 60) u63 63) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z7171,Z2223,Z2223⟩,(R u57 Z2939 57)⟩,⟨⟨Z678,(R (R Z4919 u60 60) u124 124),Z678,Z678⟩,⟨Z1592,(R Z5778 u63 63),Z1592,Z1592⟩,⟨Z2428,Z7597,Z2428,Z2428⟩,Z3359⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨Z948,(R (R Z5233 u60 60) u124 124),Z948,Z948⟩,⟨Z1905,Z6673,Z1905,Z1905⟩,Z2652⟩,⟨⟨(R u71 Z365 71),Z3861,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),Z5400,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u100 100),Z6945,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2848⟩,⟨⟨Z551,Z4682,Z551,Z551⟩,⟨(R u28 Z1349 28),(R (R Z5679 u63 63) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2242,Z7244,Z2242,Z2242⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z740 71),Z4971,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5819,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2453,Z7681,Z2453,Z2453⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3741,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z987 28),(R (R Z5290 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,Z6809,Z1954,Z1954⟩,Z2673⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4010,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1177,(R (R Z5429 u60 60) u124 124),Z1177,Z1177⟩,⟨Z2154,Z7028,Z2154,Z2154⟩,Z2869⟩,⟨⟨Z577,(R (R Z4749 u60 60) u124 124),Z577,Z577⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5710,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2281,Z7429,Z2281,Z2281⟩,(R u62 Z3181 62)⟩,⟨⟨Z785,Z5022,Z785,Z785⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R Z5850 u60 60) u124 124),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R u128 Z2499 128),Z7728,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3782,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,Z5333,Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6879,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨Z478,Z4282,Z478,Z478⟩,⟨Z1220,(R (R (R Z5508 u60 60) u63 63) u124 124),Z1220,Z1220⟩,⟨Z2194,Z7119,Z2194,Z2194⟩,(R Z2904 u64 64)⟩,⟨⟨(R u77 Z632 77),(R (R Z4874 u60 60) u124 124),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5740,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z7464,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5054 u60 60) u124 124),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1819,Z6029,Z1819,Z1819⟩,⟨Z2560,Z7813,Z2560,Z2560⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5100 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z6059,Z1824,Z1824⟩,⟨(R Z2582 u18 18),Z7826,(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨(R u7 Z316 7),Z3789,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,(R Z5339 u63 63),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z6886,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2731⟩,⟨⟨(R Z488 u66 66),(R Z4322 u100 100),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1230 u96 96),(R (R Z5557 u60 60) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2207,Z7127,Z2207,Z2207⟩,(R u128 Z2913 128)⟩,⟨⟨(R u77 Z644 77),(R (R Z4887 u60 60) u124 124),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5749 u63 63),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u62 Z2362 62),Z7471,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 (R Z915 u66 66) 82),(R (R Z5190 u60 60) u124 124),(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨Z1843,Z6517,Z1843,Z1843⟩,Z2634⟩,⟨⟨(R u7 Z338 7),Z3827,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1101 u18 18),Z5376,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2052,Z6910,Z2052,Z2052⟩,(R u62 Z2780 62)⟩,⟨⟨Z529,(R (R Z4582 u60 60) u124 124),Z529,Z529⟩,⟨(R u121 Z1279 121),(R (R (R Z5661 u60 60) u100 100) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z7198,Z2230,Z2230⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4934,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1601 u96 96),(R (R (R Z5788 u60 60) u63 63) u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2438,Z7628,Z2438,Z2438⟩,Z3384⟩⟩,⟨⟨⟨Z163,Z3715,Z163,Z163⟩,⟨Z961,Z5260,Z961,Z961⟩,⟨(R (R Z1923 u69 69) u97 97),Z6713,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2660⟩,⟨⟨(R u71 Z370 71),Z3875,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z5405,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6985,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2853⟩,⟨⟨(R u28 Z556 28),(R (R Z4703 u60 60) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1379,(R (R (R Z5691 u60 60) u100 100) u124 124),Z1379,Z1379⟩,⟨Z2249,Z7263,Z2249,Z2249⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z749 71),(R Z4994 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R (R Z5826 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2472,Z7702,Z2472,Z2472⟩,Z3458⟩⟩,⟨⟨⟨Z270,Z3757,Z270,Z270⟩,⟨(R u82 Z999 82),(R (R Z5301 u60 60) u124 124),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6856,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2685⟩,⟨⟨Z452,(R Z4074 u100 100),Z452,Z452⟩,⟨Z1194,(R (R Z5471 u60 60) u124 124),Z1194,Z1194⟩,⟨Z2162,Z7070,Z2162,Z2162⟩,Z2876⟩,⟨⟨Z587,(R Z4787 u100 100),Z587,Z587⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5725,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7440,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z802,(R (R Z5034 u60 60) u124 124),Z802,Z802⟩,⟨Z1779,(R (R Z5858 u60 60) u124 124),Z1779,Z1779⟩,⟨(R u57 Z2512 57),Z7778,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z892 82),(R Z5129 u100 100),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1828,Z6217,Z1828,Z1828⟩,⟨(R u82 Z2596 82),Z7830,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u71 Z321 71),Z3800,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,(R Z5356 u100 100),Z1064,Z1064⟩,⟨(R u71 Z2019 71),Z6892,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2743⟩,⟨⟨Z493,(R Z4478 u100 100),Z493,Z493⟩,⟨(R Z1234 u96 96),(R Z5565 u63 63),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2213,Z7153,Z2213,Z2213⟩,Z2923⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z4892 u60 60) u124 124),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u62 Z1519 62),Z5761,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2368 62),Z7482,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3675,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z5200,Z926,Z926⟩,⟨Z1874,Z6527,Z1874,Z1874⟩,Z2642⟩,⟨⟨(R u7 Z342 7),Z3831,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u82 Z1114 82),(R (R Z5388 u60 60) u124 124),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2059,Z6934,Z2059,Z2059⟩,(R u62 Z2787 62)⟩,⟨⟨Z541,(R Z4619 u63 63),Z541,Z541⟩,⟨(R Z1313 u18 18),(R Z5666 u100 100),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2235,Z7227,Z2235,Z2235⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z714 7),Z4945,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1605,(R Z5806 u63 63),Z1605,Z1605⟩,⟨Z2444,Z7662,Z2444,Z2444⟩,Z3390⟩⟩,⟨⟨⟨Z184,Z3722,Z184,Z184⟩,⟨Z970,Z5265,Z970,Z970⟩,⟨Z1931,Z6749,Z1931,Z1931⟩,Z2664⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5412,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z7009,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2858⟩,⟨⟨(R u28 Z563 28),(R (R Z4722 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1386,(R Z5699 u100 100),Z1386,Z1386⟩,⟨Z2257,Z7270,Z2257,Z2257⟩,(R u121 Z3058 121)⟩,⟨⟨(R u32 Z770 32),Z5002,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1726,(R Z5834 u63 63),Z1726,Z1726⟩,⟨(R Z2480 u64 64),Z7708,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3498⟩⟩,⟨⟨⟨Z293,Z3761,Z293,Z293⟩,⟨Z1006,(R Z5309 u63 63),Z1006,Z1006⟩,⟨(R u7 Z1981 7),Z6864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2691 u60 60)⟩,⟨⟨Z460,Z4106,Z460,Z460⟩,⟨Z1198,Z5490,Z1198,Z1198⟩,⟨Z2177,Z7078,Z2177,Z2177⟩,Z2884⟩,⟨⟨(R Z595 u92 92),(R Z4842 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1458,(R Z5731 u63 63),Z1458,Z1458⟩,⟨(R Z2319 u13 13),Z7454,(R Z2319 u13 13),(R Z2319 u13 13)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z809 u96 96),(R (R Z5040 u60 60) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1790,(R (R Z5866 u60 60) u124 124),Z1790,Z1790⟩,⟨(R u121 Z2535 121),Z7801,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z899 82),(R (R Z5155 u60 60) u124 124),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1832,Z6335,Z1832,Z1832⟩,⟨Z2614,Z7845,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z329 71),Z3806,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1073 u69 69),Z5365,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2024,Z6896,Z2024,Z2024⟩,Z2761⟩,⟨⟨Z514,(R (R (R Z4505 u60 60) u100 100) u124 124),Z514,Z514⟩,⟨(R u57 Z1248 57),(R (R Z5579 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z7164,Z2220,Z2220⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z675 u13 13),(R Z4900 u63 63),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨(R Z1579 u63 63),(R (R Z5772 u60 60) u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2408,Z7488,Z2408,Z2408⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,(R (R Z5206 u60 60) u124 124),Z942,Z942⟩,⟨Z1897,Z6623,Z1897,Z1897⟩,Z2646⟩,⟨⟨(R u71 Z362 71),Z3840,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5395 u60 60) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u100 100),Z6941,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2825⟩,⟨⟨Z547,(R (R Z4666 u60 60) u124 124),Z547,Z547⟩,⟨(R u28 Z1343 28),(R (R Z5671 u63 63) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2239,Z7240,Z2239,Z2239⟩,(R u121 Z2963 121)⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R (R Z4964 u60 60) u124 124),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5814 u60 60) u124 124),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2450,Z7678,Z2450,Z2450⟩,Z3427⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3737,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u28 Z978 28),(R (R Z5275 u60 60) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1949,Z6789,Z1949,Z1949⟩,Z2669⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3978,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u71 Z1172 71),(R Z5416 u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z7018,Z2136,Z2136⟩,Z2865⟩,⟨⟨Z573,(R Z4739 u100 100),Z573,Z573⟩,⟨(R Z1391 u92 92),(R (R (R Z5705 u60 60) u100 100) u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2269,Z7284,Z2269,Z2269⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u32 Z777 32),Z5013,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1755,(R Z5842 u63 63),Z1755,Z1755⟩,⟨Z2489,Z7723,Z2489,Z2489⟩,Z3505⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3776,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1015,(R (R Z5325 u60 60) u124 124),Z1015,Z1015⟩,⟨(R u7 Z1990 7),Z6874,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2705⟩,⟨⟨Z472,(R (R Z4246 u60 60) u124 124),Z472,Z472⟩,⟨Z1209,(R (R Z5504 u60 60) u124 124),Z1209,Z1209⟩,⟨(R (R Z2187 u110 110) u122 122),Z7107,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u77 Z626 77),(R (R Z4857 u60 60) u124 124),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R Z1472 u13 13),(R (R Z5736 u60 60) u124 124),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u77 Z2336 77),Z7460,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3256⟩,⟨⟨(R u1 Z825 1),(R Z5046 u63 63),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R (R Z5871 u60 60) u63 63) u124 124),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u121 Z2548 121),Z7810,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z908 82),Z5178,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1836,Z6489,Z1836,Z1836⟩,⟨Z2626,Z7851,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3823,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1078,(R (R Z5371 u60 60) u124 124),Z1078,Z1078⟩,⟨Z2042,Z6900,Z2042,Z2042⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z519,(R (R Z4546 u60 60) u124 124),Z519,Z519⟩,⟨(R u121 Z1271 121),(R Z5653 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z7191,Z2224,Z2224⟩,(R u57 Z2942 57)⟩,⟨⟨(R u77 Z679 77),Z4921,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1594,(R (R Z5781 u60 60) u124 124),Z1594,Z1594⟩,⟨Z2429,Z7598,Z2429,Z2429⟩,Z3372⟩⟩,⟨⟨⟨Z155,Z3708,Z155,Z155⟩,⟨Z950,(R Z5252 u100 100),Z950,Z950⟩,⟨Z1911,Z6675,Z1911,Z1911⟩,Z2655⟩,⟨⟨(R u71 Z366 71),Z3866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R Z5401 u60 60) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u100 100),Z6971,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z2849 u63 63)⟩,⟨⟨(R u28 Z552 28),(R (R Z4685 u60 60) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1353,(R Z5680 u100 100),Z1353,Z1353⟩,⟨Z2243,Z7247,Z2243,Z2243⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z4972,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5821 u60 60) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2454,Z7684,Z2454,Z2454⟩,Z3452⟩⟩,⟨⟨⟨Z247,Z3750,Z247,Z247⟩,⟨(R u28 Z988 28),Z5294,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1957,Z6816,Z1957,Z1957⟩,Z2676⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4014,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1182,(R Z5445 u100 100),Z1182,Z1182⟩,⟨Z2157,Z7030,Z2157,Z2157⟩,Z2872⟩,⟨⟨Z579,(R Z4750 u63 63),Z579,Z579⟩,⟨(R u28 Z1397 28),Z5714,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7433,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R u62 Z3183 62)⟩,⟨⟨Z788,(R (R Z5027 u60 60) u124 124),Z788,Z788⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z5852 u60 60) u63 63) u124 124),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨(R u128 Z2500 128),Z7729,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3783,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,Z5334,Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6880,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨Z479,Z4286,Z479,Z479⟩,⟨Z1221,(R (R (R Z5530 u60 60) u100 100) u124 124),Z1221,Z1221⟩,⟨Z2196,Z7120,Z2196,Z2196⟩,(R u128 Z2909 128)⟩,⟨⟨(R u77 Z635 77),(R Z4875 u63 63),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5741 u60 60) u124 124),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u62 Z2354 62),Z7465,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z5056 u60 60) u63 63) u124 124),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1820,Z6031,Z1820,Z1820⟩,⟨Z2561,Z7814,Z2561,Z2561⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5108,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z6075,Z1825,Z1825⟩,⟨(R Z2584 u18 18),Z7827,(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨(R u7 Z317 7),Z3793,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,(R Z5352 u100 100),Z1056,Z1056⟩,⟨(R u71 Z2013 71),Z6888,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2735⟩,⟨⟨(R Z490 u66 66),(R (R Z4362 u60 60) u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1231,Z5559,Z1231,Z1231⟩,⟨Z2210,Z7140,Z2210,Z2210⟩,Z2914⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z4888 u63 63),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5750 u60 60) u124 124),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u62 Z2364 62),Z7473,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z5192 u60 60) u63 63) u124 124),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1844,Z6519,Z1844,Z1844⟩,Z2635⟩,⟨⟨(R u7 Z339 7),Z3828,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1102 u18 18),Z5378,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2053,Z6911,Z2053,Z2053⟩,(R u62 Z2781 62)⟩,⟨⟨Z535,Z4595,Z535,Z535⟩,⟨(R u121 Z1280 121),(R (R Z5662 u63 63) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z7200,Z2232,Z2232⟩,(R u57 Z2947 57)⟩,⟨⟨Z705,(R (R Z4935 u60 60) u124 124),Z705,Z705⟩,⟨(R Z1602 u96 96),(R (R Z5794 u60 60) u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2439,Z7634,Z2439,Z2439⟩,Z3385⟩⟩,⟨⟨⟨Z164,Z3716,Z164,Z164⟩,⟨Z964,Z5261,Z964,Z964⟩,⟨Z1924,Z6731,Z1924,Z1924⟩,Z2661⟩,⟨⟨Z386,Z3876,Z386,Z386⟩,⟨(R u71 Z1158 71),(R (R Z5406 u60 60) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),Z6987,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2854⟩,⟨⟨(R u28 Z558 28),Z4710,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1381,(R Z5695 u100 100),Z1381,Z1381⟩,⟨Z2251,Z7265,Z2251,Z2251⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z751 71),(R Z4995 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,(R Z5827 u63 63),Z1717,Z1717⟩,⟨(R Z2475 u64 64),Z7704,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3469⟩⟩,⟨⟨⟨Z287,Z3758,Z287,Z287⟩,⟨(R u82 Z1000 82),(R (R Z5305 u60 60) u124 124),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6858,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z2687 u60 60)⟩,⟨⟨Z453,Z4082,Z453,Z453⟩,⟨Z1195,Z5474,Z1195,Z1195⟩,⟨Z2164,Z7074,Z2164,Z2164⟩,Z2877⟩,⟨⟨Z590,(R (R Z4797 u60 60) u124 124),Z590,Z590⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5727,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2295,Z7441,Z2295,Z2295⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z805 u96 96),Z5036,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1787,(R (R Z5860 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u57 Z2518 57),Z7780,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z894 82),(R (R (R Z5136 u60 60) u100 100) u124 124),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1829,Z6305,Z1829,Z1829⟩,⟨(R u82 Z2602 82),Z7832,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u71 Z322 71),Z3801,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,(R Z5359 u100 100),Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z6893,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2744⟩,⟨⟨Z499,(R Z4485 u100 100),Z499,Z499⟩,⟨Z1235,(R (R Z5570 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2216,Z7154,Z2216,Z2216⟩,(R u128 Z2924 128)⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R Z4896 u60 60) u124 124),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u62 Z1520 62),Z5764,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2401,Z7483,Z2401,Z2401⟩,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3677,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z5201,Z938,Z938⟩,⟨Z1879,Z6587,Z1879,Z1879⟩,Z2643⟩,⟨⟨(R u7 Z343 7),Z3833,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5390,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2071,Z6935,Z2071,Z2071⟩,(R u62 Z2789 62)⟩,⟨⟨Z543,(R (R Z4642 u60 60) u124 124),Z543,Z543⟩,⟨(R u82 Z1322 82),(R Z5667 u100 100),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2236,Z7233,Z2236,Z2236⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z722 7),Z4948,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5809 u60 60) u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2446,Z7668,Z2446,Z2446⟩,Z3422⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3729,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u28 Z975 28),(R (R Z5266 u60 60) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,Z6755,Z1937,Z1937⟩,Z2665⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3881,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u71 Z1167 71),(R (R Z5413 u60 60) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z7012,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2862⟩,⟨⟨Z564,(R (R Z4723 u60 60) u124 124),Z564,Z564⟩,⟨(R Z1388 u92 92),(R (R (R Z5700 u60 60) u100 100) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2260,Z7271,Z2260,Z2260⟩,(R u121 Z3059 121)⟩,⟨⟨Z771,Z5005,Z771,Z771⟩,⟨Z1729,(R (R Z5835 u60 60) u124 124),Z1729,Z1729⟩,⟨Z2485,Z7713,Z2485,Z2485⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3762,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u82 Z1008 82),(R (R Z5310 u60 60) u124 124),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u7 Z1984 7),Z6865,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2693⟩,⟨⟨Z467,(R (R Z4114 u60 60) u124 124),Z467,Z467⟩,⟨(R u32 Z1200 32),(R (R Z5492 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7079,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z2885⟩,⟨⟨(R Z596 u92 92),(R Z4846 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1469,Z5732,Z1469,Z1469⟩,⟨(R Z2320 u13 13),Z7456,(R Z2320 u13 13),(R Z2320 u13 13)⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z810 u96 96),(R Z5041 u63 63),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1791,(R (R (R Z5868 u60 60) u63 63) u124 124),Z1791,Z1791⟩,⟨(R u121 Z2538 121),Z7802,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z901 82),(R (R Z5163 u60 60) u124 124),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1833,Z6341,Z1833,Z1833⟩,⟨Z2619,Z7846,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z330 71),Z3818,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1074 u69 69),Z5366,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2030,Z6897,Z2030,Z2030⟩,Z2764⟩,⟨⟨Z515,(R (R (R Z4506 u60 60) u100 100) u124 124),Z515,Z515⟩,⟨(R u121 Z1265 121),(R (R Z5582 u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,Z7166,Z2221,Z2221⟩,(R u57 Z2936 57)⟩,⟨⟨(R Z676 u13 13),(R (R Z4901 u60 60) u124 124),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨Z1590,Z5774,Z1590,Z1590⟩,⟨(R Z2426 u63 63),Z7573,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3694,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5207 u63 63),Z943,Z943⟩,⟨Z1899,Z6633,Z1899,Z1899⟩,Z2647⟩,⟨⟨(R u71 Z363 71),Z3841,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z5397,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2079 u100 100),Z6942,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2826⟩,⟨⟨(R u28 Z549 28),Z4674,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1346 28),(R Z5673 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2240,Z7241,Z2240,Z2240⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z736 71),(R Z4967 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R (R Z5816 u60 60) u63 63) u124 124),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2451,Z7679,Z2451,Z2451⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3738,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z979 28),(R (R Z5283 u60 60) u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1950,Z6791,Z1950,Z1950⟩,Z2670⟩,⟨⟨(R u65 Z427 65),Z3986,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5417 u60 60) u63 63) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z7020,Z2145,Z2145⟩,Z2866⟩,⟨⟨Z574,Z4745,Z574,Z574⟩,⟨(R Z1392 u92 92),(R (R (R (R Z5707 u60 60) u63 63) u100 100) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2272,Z7286,Z2272,Z2272⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u32 Z778 32),Z5014,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z5845 u60 60) u124 124),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u128 Z2497 128),Z7725,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3778,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1021 u92 92),(R Z5328 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1992 7),Z6875,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨Z473,(R Z4266 u100 100),Z473,Z473⟩,⟨Z1212,(R Z5505 u63 63),Z1212,Z1212⟩,⟨(R (R Z2188 u110 110) u122 122),Z7113,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u77 Z628 77),(R Z4858 u63 63),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u77 Z1485 77),(R Z5737 u63 63),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u77 Z2339 77),Z7461,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3257⟩,⟨⟨(R u1 Z827 1),(R (R Z5049 u60 60) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R (R Z5872 u60 60) u63 63) u124 124),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u121 Z2551 121),Z7811,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3651,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u82 (R Z911 u66 66) 82),(R (R Z5181 u60 60) u124 124),(R u82 (R Z911 u66 66) 82),(R u82 (R Z911 u66 66) 82)⟩,⟨Z1837,Z6497,Z1837,Z1837⟩,Z2629⟩,⟨⟨Z334,Z3824,Z334,Z334⟩,⟨Z1080,(R Z5372 u63 63),Z1080,Z1080⟩,⟨Z2044,Z6902,Z2044,Z2044⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z522,Z4562,Z522,Z522⟩,⟨(R u121 Z1274 121),(R Z5655 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,Z7194,Z2225,Z2225⟩,(R u57 Z2943 57)⟩,⟨⟨(R u77 Z680 77),Z4923,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1597,(R (R Z5784 u60 60) u124 124),Z1597,Z1597⟩,⟨Z2432,Z7600,Z2432,Z2432⟩,Z3373⟩⟩,⟨⟨⟨Z156,Z3710,Z156,Z156⟩,⟨Z952,(R Z5255 u100 100),Z952,Z952⟩,⟨(R (R Z1919 u69 69) u97 97),Z6683,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2657⟩,⟨⟨(R u71 Z367 71),Z3868,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R Z5402 u63 63),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6981,Z2083,Z2083⟩,(R Z2850 u63 63)⟩,⟨⟨Z553,(R (R Z4686 u60 60) u124 124),Z553,Z553⟩,⟨Z1358,(R Z5684 u100 100),Z1358,Z1358⟩,⟨Z2244,Z7257,Z2244,Z2244⟩,Z3018⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z4977 u60 60) u124 124),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u1 Z1663 1),(R Z5822 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z7698,Z2459,Z2459⟩,Z3454⟩⟩,⟨⟨⟨Z267,Z3752,Z267,Z267⟩,⟨Z989,(R (R Z5296 u60 60) u124 124),Z989,Z989⟩,⟨Z1963,Z6824,Z1963,Z1963⟩,Z2678⟩,⟨⟨Z440,(R (R Z4042 u60 60) u124 124),Z440,Z440⟩,⟨(R u32 Z1184 32),(R (R (R Z5452 u60 60) u100 100) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2159,Z7038,Z2159,Z2159⟩,Z2873⟩,⟨⟨Z581,(R (R Z4766 u60 60) u124 124),Z581,Z581⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5715 u60 60) u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2291 u124 124),Z7435,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u62 Z3191 62)⟩,⟨⟨Z795,Z5029,Z795,Z795⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z5855 u60 60) u124 124),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2502 u110 110),Z7732,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3525⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3784,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1049,Z5336,Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z6881,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨Z482,Z4290,Z482,Z482⟩,⟨Z1224,(R (R Z5540 u60 60) u124 124),Z1224,Z1224⟩,⟨Z2198,Z7121,Z2198,Z2198⟩,Z2910⟩,⟨⟨(R u77 Z637 77),(R (R Z4881 u60 60) u124 124),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u62 Z1507 62),(R (R Z5745 u60 60) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2356 62),Z7467,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5057,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1821,Z6041,Z1821,Z1821⟩,⟨Z2563,Z7823,Z2563,Z2563⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5111,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,Z6083,Z1826,Z1826⟩,⟨(R Z2585 u18 18),Z7828,(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨(R u71 Z319 71),Z3795,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,(R Z5353 u100 100),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z6889,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2740⟩,⟨⟨(R Z491 u66 66),(R (R Z4414 u60 60) u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R Z1232 u96 96),Z5562,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2211,Z7145,Z2211,Z2211⟩,(R u128 Z2921 128)⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z4890,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R (R Z5752 u60 60) u63 63) u124 124),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u62 Z2365 62),Z7479,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z5194,Z917,Z917⟩,⟨Z1871,Z6521,Z1871,Z1871⟩,Z2637⟩,⟨⟨(R u7 Z340 7),Z3829,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u82 Z1103 82),(R (R Z5380 u60 60) u124 124),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2055,Z6912,Z2055,Z2055⟩,(R u62 Z2783 62)⟩,⟨⟨Z538,Z4610,Z538,Z538⟩,⟨Z1288,(R Z5664 u100 100),Z1288,Z1288⟩,⟨Z2233,Z7201,Z2233,Z2233⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z710 7),(R Z4940 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1603 u96 96),(R (R Z5800 u60 60) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2441,Z7638,Z2441,Z2441⟩,Z3386⟩⟩,⟨⟨⟨Z165,Z3718,Z165,Z165⟩,⟨Z966,Z5262,Z966,Z966⟩,⟨Z1925,Z6733,Z1925,Z1925⟩,Z2662⟩,⟨⟨Z387,Z3877,Z387,Z387⟩,⟨(R u71 Z1161 71),(R Z5407 u63 63),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6988,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2855⟩,⟨⟨(R u28 Z560 28),(R (R Z4714 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1384,(R (R (R Z5696 u60 60) u100 100) u124 124),Z1384,Z1384⟩,⟨Z2253,Z7266,Z2253,Z2253⟩,(R u121 Z3056 121)⟩,⟨⟨Z758,(R Z4996 u100 100),Z758,Z758⟩,⟨Z1723,(R (R Z5830 u60 60) u124 124),Z1723,Z1723⟩,⟨(R Z2477 u64 64),Z7705,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3470⟩⟩,⟨⟨⟨Z288,Z3759,Z288,Z288⟩,⟨Z1002,Z5307,Z1002,Z1002⟩,⟨(R (R Z1976 u110 110) u118 118),Z6859,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2689⟩,⟨⟨Z456,Z4094,Z456,Z456⟩,⟨(R u32 Z1196 32),(R (R Z5479 u60 60) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2166,Z7075,Z2166,Z2166⟩,Z2878⟩,⟨⟨(R Z593 u92 92),(R (R Z4811 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R u28 Z1418 28) u60 60),Z5729,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2316,Z7443,Z2316,Z2316⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z807 u96 96),Z5037,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1788,(R (R (R Z5862 u60 60) u63 63) u124 124),Z1788,Z1788⟩,⟨(R u57 Z2521 57),Z7798,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z895 82),(R (R Z5146 u60 60) u124 124),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1830,Z6331,Z1830,Z1830⟩,⟨(R (R Z2607 u118 118) u122 122),Z7836,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z3803,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1070 u69 69),(R (R (R Z5361 u60 60) u100 100) u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2022 71),Z6894,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2757⟩,⟨⟨Z500,(R Z4494 u100 100),Z500,Z500⟩,⟨(R u57 Z1239 57),Z5573,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z7157,Z2217,Z2217⟩,(R Z2927 u118 118)⟩,⟨⟨Z652,Z4898,Z652,Z652⟩,⟨Z1553,(R (R Z5766 u60 60) u124 124),Z1553,Z1553⟩,⟨Z2402,Z7484,Z2402,Z2402⟩,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z5204,Z940,Z940⟩,⟨Z1893,Z6611,Z1893,Z1893⟩,Z2644⟩,⟨⟨(R u7 Z344 7),Z3837,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z5391,Z1129,Z1129⟩,⟨Z2072,Z6938,Z2072,Z2072⟩,(R u62 Z2790 62)⟩,⟨⟨Z545,Z4650,Z545,Z545⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5669 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2237,Z7237,Z2237,Z2237⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z4950 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5812 u60 60) u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2448,Z7669,Z2448,Z2448⟩,Z3424⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3733,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z976,(R Z5267 u63 63),Z976,Z976⟩,⟨Z1945,Z6760,Z1945,Z1945⟩,Z2666⟩,⟨⟨(R u65 Z421 65),(R Z3927 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z5414 u63 63),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z7015,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2863⟩,⟨⟨(R u28 Z565 28),(R (R (R Z4730 u60 60) u63 63) u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1389 u92 92),(R (R (R Z5703 u60 60) u100 100) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2264,Z7277,Z2264,Z2264⟩,(R u121 Z3060 121)⟩,⟨⟨Z773,Z5009,Z773,Z773⟩,⟨Z1730,(R (R (R Z5837 u60 60) u63 63) u124 124),Z1730,Z1730⟩,⟨(R u128 Z2486 128),Z7714,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3763,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u82 Z1009 82),(R Z5311 u63 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u7 Z1986 7),Z6866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2696⟩,⟨⟨Z469,(R (R Z4182 u60 60) u124 124),Z469,Z469⟩,⟨Z1201,(R (R Z5497 u60 60) u124 124),Z1201,Z1201⟩,⟨(R (R Z2185 u110 110) u122 122),Z7080,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z2888⟩,⟨⟨(R Z597 u92 92),(R (R (R Z4847 u60 60) u100 100) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1470 u13 13),Z5733,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2332,Z7457,Z2332,Z2332⟩,Z3254⟩,⟨⟨Z811,Z5042,Z811,Z811⟩,⟨Z1808,(R (R Z5869 u60 60) u124 124),Z1808,Z1808⟩,⟨(R u121 Z2542 121),Z7808,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z903 82),(R (R Z5170 u60 60) u124 124),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1834,Z6443,Z1834,Z1834⟩,⟨Z2620,Z7847,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z3821,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1075 u69 69),Z5369,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2036,Z6898,Z2036,Z2036⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z517,(R (R (R Z4507 u60 60) u100 100) u124 124),Z517,Z517⟩,⟨(R u121 Z1268 121),(R (R Z5584 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z7167,Z2222,Z2222⟩,(R u57 Z2938 57)⟩,⟨⟨(R Z677 u13 13),(R (R (R Z4903 u60 60) u63 63) u124 124),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨Z1591,(R (R Z5777 u60 60) u124 124),Z1591,Z1591⟩,⟨(R Z2427 u63 63),Z7586,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,(R (R Z5220 u60 60) u124 124),Z945,Z945⟩,⟨Z1900,Z6639,Z1900,Z1900⟩,Z2649⟩,⟨⟨(R u71 Z364 71),Z3854,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),Z5399,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2080,Z6943,Z2080,Z2080⟩,(R Z2847 u63 63)⟩,⟨⟨Z550,Z4678,Z550,Z550⟩,⟨(R u28 Z1347 28),(R (R (R Z5678 u60 60) u100 100) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2241,Z7243,Z2241,Z2241⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z739 71),Z4969,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 Z1620 32),Z5818,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2452,Z7680,Z2452,Z2452⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3739,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z980,(R Z5284 u63 63),Z980,Z980⟩,⟨Z1951,Z6807,Z1951,Z1951⟩,Z2672⟩,⟨⟨(R u65 Z428 65),(R Z4002 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z5424,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,Z7021,Z2151,Z2151⟩,Z2868⟩,⟨⟨Z576,Z4746,Z576,Z576⟩,⟨Z1393,Z5709,Z1393,Z1393⟩,⟨Z2275,Z7423,Z2275,Z2275⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z780,(R (R Z5019 u60 60) u124 124),Z780,Z780⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R Z5848 u60 60) u124 124),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2498,Z7726,Z2498,Z2498⟩,Z3517⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3780,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z5330,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6876,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2714 u124 124)⟩,⟨⟨Z476,Z4274,Z476,Z476⟩,⟨Z1215,(R (R Z5506 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2189,Z7117,Z2189,Z2189⟩,(R Z2902 u64 64)⟩,⟨⟨(R u77 Z631 77),(R (R Z4866 u60 60) u124 124),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u77 Z1487 77),Z5739,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7463,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5052 u60 60) u124 124),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1817 u97 97),Z6009,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2556 u97 97),Z7812,(R Z2556 u97 97),(R Z2556 u97 97)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3653,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 (R Z913 u66 66) 82),(R (R Z5185 u60 60) u124 124),(R u82 (R Z913 u66 66) 82),(R u82 (R Z913 u66 66) 82)⟩,⟨Z1838,Z6513,Z1838,Z1838⟩,Z2632⟩,⟨⟨(R u7 Z335 7),Z3825,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1098 u18 18),Z5374,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2047,Z6906,Z2047,Z2047⟩,(R u62 Z2774 62)⟩,⟨⟨Z523,Z4566,Z523,Z523⟩,⟨(R u121 Z1276 121),(R Z5656 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z7195,Z2226,Z2226⟩,(R u57 Z2944 57)⟩,⟨⟨(R u77 Z683 77),Z4926,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1598,(R Z5785 u63 63),Z1598,Z1598⟩,⟨Z2433,Z7603,Z2433,Z2433⟩,Z3375⟩⟩,⟨⟨⟨Z161,Z3712,Z161,Z161⟩,⟨Z954,(R (R (R Z5256 u60 60) u100 100) u124 124),Z954,Z954⟩,⟨(R (R Z1920 u69 69) u97 97),Z6695,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2658⟩,⟨⟨(R u71 Z368 71),Z3873,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z5403,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6983,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u28 Z554 28),(R (R Z4687 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1360,(R (R (R Z5685 u60 60) u100 100) u124 124),Z1360,Z1360⟩,⟨Z2246,Z7258,Z2246,Z2246⟩,(R u57 Z3032 57)⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z4991 u100 100),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u1 Z1672 1),Z5823,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z7700,Z2461,Z2461⟩,Z3455⟩⟩,⟨⟨⟨Z268,Z3754,Z268,Z268⟩,⟨(R u28 Z990 28),Z5299,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6835,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2679⟩,⟨⟨Z447,(R Z4046 u63 63),Z447,Z447⟩,⟨Z1189,(R (R Z5462 u60 60) u124 124),Z1189,Z1189⟩,⟨Z2160,Z7042,Z2160,Z2160⟩,Z2874⟩,⟨⟨Z583,(R (R Z4782 u60 60) u124 124),Z583,Z583⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5716 u63 63),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7436,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,(R u62 Z3192 62)⟩,⟨⟨Z797,Z5032,Z797,Z797⟩,⟨Z1765,(R Z5856 u63 63),Z1765,Z1765⟩,⟨Z2507,Z7769,Z2507,Z2507⟩,Z3527⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3786,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1051,Z5337,Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z6883,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2719⟩,⟨⟨Z485,Z4298,Z485,Z485⟩,⟨Z1227,(R (R Z5549 u60 60) u124 124),Z1227,Z1227⟩,⟨Z2200,Z7123,Z2200,Z2200⟩,Z2911⟩,⟨⟨(R u77 Z638 77),Z4883,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u62 Z1509 62),Z5747,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2358 62),Z7469,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩,⟨⟨(R u65 Z849 65),(R (R Z5071 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6043,Z1822,Z1822⟩,⟨Z2572,Z7824,Z2572,Z2572⟩,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38883 ok38883)
