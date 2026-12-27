import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s18978 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 117659287601196) (lf 548869) (lf 548869)) (node (lf 12819243183) (lf 1130496975293464602) (lf 12819243183) (lf 12819243183)) (lf 14832803997) (lf 3482023)) (node (node (lf 1695879) (lf 136351656640566) (lf 1695879) (lf 1695879)) (node (lf 4094009373) (lf 882782497342144524) (lf 4094009373) (lf 4094009373)) (lf 16175128805) (lf 1008906381418037302)) (node (node (lf 972865490711117960) (lf 15301640282) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 113813212455107) (lf 936857579513495574) (lf 113813212455107) (lf 113813212455107)) (lf 991349) (lf 9150539907251877609496)) (node (node (lf 55528894308389) (lf 9150666041026793046100) (lf 55528894308389) (lf 55528894308389)) (lf 48934106587207) (lf 3195157) (lf 9150611967044938924060))) (node (node (node (lf 7158066364012550996100) (lf 8855464070661142249516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 1130517866820010022) (lf 12148170899) (lf 12148170899)) (lf 1843297) (lf 3416479)) (node (node (lf 14161191059) (lf 1026920777712959542) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 792714901499068436) (lf 13624729795) (lf 13624729795)) (lf 1941613) (lf 16644104312)) (node (node (lf 85837127663780156267462668) (lf 15301853284) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8707854109071898083468) (lf 7969759139746015428640) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986798679) (lf 954848888546983964)) (node (node (lf 56628540153895) (lf 8456585306) (lf 56628540153895) (lf 56628540153895)) (lf 48934106603545) (lf 3391797) (lf 475176))) (node (node (node (lf 13221666949) (lf 12080463924) (lf 13221666949) (lf 13221666949)) (node (lf 4228309031) (lf 7969624018563054534664) (lf 4228309031) (lf 4228309031)) (lf 141302345441441) (lf 1026904287253135384)) (node (node (lf 117108525703317) (lf 1117018059967332410) (lf 117108525703317) (lf 117108525703317)) (node (lf 14295801989) (lf 972862187813158934) (lf 14295801989) (lf 14295801989)) (lf 7584178279) (lf 83569997578264)) (node (node (lf 221207) (lf 954875279644983372) (lf 221207) (lf 221207)) (node (lf 132506252353741) (lf 7969786164642314584102) (lf 132506252353741) (lf 132506252353741)) (lf 1007677) (lf 116558702215196)) (node (node (lf 3288670217) (lf 1130494775062216712) (lf 3288670217) (lf 3288670217)) (lf 14564384921) (lf 3244369) (lf 112158642372648))) (node (node (node (lf 42334217805837) (lf 1008905279691817012) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120623145) (lf 7010510420318724866056) (lf 8120623145) (lf 8120623145)) (lf 1876069) (lf 126452897726504)) (node (node (lf 1677910037) (lf 123159530176596) (lf 1677910037) (lf 1677910037)) (node (lf 14027382981) (lf 999890383049900054) (lf 14027382981) (lf 14027382981)) (lf 111830139851395718072385586) (lf 117657945423896)) (node (node (lf 123156108083344) (lf 8265105231896812109908) (lf 123156108083344) (lf 123156108083344)) (node (lf 48933972369429) (lf 7969903271426765963326) (lf 48933972369429) (lf 48933972369429)) (lf 1810621) (lf 918820094346887196)) (node (node (lf 97318390292645) (lf 137999044263958) (lf 97318390292645) (lf 97318390292645)) (lf 104576584816600607743361050) (lf 3539291) (lf 1117019159478976552)))) (node (node (node (node (lf 1204357) (lf 126455380754476) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 1130514567479771162) (lf 1450033) (lf 1450033)) (lf 53332690034775) (lf 3473779)) (node (node (lf 10805715085) (lf 8412634131997808754742) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 6272586616372495335436) (lf 1564735) (lf 1564735)) (lf 2040039) (lf 9329000506)) (node (node (lf 972865490711117960) (lf 16643981402) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1679437) (lf 999917870841004054) (lf 1679437) (lf 1679437)) (lf 2040053) (lf 8486466127796380549144)) (node (node (lf 99517413499043) (lf 9150593984532266614870) (lf 99517413499043) (lf 99517413499043)) (lf 103367511432038939215151126) (lf 3440925) (lf 1008900880973791272))) (node (node (node (lf 4630585349) (lf 1080958477025542188) (lf 4630585349) (lf 4630585349)) (node (lf 4094074931) (lf 1130514568553513002) (lf 4094074931) (lf 4094074931)) (lf 53332689952801) (lf 3539325)) (node (node (lf 29139004497941) (lf 13690830906) (lf 29139004497941) (lf 29139004497941)) (node (lf 55531042086981) (lf 7969687075554907602964) (lf 55531042086981) (lf 55531042086981)) (lf 7315742765) (lf 1035945571099918422)) (node (node (lf 86322065875085) (lf 15436071014) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893198023) (lf 7969903254934091546656) (lf 13893198023) (lf 13893198023)) (lf 16577781975) (lf 98966515908636)) (node (node (lf 127005875364007) (lf 1080989262411546724) (lf 127005875364007) (lf 127005875364007)) (lf 66526963769429) (lf 3359035) (lf 737320))) (node (node (node (lf 1630343) (lf 8412634130898297126964) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 7969660047360073564168) (lf 34638307581975) (lf 34638307581975)) (lf 9445746397716005191840) (lf 94567328481320)) (node (node (lf 99516339626117) (lf 116561923440716) (lf 99516339626117) (lf 99516339626117)) (node (lf 125907840311429) (lf 855771894291628054) (lf 125907840311429) (lf 125907840311429)) (lf 7584194641) (lf 774702705905336344)) (node (node (lf 778263) (lf 1035940071327088716) (lf 778263) (lf 778263)) (node (lf 1728595) (lf 7453340380972290916390) (lf 1728595) (lf 1728595)) (lf 761917) (lf 125354795368476)) (node (node (lf 1342130966025822242) (lf 1130522262853320712) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 16711885013) (lf 3391829) (lf 1080980466318344232))) (node (node (node (lf 112711552966797) (lf 1116991671688314932) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120606745) (lf 7010555456314998652936) (lf 8120606745) (lf 8120606745)) (lf 13134604253569890156580) (lf 810742500255236140)) (node (node (lf 5972893719) (lf 131955623329876) (lf 5972893719) (lf 5972893719)) (node (lf 1630345) (lf 882802288551657494) (lf 1630345) (lf 1630345)) (lf 2007219) (lf 126454038577176)) (node (node (lf 11476967587) (lf 9150548947436481200212) (lf 11476967587) (lf 11476967587)) (node (lf 102762974726248130400632852) (lf 8191327255104513048646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249018097) (lf 8486457122796149047324)) (node (node (lf 130304007577765) (lf 138000118136854) (lf 130304007577765) (lf 130304007577765)) (lf 6241869901) (lf 3490145) (lf 131949851967528)))) (node (node (node (node (lf 1335431) (lf 11543756844) (lf 1335431) (lf 1335431)) (node (lf 131953275027628) (lf 1130507970812559392) (lf 131953275027628) (lf 131953275027628)) (lf 69825364451415) (lf 3408249)) (node (node (lf 11879456905) (lf 8412670160794827784246) (lf 11879456905) (lf 11879456905)) (node (lf 1564846) (lf 7010501415318493364236) (lf 1564846) (lf 1564846)) (lf 136355549855972) (lf 14362402902)) (node (node (lf 85772310036618) (lf 15033253984) (lf 85772310036618) (lf 85772310036618)) (node (lf 44535388872717) (lf 8191075029336124031002) (lf 44535388872717) (lf 44535388872717)) (lf 2023543) (lf 9150593950447406153752)) (node (node (lf 125905692565637) (lf 1035945570495938646) (lf 125905692565637) (lf 125905692565637)) (lf 999917878962176198) (lf 3195173) (lf 94566456066088))) (node (node (node (lf 9463472261) (lf 98962086772788) (lf 9463472261) (lf 9463472261)) (node (lf 3557072917) (lf 1130517868430622782) (lf 3557072917) (lf 3557072917)) (lf 12986944728738600517664) (lf 3441023)) (node (node (lf 83417800140907063963435012) (lf 15033172026) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15369543875) (lf 7969759133148945661972) (lf 15369543875) (lf 15369543875)) (lf 7315693645) (lf 702645108646051864)) (node (node (lf 8117288054694580748428) (lf 136355548954736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 62128917192781) (lf 7010555471708161441828) (lf 62128917192781) (lf 62128917192781)) (lf 8121147481) (lf 9150395794262824747036)) (node (node (lf 1035927981531652230) (lf 1080990362862747750) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 123709622509781) (lf 3522875) (lf 868392))) (node (node (node (lf 10268778629) (lf 8265096207105371308084) (lf 10268778629) (lf 10268778629)) (node (lf 135252682399922) (lf 936823494652641288) (lf 135252682399922) (lf 135252682399922)) (lf 6913040483) (lf 112159246352424)) (node (node (lf 7822122132367603810436) (lf 125358016593996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 179227241013314) (lf 765702099425329174) (lf 179227241013314) (lf 179227241013314)) (lf 1007735) (lf 810731502924365848)) (node (node (lf 53328528777241) (lf 8486511192379956658252) (lf 53328528777241) (lf 53328528777241)) (node (lf 14430150867) (lf 8191327237512327004198) (lf 14430150867) (lf 14430150867)) (lf 2056413) (lf 136349911810076)) (node (node (lf 95668988559498) (lf 1130493675819008012) (lf 95668988559498) (lf 95668988559498)) (lf 15101272217) (lf 3539285) (lf 117656200593448))) (node (node (node (lf 7527046286980775231620) (lf 116560447045686) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 94905178124558541550665754) (lf 7969849198544423469064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1892455) (lf 12080701492)) (node (node (lf 5972893717) (lf 123159664394326) (lf 5972893717) (lf 5972893717)) (node (lf 1613961) (lf 999895880608120854) (lf 1613961) (lf 1613961)) (lf 2023603) (lf 10201579544)) (node (node (lf 12013854883) (lf 116556688998484) (lf 12013854883) (lf 12013854883)) (lf 121510599237781) (lf 3187075) (lf 954848891365916700)) (node (node (lf 6936768500368374268044) (lf 138001997414422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6510321693) (lf 3391845) (lf 100067101294636)))) (node (node (node (node (lf 1597579) (lf 954857687458938924) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 1130496976098770982) (lf 3959857203) (lf 3959857203)) (lf 15034212566) (lf 3187075)) (node (node (lf 14027202705) (lf 1026920777310224438) (lf 14027202705) (lf 14027202705)) (node (lf 13356277955) (lf 7969849200743446724620) (lf 13356277955) (lf 13356277955)) (lf 59930565173291) (lf 15436144742)) (node (node (lf 18143888236557) (lf 126459138850916) (lf 18143888236557) (lf 18143888236557)) (node (lf 8707854109071898132676) (lf 7453250302382673575962) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121147447) (lf 1080947480969691160)) (node (node (lf 1026915284114751620) (lf 123152416637018) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1108007568553951430) (lf 3244331) (lf 100059450884136))) (node (node (node (lf 10000375941) (lf 12080332852) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675319574676) (lf 1130522267282505802) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 123710025113761) (lf 10201686040)) (node (node (lf 99516339626131) (lf 16107044922) (lf 99516339626131) (lf 99516339626131)) (node (lf 14295867589) (lf 720660604922314774) (lf 14295867589) (lf 14295867589)) (lf 16175177901) (lf 954846689523728408)) (node (node (lf 8117414157133615890572) (lf 8265096220299510841420) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15101206735) (lf 8191147092427720228900) (lf 15101206735) (lf 15101206735)) (lf 1040507) (lf 8412535038512355262492)) (node (node (lf 2751782921) (lf 1117024657439916144) (lf 2751782921) (lf 2751782921)) (lf 15101272279) (lf 3162439) (lf 954875276826345512))) (node (node (node (lf 1269899) (lf 963869283418030132) (lf 1269899) (lf 1269899)) (node (lf 3691421737) (lf 7969687068957837836296) (lf 3691421737) (lf 3691421737)) (lf 15369789603) (lf 117656804573224)) (node (node (lf 7822230220957885309060) (lf 136353133035596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15503843527) (lf 882796790993436694) (lf 15503843527) (lf 15503843527)) (lf 1007699) (lf 954846689523875864)) (node (node (lf 123705863905425) (lf 9150611993433217990732) (lf 123705863905425) (lf 123705863905425)) (node (lf 14430134419) (lf 7305766433879904206896) (lf 14430134419) (lf 14430134419)) (lf 2105533) (lf 8265060165114212745244)) (node (node (lf 24741897609229) (lf 137998641578004) (lf 24741897609229) (lf 24741897609229)) (lf 52232909840411) (lf 3359067) (lf 123153758814248))) (node (node (node (lf 1695889) (lf 125356540198966) (lf 1695889) (lf 1695889)) (node (lf 4094124077) (lf 7969660049559096819724) (lf 4094124077) (lf 4094124077)) (lf 15504007335) (lf 1008905281906409524)) (node (node (lf 88520954912905) (lf 131955757547606) (lf 88520954912905) (lf 88520954912905)) (node (lf 972891882010476680) (lf 972881979022753814) (lf 972891882010476680) (lf 972891882010476680)) (lf 1859795) (lf 7896161310237346398232)) (node (node (lf 8338730055520019054755) (lf 9150593983432754987092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9002984002601856041108) (lf 3211529) (lf 8486511165991677591580)) (node (node (lf 8707709974640019669132) (lf 138003608223766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101305045) (lf 3408231) (lf 11543199788))))) (node (node (node (node (node (lf 548899) (lf 11543461932) (lf 548899) (lf 548899)) (node (lf 11745452199) (lf 1130500273828397082) (lf 11745452199) (lf 11745452199)) (lf 14832738461) (lf 3359091)) (node (node (lf 1695919) (lf 12214845494) (lf 1695919) (lf 1695919)) (node (lf 12685058221) (lf 909804095509020684) (lf 12685058221) (lf 12685058221)) (lf 1892581) (lf 1105978)) (node (node (lf 118757994471572) (lf 15435874394) (lf 118757994471572) (lf 118757994471572)) (node (lf 927853687049044106) (lf 936859778536783894) (lf 927853687049044106) (lf 927853687049044106)) (lf 958565) (lf 954846692342661144)) (node (node (lf 55528894341157) (lf 117656200626262) (lf 55528894341157) (lf 55528894341157)) (lf 52232775721031) (lf 3162391) (lf 11543085096))) (node (node (node (lf 872488965) (lf 9150611975841031946284) (lf 872488965) (lf 872488965)) (node (lf 12282388643) (lf 1130500274902138922) (lf 12282388643) (lf 12282388643)) (lf 53332690051161) (lf 3441021)) (node (node (lf 12013756563) (lf 9150611981338590085174) (lf 12013756563) (lf 12013756563)) (node (lf 14161633475) (lf 936830091722407956) (lf 14161633475) (lf 14161633475)) (lf 7584194667) (lf 16644137080)) (node (node (lf 85837127663781805736230924) (lf 15435907174) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027448523) (lf 7674701306558673305632) (lf 14027448523) (lf 14027448523)) (lf 16712130791) (lf 85767947091996)) (node (node (lf 1324114368224616482) (lf 1080987063388291168) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 66526963769431) (lf 3424565) (lf 13690830888))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (node (lf 4228309015) (lf 666607513118081032) (lf 4228309015) (lf 4228309015)) (lf 141302345375905) (lf 810733704162213916)) (node (node (lf 99516071190661) (lf 126450951569466) (lf 99516071190661) (lf 99516071190661)) (node (lf 15369543813) (lf 999883785980035094) (lf 15369543813) (lf 15369543813)) (lf 8523751531) (lf 1080947480969150488)) (node (node (lf 516123) (lf 963882477557563468) (lf 516123) (lf 516123)) (node (lf 16175079633) (lf 8191147093527231856678) (lf 16175079633) (lf 16175079633)) (lf 958525) (lf 117658213859356)) (node (node (lf 1400875) (lf 1130496974085505032) (lf 1400875) (lf 1400875)) (lf 136903762043033) (lf 3260753) (lf 963886874261880872))) (node (node (node (lf 1206988891270258692) (lf 1026919678201331764) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8120623129) (lf 7969741112153366380552) (lf 8120623129) (lf 8120623129)) (lf 59930162520101) (lf 9329000488)) (node (node (lf 2214797335) (lf 125358553464916) (lf 2214797335) (lf 2214797335)) (node (lf 1630405) (lf 792726996127137814) (lf 1630405) (lf 1630405)) (lf 2023669) (lf 10201284632)) (node (node (lf 2885984291) (lf 8412679184486756958292) (lf 2885984291) (lf 2885984291)) (node (lf 46734814781461) (lf 7969930293024530235454) (lf 46734814781461) (lf 46734814781461)) (lf 9445858999802391134396) (lf 954848888949997596)) (node (node (lf 97318390292621) (lf 137999446966294) (lf 97318390292621) (lf 97318390292621)) (lf 1810525) (lf 3318163) (lf 131948912394280)))) (node (node (node (node (lf 1335429) (lf 11543593004) (lf 1335429) (lf 1335429)) (node (lf 62125695672361) (lf 1130517866014703642) (lf 62125695672361) (lf 62125695672361)) (lf 69825498701915) (lf 3539315)) (node (node (lf 11879456909) (lf 8486421108292781178934) (lf 11879456909) (lf 11879456909)) (node (lf 69823216705591) (lf 7969687071156861091852) (lf 69823216705591) (lf 69823216705591)) (lf 1974501) (lf 13691347020)) (node (node (lf 1269787) (lf 1032282) (lf 1269787) (lf 1269787)) (node (lf 44535388921925) (lf 6051252716781923729434) (lf 44535388921925) (lf 44535388921925)) (lf 2007269) (lf 9150548914451132366872)) (node (node (lf 125906229436579) (lf 1035945569153761366) (lf 125906229436579) (lf 125906229436579)) (lf 122610110881991) (lf 3490077) (lf 1035922479140667432))) (node (node (node (lf 2483134469) (lf 100067638165556) (lf 2483134469) (lf 2483134469)) (node (lf 3557187621) (lf 1130507971886301232) (lf 3557187621) (lf 3557187621)) (lf 53332555800657) (lf 3359103)) (node (node (lf 46731190542357) (lf 14227767354) (lf 46731190542357) (lf 46731190542357)) (node (lf 11953940565910645915652) (lf 6051252713483388846100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7584194661) (lf 1080981567373705302)) (node (node (lf 88521223348365) (lf 16107044970) (lf 88521223348365) (lf 88521223348365)) (node (lf 14966972619) (lf 8191327234213792120864) (lf 14966972619) (lf 14966972619)) (lf 16577781943) (lf 810733700873879580)) (node (node (lf 819750800901554310) (lf 1117018059967381604) (lf 819750800901554310) (lf 819750800901554310)) (lf 53332287332377) (lf 3391803) (lf 15033172008))) (node (node (node (lf 1188972293469052932) (lf 8855355988668131672116) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 105015642841255) (lf 720650709317632008) (lf 105015642841255) (lf 105015642841255)) (lf 9445746397715736690848) (lf 98965375057960)) (node (node (lf 117110136348821) (lf 117661435084876) (lf 117110136348821) (lf 117110136348821)) (node (lf 125908377182341) (lf 936836688792256534) (lf 125908377182341) (lf 125908377182341)) (lf 7583965233) (lf 8855211858086892765208)) (node (node (lf 778303) (lf 1080976068271882316) (lf 778303) (lf 778303)) (node (lf 5839167571) (lf 7969849215037097885734) (lf 5839167571) (lf 5839167571)) (lf 14020074998952721350716) (lf 126454307012636)) (node (node (lf 783720904639398026) (lf 1130525561388253192) (lf 783720904639398026) (lf 783720904639398026)) (lf 14564368537) (lf 3424597) (lf 116556688949288))) (node (node (node (lf 6346382602072256233604) (lf 98964503085108) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8120508441) (lf 7305703361494888349704) (lf 8120508441) (lf 8120508441)) (lf 107598678076771388835266596) (lf 94567328596012)) (node (node (lf 2214797333) (lf 136353669906516) (lf 2214797333) (lf 2214797333)) (node (lf 1712325) (lf 891809487940616214) (lf 1712325) (lf 1712325)) (lf 2056439) (lf 10201415704)) (node (node (lf 12013838499) (lf 1008922871206723668) (lf 12013838499) (lf 12013838499)) (lf 102762974726246480931749908) (lf 17249018081) (lf 954848890023739420)) (node (node (lf 103915728511117) (lf 138000520839190) (lf 103915728511117) (lf 103915728511117)) (lf 6241869853) (lf 3514795) (lf 98967589650476)))) (node (node (node (node (lf 1597575) (lf 8412634126500250615852) (lf 1597575) (lf 1597575)) (node (lf 131953275027600) (lf 1130514567882424352) (lf 131953275027600) (lf 131953275027600)) (lf 8523604059) (lf 3424633)) (node (node (lf 14026940553) (lf 8855392018564662329398) (lf 14026940553) (lf 14026940553)) (node (lf 12819284142) (lf 7453223273088327909388) (lf 12819284142) (lf 12819284142)) (lf 7315742795) (lf 1138778)) (node (node (lf 10403070090) (lf 131956428636256) (lf 10403070090) (lf 10403070090)) (node (lf 100344827939109294114947084) (lf 6272631660065350516762) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523817079) (lf 1008889887871205400)) (node (node (lf 125906229436549) (lf 117656200757334) (lf 125906229436549) (lf 125906229436549)) (lf 1108007568621101266) (lf 3227941) (lf 12080021544))) (node (node (node (lf 10000343173) (lf 112162266251316) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025196665124454420) (lf 1130525565012131902) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 12986944727638820388896) (lf 3506559)) (node (node (lf 83418980732527781374738436) (lf 15301640250) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 117111747289283) (lf 7010555462912068419604) (lf 117111747289283) (lf 117111747289283)) (lf 7315693613) (lf 85772107743256)) (node (node (lf 8117414157133615939732) (lf 16107159664) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 184724396580940) (lf 7453277329477995986980) (lf 184724396580940) (lf 184724396580940)) (lf 1693419988264583256) (lf 100066027552796)) (node (node (lf 22542605918217) (lf 1117019159881777254) (lf 22542605918217) (lf 22542605918217)) (lf 14564384981) (lf 3547567) (lf 16107044904))) (node (node (node (lf 10268844169) (lf 8855392017465150701620) (lf 10268844169) (lf 10268844169)) (node (lf 135252212596902) (lf 972852292208476168) (lf 135252212596902) (lf 135252212596902)) (lf 7181475939) (lf 112159514787880)) (node (node (lf 7822230220957885309074) (lf 126457528238156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 14430036163) (lf 792723697592205334) (lf 14430036163) (lf 14430036163)) (lf 974947) (lf 9150395792063801491480)) (node (node (lf 1297089471455658008) (lf 1008918475173527628) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 14295916739) (lf 7010555475006696325162) (lf 14295916739) (lf 14295916739)) (lf 2056381) (lf 10470015004)) (node (node (lf 1417261) (lf 1130496974353940492) (lf 1417261) (lf 1417261)) (lf 136904298930329) (lf 3359063) (lf 123151745499176))) (node (node (node (lf 1187979) (lf 117659958689846) (lf 1187979) (lf 1187979)) (node (lf 94905178115550791936065562) (lf 8191246156226359771144) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6912794663) (lf 12080734260)) (node (node (lf 2214797321) (lf 125358687682646) (lf 2214797321) (lf 2214797321)) (node (lf 1777873) (lf 891817184522125334) (lf 1777873) (lf 1777873)) (lf 2056419) (lf 918817893981454360)) (node (node (lf 15235080355) (lf 8412724220483030745172) (lf 15235080355) (lf 15235080355)) (lf 121510330671253) (lf 3318163) (lf 85769021243420)) (node (node (lf 8707709976289488486564) (lf 138002265882646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241820749) (lf 3424613) (lf 7527091331768779194412)))) (node (node (node (node (lf 1335443) (lf 963864884297777196) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 1103486373450989606) (lf 3959873587) (lf 3959873587)) (lf 15034212558) (lf 3219847)) (node (node (lf 1204243) (lf 1035927976699183158) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 8191327223218675843084) (lf 13624713411) (lf 13624713411)) (lf 59930564976683) (lf 1138794)) (node (node (lf 15944730714125) (lf 15301689444) (lf 15944730714125) (lf 15944730714125)) (node (lf 8117504253868195217548) (lf 7969849208440028119066) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523800679) (lf 83571340296216)) (node (node (lf 1026919682161262724) (lf 123153758814298) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1777753) (lf 3309867) (lf 12214255656))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (node (lf 1098977826827436180) (lf 5460866824533992112136) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 141302345490593) (lf 918817896196046872)) (node (node (lf 117108525670547) (lf 16643981370) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369609413) (lf 792718200033984534) (lf 15369609413) (lf 15369609413)) (lf 15906676941) (lf 963853888912687128)) (node (node (lf 270363) (lf 954875278302806092) (lf 270363) (lf 270363)) (node (lf 15101206733) (lf 7969849213937586257956) (lf 15101206733) (lf 15101206733)) (lf 1007723) (lf 10469457948)) (node (node (lf 3288670245) (lf 137997836271624) (lf 3288670245) (lf 3288670245)) (lf 136904298930391) (lf 3293511) (lf 1026932871938015272))) (node (node (node (lf 1400971) (lf 1008905279020679220) (lf 1400971) (lf 1400971)) (node (lf 3691421721) (lf 7674566185375712411656) (lf 3691421721) (lf 3691421721)) (lf 15504007363) (lf 123154362794024)) (node (node (lf 10256777044238889312274) (lf 13691240524) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 15503909063) (lf 891803990382395414) (lf 15503909063) (lf 15503909063)) (lf 811091) (lf 83569997725720)) (node (node (lf 88521156264080) (lf 1035940071595622476) (lf 88521156264080) (lf 88521156264080)) (node (lf 963886882651390098) (lf 7969849220534656024624) (lf 963886882651390098) (lf 963886882651390098)) (lf 2007229) (lf 8412634117704157593628)) (node (node (lf 26941055082509) (lf 1130496974890811412) (lf 26941055082509) (lf 26941055082509)) (lf 104576584825608357357961290) (lf 3391835) (lf 125351439925288))) (node (node (node (lf 1433739) (lf 126456051843126) (lf 1433739) (lf 1433739)) (node (lf 4094124061) (lf 738667307118805004) (lf 4094124061) (lf 4094124061)) (lf 16577781927) (lf 1026919680415924276)) (node (node (lf 119307817394325) (lf 136353804124246) (lf 119307817394325) (lf 119307817394325)) (node (lf 1663051) (lf 999903577189629974) (lf 1663051) (lf 1663051)) (lf 1859763) (lf 8265096191712208519192)) (node (node (lf 1351717) (lf 1008922873220038740) (lf 1351717) (lf 1351717)) (lf 9003002017000365523092) (lf 3195149) (lf 1008892085552283676)) (node (node (lf 8707709976289488437388) (lf 1130491477735243802) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15101305037) (lf 3391851) (lf 94564040261676))))) (node (node (node (node (node (lf 1106053) (lf 123156845821996) (lf 1106053) (lf 1106053)) (node (lf 12819226795) (lf 1130507970409906202) (lf 12819226795) (lf 12819226795)) (lf 1008927826794610844) (lf 3391859)) (node (node (lf 927837190414745734) (lf 918834385582129206) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12685058205) (lf 936825693675896844) (lf 12685058205) (lf 12685058205)) (lf 16712081639) (lf 1138746)) (node (node (lf 118757524668552) (lf 868442) (lf 118757524668552) (lf 118757524668552)) (node (lf 113263389532298) (lf 972891874627551254) (lf 113263389532298) (lf 113263389532298)) (lf 958549) (lf 963853889181499416)) (node (node (lf 88253503491431971867082756) (lf 8412724221582542372950) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 48934106488855) (lf 3375389) (lf 918828887084204072))) (node (node (node (lf 1409359877) (lf 8855473077860397006892) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 1130507971483648042) (lf 12282388627) (lf 12282388627)) (lf 53332690018385) (lf 3473789)) (node (node (lf 14161240211) (lf 1035927976967716918) (lf 14161240211) (lf 14161240211)) (node (lf 8338874188302428700867) (lf 972858889278242836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315742821) (lf 1106046)) (node (node (lf 88521223397525) (lf 131956831289446) (lf 88521223397525) (lf 88521223397525)) (node (lf 14027448519) (lf 7969849211738563002400) (lf 14027448519) (lf 14027448519)) (lf 16712130775) (lf 1008892084880736284)) (node (node (lf 100617059360931) (lf 123153758896224) (lf 100617059360931) (lf 100617059360931)) (lf 53332287348761) (lf 3473717) (lf 14227767336))) (node (node (node (lf 1122439) (lf 136351522422836) (lf 1122439) (lf 1122439)) (node (lf 3691307031) (lf 5682263782215928414216) (lf 3691307031) (lf 3691307031)) (lf 9445746397716005191888) (lf 819740903416971292)) (node (node (lf 117108257235077) (lf 1080990361923141690) (lf 117108257235077) (lf 117108257235077)) (node (lf 125908377247941) (lf 747685501624123414) (lf 125908377247941) (lf 125908377247941)) (lf 8523751527) (lf 83571339755544)) (node (node (lf 778267) (lf 8855401037858544992332) (lf 778267) (lf 778267)) (node (lf 15101206673) (lf 7231979452087373643814) (lf 15101206673) (lf 15101206673)) (lf 893021) (lf 10469720092)) (node (node (lf 58827831877675) (lf 1130507969201946632) (lf 58827831877675) (lf 58827831877675)) (lf 15101272277) (lf 3293521) (lf 1008922871206674472))) (node (node (node (lf 1207006483456303108) (lf 8855464075059188760628) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 3557105689) (lf 8191102041038283653128) (lf 3557105689) (lf 3557105689)) (lf 13134604257418382426180) (lf 131950455947304)) (node (node (lf 1677910025) (lf 126458065109076) (lf 1677910025) (lf 1677910025)) (node (lf 13356277897) (lf 936842186350477334) (lf 13356277897) (lf 13356277897)) (lf 2056437) (lf 123155503644696)) (node (node (lf 2886000675) (lf 8486466160781729382484) (lf 2886000675) (lf 2886000675)) (node (lf 48933972254741) (lf 8191291221909447508030) (lf 48933972254741) (lf 48933972254741)) (lf 8523604031) (lf 8265096193911231774748)) (node (node (lf 103915460059277) (lf 134701314785302) (lf 103915460059277) (lf 103915460059277)) (lf 6510321755) (lf 3408225) (lf 136347495776296)))) (node (node (node (node (lf 1597573) (lf 131952938975276) (lf 1597573) (lf 1597573)) (node (lf 167133284016172) (lf 1130525562596212762) (lf 167133284016172) (lf 167133284016172)) (lf 6510338139) (lf 3252619)) (node (node (lf 14026940557) (lf 954863182601158710) (lf 14026940557) (lf 14026940557)) (node (lf 8523341883) (lf 6051252709085342334988) (lf 8523341883) (lf 8523341883)) (lf 2040037) (lf 14228185172)) (node (node (lf 50031738724379) (lf 125359358771296) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535388921869) (lf 7010483408616565243930) (lf 44535388921869) (lf 44535388921869)) (lf 2007253) (lf 1008889885857890328)) (node (node (lf 99517413499013) (lf 8855473100950141190230) (lf 99517413499013) (lf 99517413499013)) (lf 122609976631495) (lf 3522845) (lf 94565113888808))) (node (node (node (lf 4630618117) (lf 12080070708) (lf 4630618117) (lf 4630618117)) (node (lf 3557187605) (lf 1130514568956166192) (lf 3557187605) (lf 3557187605)) (lf 53332287299617) (lf 3383707)) (node (node (lf 46732801155093) (lf 14362001466) (lf 46732801155093) (lf 46732801155093)) (node (lf 13758931139) (lf 7969714097152671875092) (lf 13758931139) (lf 13758931139)) (lf 7584194637) (lf 117656804900950)) (node (node (lf 103914654638221) (lf 16643981418) (lf 103914654638221) (lf 103914654638221)) (node (lf 14966972615) (lf 7010528450110397169700) (lf 14966972615) (lf 14966972615)) (lf 16577650871) (lf 8264952078723155656732)) (node (node (lf 1035923583015338118) (lf 1117019159479009382) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 66526426865689) (lf 3440955) (lf 15301640232))) (node (node (node (lf 145137145552900) (lf 7896161325630509187124) (lf 145137145552900) (lf 145137145552900)) (node (lf 104465887019174) (lf 747672307484508168) (lf 104465887019174) (lf 104465887019174)) (lf 9445746396616225063072) (lf 1105960)) (node (node (lf 117110136283269) (lf 13690945612) (lf 117110136283269) (lf 117110136283269)) (node (lf 8412670172895966150788) (lf 972865486348091414) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16174948529) (lf 810731499703140376)) (node (node (lf 1318945) (lf 1117004865827717196) (lf 1318945) (lf 1318945)) (node (lf 6107603027) (lf 8191210143922015158310) (lf 6107603027) (lf 6107603027)) (lf 2105595) (lf 10469851164)) (node (node (lf 95669055742090) (lf 137998104707084) (lf 95669055742090) (lf 95669055742090)) (lf 136903762026649) (lf 3473749) (lf 1008923970718318632))) (node (node (node (lf 7526974222789667537028) (lf 12214288438) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638576050203) (lf 7969786148149640167432) (lf 34638576050203) (lf 34638576050203)) (lf 13134604257418382180388) (lf 11543863340)) (node (node (lf 1677893641) (lf 14228111444) (lf 1677893641) (lf 1677893641)) (node (lf 14027366537) (lf 936845484885409814) (lf 14027366537) (lf 14027366537)) (lf 2023651) (lf 131951596797976)) (node (node (lf 15235063971) (lf 1080980466318393428) (lf 15235063971) (lf 15235063971)) (lf 102762974726248130400518164) (lf 17248952545) (lf 8855392004271011168284)) (node (node (lf 103915460010125) (lf 134702925594646) (lf 103915460010125) (lf 103915460010125)) (lf 6510321749) (lf 3539297) (lf 810742496966901804)))) (node (node (node (node (lf 1204363) (lf 918828889097732140) (lf 1204363) (lf 1204363)) (node (lf 131953275011216) (lf 1130496975964553252) (lf 131953275011216) (lf 131953275011216)) (lf 123710025162959) (lf 3449251)) (node (node (lf 11879587985) (lf 954863185017077814) (lf 11879587985) (lf 11879587985)) (node (lf 4765294659) (lf 7453250294686092181516) (lf 4765294659) (lf 4765294659)) (lf 7315742763) (lf 15033491552)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (node (lf 114912724082829) (lf 6493992588950267789338) (lf 114912724082829) (lf 114912724082829)) (lf 8121147495) (lf 1026904285038542872)) (node (node (lf 810742502000967812) (lf 9150666042126304673878) (lf 810742502000967812) (lf 810742502000967812)) (lf 1108004270019068102) (lf 3162407) (lf 98962086723624))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (node (lf 103915996881045) (lf 1130514570298343492) (lf 103915996881045) (lf 103915996881045)) (lf 123710025212065) (lf 819738704125280280)) (node (node (lf 99516071190675) (lf 15435874362) (lf 99516071190675) (lf 99516071190675)) (node (lf 125907840311491) (lf 7969849205141493235732) (lf 125907840311491) (lf 125907840311491)) (lf 7315497005) (lf 9150287705672744402968)) (node (node (lf 8117414157133615939724) (lf 16644030584) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 184725470445649) (lf 7674638258362913259556) (lf 184725470445649) (lf 184725470445649)) (lf 1153058410315284696) (lf 7527091322972686172188)) (node (node (lf 3288670247) (lf 1117024657037197418) (lf 3288670247) (lf 3288670247)) (lf 136903762043093) (lf 3178821) (lf 16643981352))) (node (node (node (lf 684626317392527492) (lf 9150539922645040398388) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 135252682399910) (lf 999873890375352328) (lf 135252682399910) (lf 135252682399910)) (lf 15504023779) (lf 116557292929064)) (node (node (lf 7822230218758660702340) (lf 13691076684) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15503777987) (lf 792724797103849494) (lf 15503777987) (lf 15503777987)) (lf 974931) (lf 100065759117336)) (node (node (lf 88521223381137) (lf 1026932872340865100) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295916691) (lf 7969849217236121141290) (lf 14295916691) (lf 14295916691)) (lf 2105581) (lf 7822338307344378200092)) (node (node (lf 26941055131685) (lf 1130507969470382092) (lf 26941055131685) (lf 26941055131685)) (lf 16711884953) (lf 3408215) (lf 1026943867054456872))) (node (node (node (lf 1187975) (lf 12214550582) (lf 1187975) (lf 1187975)) (node (lf 1548349) (lf 8191327221019652587528) (lf 1548349) (lf 1548349)) (lf 13208400238163494748198) (lf 963869285632622644)) (node (node (lf 5972959257) (lf 126458199326806) (lf 5972959257) (lf 5972959257)) (node (lf 1712265) (lf 909831583300042774) (lf 1712265) (lf 1712265)) (lf 2056403) (lf 8855355973274968883224)) (node (node (lf 12013887651) (lf 8486511196778003169364) (lf 12013887651) (lf 12013887651)) (lf 9003002018649834406084) (lf 3514795) (lf 1116978477548650524)) (node (node (lf 8707655931444491223180) (lf 138002668584982) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6241820701) (lf 3457381) (lf 8412535047308448284716)))) (node (node (node (node (lf 1597587) (lf 8412724198492798189612) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 1130507971215212582) (lf 12282405043) (lf 12282405043)) (lf 123160269340878) (lf 3375485)) (node (node (lf 10403094675) (lf 1116992771199811638) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 720657306387398676) (lf 14161584323) (lf 14161584323)) (lf 7181262891) (lf 16107233392)) (node (node (lf 18143888187405) (lf 131956697071716) (lf 18143888187405) (lf 18143888187405)) (node (lf 8707854109071898132620) (lf 8191210137324945391642) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523800663) (lf 10469310492)) (node (node (lf 1026919682631049348) (lf 1117018059967332442) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 53332287348821) (lf 3457325) (lf 918834384642424872))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (node (lf 9002857884217955877012) (lf 5682227753418909384712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709890961569) (lf 954846693215076376)) (node (node (lf 117110136283283) (lf 1032250) (lf 117110136283283) (lf 117110136283283)) (node (lf 13758931077) (lf 855768595756695574) (lf 13758931077) (lf 13758931077)) (lf 15906676909) (lf 1008889885857480728)) (node (node (lf 270359) (lf 8855392030659290234956) (lf 270359) (lf 270359)) (node (lf 16174948557) (lf 7969930278730879074340) (lf 16174948557) (lf 16174948557)) (lf 1007707) (lf 954848888547131420)) (node (node (lf 26940786647049) (lf 1130488177992351752) (lf 26940786647049) (lf 26940786647049)) (lf 123709622509721) (lf 3162443) (lf 112157300195368))) (node (node (node (lf 1663115) (lf 98963160776756) (lf 1663115) (lf 1663115)) (node (lf 8120623157) (lf 7969714090555602108424) (lf 8120623157) (lf 8120623157)) (lf 15504007331) (lf 125353386082344)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (node (lf 127008023044291) (lf 909818389160312854) (lf 127008023044291) (lf 127008023044291)) (lf 811059) (lf 112160387203096)) (node (node (lf 123156108116120) (lf 1080976068272013388) (lf 123156108116120) (lf 123156108116120)) (node (lf 1744981) (lf 7969876249829001691198) (lf 1744981) (lf 1744981)) (lf 1941725) (lf 918820093004709916)) (node (node (lf 90673421238059478307651620) (lf 1130507970007253012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 104576584825608357357961242) (lf 3440987) (lf 1080989262411497512))) (node (node (node (lf 1695883) (lf 12214681654) (lf 1695883) (lf 1695883)) (node (lf 4094074925) (lf 765688905285681164) (lf 4094074925) (lf 4094074925)) (lf 15503777959) (lf 12214919222)) (node (node (lf 119307280490633) (lf 14362329174) (lf 119307280490633) (lf 119307280490633)) (node (lf 58829979623499) (lf 909834881834975254) (lf 58829979623499) (lf 58829979623499)) (lf 1728691) (lf 8486457120597125791768)) (node (node (lf 29140078370853) (lf 1035944469642133588) (lf 29140078370853) (lf 29140078370853)) (lf 9003002018649834291348) (lf 3293453) (lf 8855446047466539712540)) (node (node (lf 11879702699) (lf 1130493676758532122) (lf 11879702699) (lf 11879702699)) (lf 15101304989) (lf 3457387) (lf 112161729380396))))) (node (node (node (node (node (lf 1138821) (lf 125355869110316) (lf 1138821) (lf 1138821)) (node (lf 12819226791) (lf 1130512368456482842) (lf 12819226791) (lf 12819226791)) (lf 1826911) (lf 3424627)) (node (node (lf 9731940489) (lf 8265060179407863906358) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 6051225687487578062860) (lf 12684992669) (lf 12684992669)) (lf 1974503) (lf 9328869434)) (node (node (lf 118757994471560) (lf 16107044954) (lf 118757994471560) (lf 118757994471560)) (node (lf 113263322349706) (lf 999913472794427414) (lf 113263322349706) (lf 113263322349706)) (lf 958517) (lf 8265105198911463276568)) (node (node (lf 88255274378863047984037892) (lf 8855446079352376918102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 47834326425623) (lf 3391773) (lf 94564040146984))) (node (node (node (lf 2483101701) (lf 1080958476085968940) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 1130512369530224682) (lf 1482805) (lf 1482805)) (lf 53332690018337) (lf 3506557)) (node (node (lf 1220629) (lf 1035927978309894198) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 6051225691885624573972) (lf 1613893) (lf 1613893)) (lf 7315742797) (lf 1138814)) (node (node (lf 88521223397517) (lf 136354877866086) (lf 88521223397517) (lf 88521223397517)) (node (lf 14966989007) (lf 8191210140623480274976) (lf 14966989007) (lf 14966989007)) (lf 16712130743) (lf 94568469331996)) (node (node (lf 127005875298467) (lf 9150666047623862812768) (lf 127005875298467) (lf 127005875298467)) (lf 66526426882073) (lf 3522869) (lf 14362001448))) (node (node (node (lf 1368199) (lf 12080627764) (lf 1368199) (lf 1368199)) (node (lf 7986405399) (lf 5903624711100845686792) (lf 7986405399) (lf 7986405399)) (lf 8302034753247350751392) (lf 10470121500)) (node (node (lf 117110136316053) (lf 126452293746746) (lf 117110136316053) (lf 117110136316053)) (node (lf 117111747289221) (lf 792721498568917014) (lf 117111747289221) (lf 117111747289221)) (lf 8523702375) (lf 94568200896536)) (node (node (lf 516119) (lf 1008918473160212556) (lf 516119) (lf 516119)) (node (lf 8855446076609906966672) (lf 7305766428382346068006) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 892989) (lf 123155772080156)) (node (node (lf 1342104577746755618) (lf 1130514566271811592) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 123709622493337) (lf 3375445) (lf 116555346772008))) (node (node (node (lf 112711552835717) (lf 1080962874132480052) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120606761) (lf 7969759126551875895304) (lf 8120606761) (lf 8120606761)) (lf 13134604257418382426148) (lf 9060728872)) (node (node (lf 48929945346057) (lf 14227947604) (lf 48929945346057) (lf 48929945346057)) (node (lf 1712327) (lf 855780690384781334) (lf 1712327) (lf 1712327)) (lf 2007251) (lf 125354526933016)) (node (node (lf 11208532131) (lf 8855401042256591503444) (lf 11208532131) (lf 11208532131)) (node (lf 102762974726248130400632900) (lf 8191327250706466537534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884496544902398014) (lf 8412670146501176623132)) (node (node (lf 97318390243469) (lf 137999849668630) (lf 97318390243469) (lf 97318390243469)) (lf 6241869909) (lf 3440993) (lf 8456585256)))) (node (node (node (node (lf 1204359) (lf 136350985551916) (lf 1204359) (lf 1204359)) (node (lf 97318457409680) (lf 1130496975696117792) (lf 97318457409680) (lf 97318457409680)) (lf 69825498701911) (lf 3375481)) (node (node (lf 10805715081) (lf 8265096208204882935862) (lf 10805715081) (lf 10805715081)) (node (lf 1564854) (lf 7969714092754625363980) (lf 1564854) (lf 1564854)) (lf 2040049) (lf 14228217940)) (node (node (lf 10470252682) (lf 126458870415456) (lf 10470252682) (lf 10470252682)) (node (lf 42336231399437) (lf 7969714100451206758426) (lf 42336231399437) (lf 42336231399437)) (lf 2007221) (lf 83569997987864)) (node (node (lf 125906229502117) (lf 9150621006130030886998) (lf 125906229502117) (lf 125906229502117)) (lf 9076798002144061571270) (lf 3277089) (lf 1080958476085461032))) (node (node (node (lf 4630683653) (lf 954862082686664756) (lf 4630683653) (lf 4630683653)) (node (lf 4094074901) (lf 1130514569895690302) (lf 4094074901) (lf 4094074901)) (lf 12986944728738600517712) (lf 3408255)) (node (node (lf 46732801187861) (lf 737338) (lf 46732801187861) (lf 46732801187861)) (node (lf 14295802051) (lf 7010510426915794632724) (lf 14295802051) (lf 14295802051)) (lf 7584194605) (lf 9329164394)) (node (node (lf 6936696433977169445004) (lf 1032298) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1712209) (lf 7453250307880231714852) (lf 1712209) (lf 1712209)) (lf 2039929) (lf 8855247889082935050268)) (node (node (lf 1035927981061849222) (lf 9150666050922397696102) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 66526963769369) (lf 3506491) (lf 15435874344))) (node (node (node (lf 145138219294724) (lf 954862083089530932) (lf 145138219294724) (lf 145138219294724)) (node (lf 1107989974220161190) (lf 792708304429301768) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1859683) (lf 1138728)) (node (node (lf 6641530511650192507012) (lf 123158993305676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1630279) (lf 999887084514967574) (lf 1630279) (lf 1630279)) (lf 1153054011597390000) (lf 98966247473176)) (node (node (lf 2214830105) (lf 112158642487372) (lf 2214830105) (lf 2214830105)) (node (lf 6107619411) (lf 8191246172719034187814) (lf 6107619411) (lf 6107619411)) (lf 2056429) (lf 131951865233436)) (node (node (lf 94569476931722) (lf 1130488178260787212) (lf 94569476931722) (lf 94569476931722)) (lf 16711950553) (lf 3490133) (lf 1080981565829988392))) (node (node (node (lf 7527046280383705464964) (lf 112162400469046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94905178124558541550665770) (lf 8191147077034557440008) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9003074083391570215076) (lf 98965375107124)) (node (node (lf 48929945329673) (lf 14362034262) (lf 48929945329673) (lf 48929945329673)) (node (lf 1777861) (lf 972874282441244694) (lf 1777861) (lf 1777861)) (lf 2023635) (lf 136349643374616)) (node (node (lf 11476983971) (lf 1117009263874228308) (lf 11476983971) (lf 11476983971)) (lf 119311307530389) (lf 141303889133792) (lf 9150539909450900865052)) (node (node (lf 130303739076749) (lf 138001460477974) (lf 130303739076749) (lf 130303739076749)) (lf 6510321741) (lf 3375461) (lf 8264952087519248678956)))) (node (node (node (node (lf 1335435) (lf 8855355984270085161004) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 792723702625468452) (lf 1466419) (lf 1466419)) (lf 123160269340878) (lf 3506553)) (node (node (lf 14027071633) (lf 1008906378532306998) (lf 14027071633) (lf 14027071633)) (node (lf 5033730115) (lf 7010555458514021908492) (lf 5033730115) (lf 5033730115)) (lf 59930565173323) (lf 15301959780)) (node (node (lf 18143888236565) (lf 15033417824) (lf 18143888236565) (lf 18143888236565)) (node (lf 114912724033677) (lf 7010510430214329516058) (lf 114912724033677) (lf 114912724033677)) (lf 8121147479) (lf 9150620972045170425880)) (node (node (lf 1026919682631049378) (lf 1035951066443415642) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1108007568621101254) (lf 3309863) (lf 1008905279020367912))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (node (lf 1098981675319574692) (lf 1130514570432561222) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 123710025179297) (lf 10201653272)) (node (node (lf 117108257235091) (lf 868410) (lf 117108257235091) (lf 117108257235091)) (node (lf 125908377182403) (lf 7969903248337021779988) (lf 125908377182403) (lf 125908377182403)) (lf 16175177933) (lf 10200875032)) (node (node (lf 8117414155484147122316) (lf 954875277229064268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027448525) (lf 7969786163542802956324) (lf 14027448525) (lf 14027448525)) (lf 2056315) (lf 819740900128636956)) (node (node (lf 26940786663433) (lf 136347898544234) (lf 26940786663433) (lf 26940786663433)) (lf 119311441764505) (lf 3227973) (lf 1032232))) (node (node (node (lf 1155211) (lf 8265105214304626065460) (lf 1155211) (lf 1155211)) (node (lf 1107989974220161190) (lf 5903651732698609958920) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15369789635) (lf 116557561364520)) (node (node (lf 7822230220957683957892) (lf 131955086458956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14430101703) (lf 855775192826560534) (lf 14430101703) (lf 14430101703)) (lf 1007715) (lf 10201022488)) (node (node (lf 123705863938201) (lf 8855464088253328293964) (lf 123705863938201) (lf 123705863938201)) (node (lf 14430134467) (lf 7231979457584931782704) (lf 14430134467) (lf 14430134467)) (lf 2105565) (lf 918820091930968092)) (node (node (lf 26941055131661) (lf 1130514566540247052) (lf 26941055131661) (lf 26941055131661)) (lf 9150593986187843240088) (lf 3490135) (lf 123152416636968))) (node (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (node (lf 4094124085) (lf 6051198665889813790732) (lf 4094124085) (lf 4094124085)) (lf 15504007367) (lf 98965375369268)) (node (node (lf 5972893705) (lf 14362165334) (lf 5972893705) (lf 5972893705)) (node (lf 1777801) (lf 936853181466918934) (lf 1777801) (lf 1777801)) (lf 2056371) (lf 918817895323631640)) (node (node (lf 15235113123) (lf 8855446078252865290324) (lf 15235113123) (lf 15235113123)) (lf 9003002018649834406036) (lf 3178761) (lf 8412724189696705167388)) (node (node (lf 8707709976289488486540) (lf 138003205521430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6241755165) (lf 3506533) (lf 819749697295401004)))) (node (node (node (node (lf 1597603) (lf 1026915280154820652) (lf 1597603) (lf 1597603)) (node (lf 12148170915) (lf 1130514568285077542) (lf 12148170915) (lf 12148170915)) (lf 14967029966) (lf 3391869)) (node (node (lf 12013707411) (lf 8412724203990356328502) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 747678904554274836) (lf 15235326147) (lf 15235326147)) (lf 109412288167125515646877738) (lf 16107266160)) (node (node (lf 85837127663781805736280084) (lf 136354743648356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8707854107422429315212) (lf 8191327230915257237530) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523800631) (lf 918820090991149084)) (node (node (lf 1368103) (lf 136347495776346) (lf 1368103) (lf 1368103)) (lf 66526426882133) (lf 3309873) (lf 100061598367784))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (node (lf 1098981675319459988) (lf 5903588682303826657288) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 123709890896033) (lf 1008889888743620632)) (node (node (lf 99516339658901) (lf 125351037190202) (lf 99516339658901) (lf 99516339658901)) (node (lf 15369674949) (lf 936833390257324054) (lf 15369674949) (lf 15369674949)) (lf 15906480301) (lf 1035911484024356888)) (node (node (lf 516129) (lf 9150539935839179931724) (lf 516129) (lf 516129)) (node (lf 14027432081) (lf 7010555472807673069606) (lf 14027432081) (lf 14027432081)) (lf 1007675) (lf 112160655638556)) (node (node (lf 2751766537) (lf 1130491476527284232) (lf 2751766537) (lf 2751766537)) (lf 16711885015) (lf 3457357) (lf 1080976068271767592))) (node (node (node (lf 1155085) (lf 8412724202890844700724) (lf 1155085) (lf 1155085)) (node (lf 3691323417) (lf 7969732104954111623176) (lf 3691323417) (lf 3691323417)) (lf 1035953273856082082) (lf 125353654517800)) (node (node (lf 13745439023113) (lf 14227816532) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466157489704943750) (lf 972868784883023894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 679987) (lf 116558433779736)) (node (node (lf 123156108116112) (lf 963886874530332756) (lf 123156108116112) (lf 123156108116112)) (node (lf 48933972369477) (lf 7969885257028256448574) (lf 48933972369477) (lf 48933972369477)) (lf 1941693) (lf 8855355975473992138780)) (node (node (lf 90673421238059478307602444) (lf 1130514567077117972) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 104576584825608357357895706) (lf 3490139) (lf 1080990361923141672))) (node (node (node (lf 1433735) (lf 131953610063926) (lf 1433735) (lf 1433735)) (node (lf 4094074909) (lf 792710503452557324) (lf 4094074909) (lf 4094074909)) (lf 1108012517094375590) (lf 963870384875814966)) (node (node (lf 87971199090824) (lf 15033172058) (lf 87971199090824) (lf 87971199090824)) (node (lf 1486246156249423938) (lf 936856480001851414) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 9224480056518695862450) (lf 954846691000483864)) (node (node (lf 55528357437477) (lf 9150621005030519259220) (lf 55528357437477) (lf 55528357437477)) (lf 1761367) (lf 3178773) (lf 1008892086894460956)) (node (node (lf 11879702695) (lf 1130494776270176282) (lf 11879702695) (lf 11879702695)) (lf 14832804045) (lf 3285391) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p18978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178c0018a0513de0164089801d01321274059ca2f060e0cac0a48a328133000c5f981fd1449000e2a8854f000602640f081ff13261604412832f00ba0c1418389a5179902660018bc3139e026402e8ba5060e281c00e81128133273c0018bc30bc6026402c810f0226264c08a809b013a07f44fc841f06fe27f424e8a1f146e27cc4ef838b0492009406f8a3901b6160c30c857f01660d941718a3493fb051c4f440999786281c412804900b607f404c89f8939f000c4fc841f08360b3c27584f517dd264e2a9855117b120965e188688b032f0c2f18a0b13262092001c00313f2020c040807d1786178c04c832b144e127451b4003800606ce041807d0226006c0e88bc30bc627e41958169828e1602001cbc30bc6000c0f0816880072f0c2f189ff08e6000c0b4c825065627e2001cbc302d207344fe89cf0366000a5ecc059021e044c007809d010a022c04a81388aef2f642bb4bf397862814512805917d1289e5e18a07144e2fa65f4811293f3051c0a589f897e301741824bc397e22f0c5184bf197aa28c25f7c3b907290a4e27b84eb04020a4a518c143028227ba462ca31171228423f4c05d060d1f7e3ef87e3098e1fa20d1c1a311892f3602381ff010902662a8854d065a107c20d80850716026404a844c839b07f40e64b8b867e02124ecc0790425268e26384c51345264e02e8992934b0a6c045832093270c8c04c8993060d26861208a1e9327004c042486b84da127445b4869904a178a430c49d14491816310860509c11e3643a890b051622ba2dbc243145d16064f981cf893a27a20b4c169039d078e30685b6839b015c0f181cc8163160405841e180b61e320e7c05b03c2073a29bc1670329071e13681c688130f941a7840907b903be023853681cf03bc07389d890bb07f40e848598c5e16ae31085aa8bc714d427b84eb04a22f54129459b97aa09422bec59b0bc615f23c6c16f0406074238dc1ff03551b462a586110c42187a357c009006204e408845358f1a14d22bac5750b9d14de0ff8bcc8a6b21f4357828f140a1a6c3d8855309ca13dc12f85350dd608e405a80bf022114d63d884e509d614dc2a6826104be0964368885d10d214d41e183d310b221841a784110ace2ddc31785db8c42176a357c7b10d5e09844db46af8d5e26843d8855309ca13dc275854d04be096429a871b10d60f0c1e98239132610644d280b5017e10240888a0c8baf175c2f586328b9318842e4478d916e1e3443e45678a3a103c2b34a2180362f1a3c8c09d02251e36145892e82530164094402380b2008c01289d513ba04a604e812902211e2e10d828b04e118ae316862b177116062c0861b0af1082610487910f1a1e2c26184870f1d2096500849d141108261048bd509e613ac2a6854f036a07044e082f5099e288417484cb08fe209250acb8b137915c60438570942702745e34a0f942604f44f949d3941e04f44f449d1942a27444e94bed810e015250ac1db03ae28525c0c1b7170116a631685a897a7248c5f384c5125d27460ea89d09703009402548c7943e11cc51b48c393fe28242398ba5140d16ee270854b1702180a2cbc5970acd16e62808bb90b2f152c5c0862a8b2b119c2b9c4e117a617ba2b8c057006201aa0d1c8c70986230a027c4cb17cd000e0118001009e068c2bb80030ae216e416840018b2a165c2b885730aee16ec000804e97d70cac20f416582ca068a5f4c01b03a120a610281d0904b209441384c710512f9e499892b098e24925f2c20d0b3f15cc2cf400180020b423c5c78d0f22131c3c54be3840a0a42149c25305252f86093810e97bf120c0cd4bdd808a01525edc5530a9e07dc0fd805b040a05a40e84bd98c3216e25ebc20105212f561038290821f01640874bc397860a3a5e9c62d0c052e5e02e8b9697a3044c00e830701060a422fdc20704a5067631085fa832f065c005819c979f011c1038bcd82ce06aa5e5c047040e059c0d64bc980ee0a425e3c05902252f16196841e978713dc27582529783143415c83ff06e90ed628683b50a692efe0b8817309fd15d62ba8616977b0fc40a884309777043408f4bb98a262e6a2d0c6210b412ede14280bf176b143c10e82389767147c2b3415582aa03040994bb18a1a0d441db840101820dda5cdc5390acd168e2a58b9b0b452ebe28485348c0f181c27045898b12172e30a85ca975b177c2f585ae8bb318b42ec4bab812a083a2e9c62d0ba52ea630a85a2974f006c00e845e8397080c0e54613885e179e30986150bcd2e9602e832905420c1a5d1c07d010200825d0c4ab173f140c2368b9d8a9617cc5cdc6150c4505ae0b5816d09fd2e6602e89cb172f0cac1834b9581420d6a5c9c3fb06392e461938416971f0fec1904b8d80ea057a1cbc0b5031200821c8c39709de0e42221c54d0aa2113221fc443087e158a5c5c9c707b2272a170c2e107212e2621c832708352e1e0c9818b00412e161f4853d05fa129c5c1c3db0a9617645c0c62d0c392dfe30885f18c4217c25bec54b0b3a18043124b7b89ea139c25f8b7987f6158a5bbc3e507b90ce619c834501092dd630789878c5a18aa4b3c96712ee0e7c4c3496787460ea44b34b738e9e09ec45c4b71850220325b7c35306aa00825b6c3e50a7a10241a783da96d72dac1308873074621da5b5c7a707461eaa299c5010a65) (ReplayFast.packedGroup 6 0x12fc18f444b87a2111e2258557088d16660518110824b027409281108b2f065c14281970332087c0d9459381a2152e142816887b70fec18c413581aa100409a41f58af617741ed41c9843a05a20c3c5a3046503e60b181c901f2061a0f7c3b306a22f020f6c1ef03da158a0b5c16b033107c60fa855f03e10a7e2558374825b04b4035429d853e0a7427f40f98a961662047c08f01f200cc5ee425586ee1334217424d849a13c412a45918a72165a1cbc0c3072d163e29c85b88b1b02540af458b8a7e1e2a2c3c0011429160e29c8bb2893f14ec24f43df8a7a0f7a1edc53d07b511a6281846888d7140c23542338a0e08ca1b6c50506d90dae282836a86d314141b4426f8a7e09ba1f0c53d07c10f7629e83dc8b0314f45bb42738a7e09ca138c53f04e10d9e28283668aff2dc43a7446d8a0611b2232c50308c9119e28184668af7185430345678c2a17ca1bac62106e9153e31085868a9718342c945358c3216f2279c5b30b6113962d985a689c316cc2c644cd8bd617a2237c5eb0bbd10de2f585ce881317ac2c543b58c0217f21c5c6010b7d0dfe30085f4852718b4149437d8bfe163a1bdc61b0b210de6314854a86ef189c2a543758c3e152a193c61d0a950c1e312854a860b188c2a543038c16138216fc60909c10a4e30184e082ab10040aa428d810e00c45ee4249808e1c6a11fc53d081108f629c8566847714941da41cb80b6072a038c05700e101be02b806e8473143c11d42378a1e08f20d5c0470355089e02e8302835f011c0d741ad808e06b20d8c0470361074602d81d0841314341bb406d80ae01b2035c05700d507f6285846e83cf14341be41cf8a1a0de20e6c50d06e906de286837a8367143c11c41958a1e08fa0b4c50f046d044602c811082cb00044e5413180022722097c001137d04a6300859c822704c42b0812e82170a0c25f81f2816312fc18c406580920b7a02ac24104862b72012c001137609144e04023881e206a008c0010aa6139427b84eb0a9e0044085805504a214d401189c713e616dc022886d004a078451481c50fe207dc0f981290062059c11c8bdf035d009627b84eb04a2015401189f3145a05a450f40238022042c27b84eb04a214d40128023004a28740128055145606d4008810b13de091400089c500ca2f8427b84eb04a214d40ca879f05fa1e72012c01100aa01945f0810b09ee13ac1288535004a02c4089819504860592058c5530a9e07840fb89eb139a27a40eb8811051a1fe2012c011021613dc27582510a6a01940898be10aa2153c01280b102c905a612281b50f3501960088169178e027403281a385ee040a0cac5510a9e02c6058831c82d300044e281138002051c4dd4065836e01142a9855117da068a02ac055008e004427b84eb04a2288438d405580220164089801b10ba004402a810b09ee13ac12b853500ca2184517406597c2042c29a806505ea15442a7831d032a051c4f9416582d21e32032c001138e12744e1405580220154517805900ca07f45f44065821613dc275825710c214d202ac01109ee13ac12b80650122042c29a8055039a07f410982f50aa2153c18e82e9090e05940e74055802213dc275825700ca06cc27984f702f2011404881b700aa016427984f505d20bdc1788103054a027401041b380ca02440d984cd03cd06de01981b683cf0194048810b0a6a15442a781b3090e0ba41788319032a073e4d088c710f506ce02c8791036506de02c85530aa21aba0cac78d039e0bf40ca886e8367154c2a8821503ce068e09c810e832b092424e8a1882d30bf443741658f1a0bf40a389e7048221ba032c001027e26fa008c01103c20192073c1670331037e16d8394802328c400880df1406281427b84eb0a9a153c2678a0b0996095c05940df80020bd44de40b3917224cc145887e81630bb418f409b84c222ea04cc3d1089900460008a31137a0ba4032805b03fa07440088001146226f4048808513fe282450281cd0aa213dc27984eb0a9e11fc503847304ae27841248099114e0c742b283271419026644d88a505fa222a032ca3110d10096120824313cd000e1a1844c8003000c5ea8003004a01745e88003178600045f18a00800301945e18a0313fe06dc0128ba5140e0bec461800102c9009600180b300b2044c00d8829016601640898009003601940018bc30bc606cc0738be117b608244e88195044e009424e81d713ad009602c81130136043c08a8a1300ca276c04c89e9004a037c05840e79786178c4e9849d141d02ce0018be31049019614980039786039c50289ef00b2044c00e80b31786039c2f18003143a008e0f0886080072f0c07389ef140a0164089809d13ba037c08781150006008c5158b810af2186c2bd8149027a28cc50888c517c22754186806481cf039c5d289f906560c12073c169000615442a6854f034601640878113013a051c09f89f913d627c44f989e3065a107c20d8b8917c20e2c0ab84cf13ea0c744e689f709960c3407386f483472f0c0a389e082d32f0c2f181a303c205a20d9ca2d093a288a0d1c2cf0006068c0d9830483470b3c27584f308fe2f0c2a6854f140627fc239813f13f227ec5c484cf1416068c265828d13610c1627584f5028e04fc4fc89e3083e106c06dc4370729026602c8113013a288c4ed89e91432037c5c040039786)) (q (ReplayFast.packedGroup 6 0x219a4e1c9c5138509be1db826e941712ac515446b894a11aa4fbc27b141527a628689f68bd30f942f445ff87f217fa239c40308e518a614286288c5b0fb43164623811a188a000c001173110be14189e8877715ac1dd4331866210ba516c5070a7e09dc1834a2b8302119a514c3b30399289e1e08390944b05fc25986ae944707fc0d841eb83fe022c0f5412d811204b2510c167035d287e2558464943b13f41294537806a14da50cc2770d9d285601f80d6942722ac13d8740932709ec3a1475787ce1d5a235c2a908d525564c98a13095a12ac4aa4a13932626a4258895c9327128c25384a512ad1d5e1fa83f30ead22964c98b1a8cc319844528b0e94230fe41044a0f8a42145c28e89b2941b03c4521438d871a2f12505c3eb1775281e22e8020940b0fb41d488c2839705bc0e54a03814a2f1a500c283140919761fe82870ada19724ffc1ff035926fe01e806a937729240728aa492f30e841d283a712f11ab625884648d570ffc0db4127824e01b2332c3e7069a0d9a1adc35b09fd198608e8117151507ae0f5820e84af14b412b44f989f206da2bac5750a6509be296826e8cbb12e42b1465b87ce26fa32cc453094a119a31bc4f909da0e52239c4bf00d20c821c3c387148e28ec08c8a44870f0e1c51f811b14ad0e1e08e8117147901d61c38637070e01d4007800501ba058423986590d5a0f2406a46598cfa097c326465587da10c2328c4b3137511ce0228a06870f0e1c505881a870f282c35584730092011c0228a7516122d445b481b9065e0124022865b0cb20e1c17c848f091a122415386650cba198419884ab08a2194423282b90bee195421b83ed06cd1aae239832f00920114355865b14160e4432c839d0caa0be424782b90cca0cc432846ad8a4e280a355c07f00ea011c0228a0b0d5a29940e086aa8d5b01fc03a8045037206d4537848f04251aae2478213168500a614a80288d53012433fc351072911ce500807f0092011c0228a0b072211cc53a8a5514ca29cc12283850cfe199e148824c88e728040248a0b072201fc03a80470d562ebc2b4848904261aa42398661037207045a144738092011c2398b4f13fe199c262866488e7011c2398b51070a2b82355ca011416148c0248391008e123c50681b916a22d3c57083850d531aa435684c50d552836291848f0cce199426286609417020420d4a0981d2292a503ca07141203ac0718a429413281c0228a4b01c2291a503c0f301da039454e463787aa18da3c5c2870f1528061ea82f300ea05845008636940b12f40c7862102d1280e023821d04a528060228a0114a2038c52d4a0181e6039456549ff809201140da81b914d5004e00680130032007c5b781ce93fb2efc0d549fb808e06b400b808493f318442f8846493ef0d4429684fe93eb0f245e049f388a611924f8c5130a65150e1f6854293df088405e823693d70ac4161802093d3015c02d84bd031e07e24f3c3cd175d278e15381ce93c30fd405589bc93bf0cec5c949bb82fe11b2187c4a713750c361ea8bae86170c34542830b15010c36186830f15fd277657d82451699276e1df861c93af0f3c5d743bb877618724eac33b0899274e21b836693a30bf45b649cf88060c724e6c3cb041116961bf85a4939714a406f49c987f20ec430149c79556046453b49c583b2075454b49c39522075c598467b8cf605f40c1865e8cf7192c0bf867a9383114c23349bf869a0da24dec34b07420da24ddc453038a0bf424f413580ae00540038059026a044a4d8c05700b601645438b1303ae2c524d2c3c30c392686183837f08c905de29f827902ed264e55a811b1531231e58d8b2502322a62318c57b0c61178e2f18304918b187c1b348c38a0214cc30888a78be20dd426b8466914b046c547489b840605bc0d6488b83fe2182434c03d00dd09be1a881cd05c60e520bbc4a9038a0c9c2d4826e82eb05d40bb84fe8bcb176c2f2843090c3059c0d646238c460a1c036485d81860652414c0950109209600e879116de0342315c62b0c1d11ae229846a903701241c842ff893a0bfa3cfc34d1709028e0518bc68f3b010c010479188b614ac27f4215843a0a140d94211842a01dc108478d96ea2e6a3c5c40300d204e238dc4c510851bd61218ade8d5f1144233462d86960e741b44543869618b22a0c5470a8615042cac4510b2918ce26686328c5b0e7411e83690b9618c2314c0bf0365189e1fc81cc81b3027408840d381b20024069462589de2eba311c08d00dd188627d81fc8c3f10dc1bb461d8a4a2eba30dc40b07ca10c230cc5c90be2119426d83668c2b063c11b460d8a5a0e62305c21d0be918261a881ce8c0f0afc0f340038ada000a301c3510411180610e82388bff0f140e645fd858a07f22fac52d04a117ce29683c1072517ae29683b7072517a620583de8bc7172c1b445df854e11922e7c45908ae0082219c3a906d20d9c05382a702720c840a6832f08650f861f383e08b7f030410445bd815e04822dcc3c5088916162d485848b6f0c9c10c85a904e516ce36885328b63086413945a38196065202ac5a300aa09145a443e1869a0f822d3c057011202122bbcbf10fd20a6c5c742d18aee050416845778aee2af40a48b1c8aef051c0a1814b15850b460a2814315f501361fe8138805300a416885770099168e02a8af48b3b) (ReplayFast.packedGroup 6 0x31a605c802098cf087c11080208f1b144c4f882890f19318e1118c6298cb011c03f866698c70894010495f91760a2c440470792be1c1a630c9ef046e087c0104c4d962a20ea24fcc4d093d317e2968359044a13fa05dc40116de008405d8208939f01a44e74c5d817e06524b5c4fd049d1c36378893504d2211a2dbc5070b6d1c1e4b0841112d51c16382870d08221c1a62dc8450f6a09943774c5991021ed412f86ee98af22ac145887098ab2424205891498a70994378459d88061672628c86f051622a2627c16102252c9e130867c962b2c5448a49918a2a264257ac869164e2112434c86915e93136626839f189a0eb43704bd997b21faa5c9c8e7073e23da180cb930aee0c045cb4c4d91ba0e9c36f4c4b869a0f9c60c449f91d623ec1d086ee86370ff415c833b1782079c1a9831b0aaa0c8418c812b172e111a18dc3fd089a11140958b970635070e0e1849e9893023c17c449f85f6127a623c4f1175d3116378826b0f6d0e4e1a6839298870f440014c1998320c9a4eac56b079e2752620c079083d275e2b583d3175d25362b589d6927f25341f383e9127d25364b783f31299026619d809892c70e8c4b1489787ce225a4e6c0c11399281e1f2890888b7116c5034c3f84d61b9261ec2b3036d175e2eb83889877137c1ee4c35814e30d25fccbf90d9d30e612d8844986f0e6c61ac2a703cd30ce25289c097870ecc3014b7f854e302a57dcafb108d17be5e185ee962714b4129446b85522c4c2354a7594ea20e24e0c53316fe2702618c3ad073e1c1a616c5f10b9227046168368985f176c1ee478783021e1a4b8c3ed07ca25c2616c0a702f608da615c17b02d1207e40f84a3095212944104c0d981a211a011c40b004530a606083cd04111c16205840f0e092e7629d8b9d13e525b61f683e512d92e2e15c8c0a954b0cac20b4337866e2e2a52dc50315491996154866514b611b21c9c34b11dd0cb61c98395065a106a51cc4bb1471309e25184a91019309613586dc9847098436a4c2184161e9260fc3ad0dc9307610587a898370d5c27f4c198bb20f7260bc3c30dc5251e15d8318926f251c49b4939869a160249bc93907de0f9449b493992720fa44b548c589aa231260ac2b503f92d964348b27910209643da486984ce09743cd4155880203040aa8869026d04d6039816102692c8e5918b65085a2c9a591c427084a2c8a5b3cb2516c610a45b34c1380b2015c09b4c1190fe21f4260887a981f146428b8872933f14f429d899e920b14f429d890493370fbc1f2888484b7266c440825b0ddd28a61a88a28981b09f44084815902a129c25484a3102d302e20080c118130f2c0f34bbd894e12a43fe49a9922a097443b495d912e0fa44434827881e2ef240ac81512ba12d44134815895a12bc40a481f935212bc255881e935326a42598826980f00e4035477387e20f943b9495384fa20223c4c18303021e2242dc183101d1cb64a9872d07d6216a4a9c3e507e21caa4a7c95307ca0fbc4a7499b84ba09a436a495392a60fa44cd4c0584ce09a435b48cf980a233c1f488fe980b0f941f788cc98072dfc299478783061e1a600c74507ca1d1a2d9c5010b652ffe1f583f111fd2fde5fb891497fb09a43734bfb8a5213fa5e8c4a517a12fe6131882a97ef0fc43a84bf597ea233c1fb874697eb0fbc1f8873e911b22341f2888e8c27184c4f84bf384ce1e924e9c9d30bed2fbe0c181810f052da65b48728976709fc5d94b9987ea2e625f6c27d03062e7a5f4c4b310152f8625882a911892f7e1f383ed11fd2f6e1548618928f0f9c1f983ed128d2a064238a8112692f66133878297a312a44034bcd84ce1eb25bac3fb16e92f16183830506fe2ea411984dd08cd2f0e1a5829296272c4c2fb4bbb8a56094a319c40f0c65231628288c4976709f43934b9987da1d1a52aca5504652e06296839296ef09943634b75868211125b8c48f123d01c601d8070930b0e7c1d4898496db0aa43564b6985021faa5a8c3050ace1ab25a7c27d0ffd1d9627282328eb323841f887408eab1d645a7875507de1d925a7c3f107ee24e23acc3f307da0fd43ac4b4d807601b25a4c75711920fdc3a04a7791d629dc41a4b4383021ed251eca3d0e512c762538b1b894a234258ac2670f5528ce51988408eb7129c252875a962710dc1b64afb84ba220a57ac82b04c21e4a56fc2670f452b761a184448c3f187c1b64ac38c220e7c2994aa58a76114c2528a9d973a119a54bc2f308e5179e21885e70a652a46350825d0cf92a3e13b88b8951709dc45d4a8584ce1ea2540c2670f6d29de12e887094eb097443a4a738a1215ac2b14a6f86ae0082517c32f08e510ce20186110c2e1724266843290cf219c5174a6b8ae611a2532c36b14b710dc2fb4a5194a2211252bc35900410e3e1de838e94ab137c1b44a5184fe1d42525c92b098a248a524c27f0e9d257e205840f12bd291e1ac84fe948b0bbc222460d86b21832521c2610f611956006819a89c7138c2b145b184ee16c2319c23d0c66195251fc39f06d210dc30b89f0947b09743994191859206440fe4a3b8a02141442a4a39857607f251bc53906ea18444f84a3584ce1c72519c92d04ce1ec2518c6110a6528be4168a2b84f61ca237cc3a30df116de13b853f0b6d219e13b827f0e75218e433886309462192433c4ab094a))) (q (q (ReplayFast.packedGroup 6 0x31f427f40df8782037a2f2c3e5081617941ee4cb5875216ca004c01b001206625bcc4b70ada2de2659c28318ce08da658c2c70d5530c610e80c30471262642781a912f3087414885f492d300fc01a810492c3157c0e4484f843a2c4a30ac2830c291d8e00e800d019d1cae39587630152213a395c0ab015a1caa385c9790e160eb41d789608657017419580848e1725e438589888e230cec5c7470b92f20eac4b446f98df21c44380839d0e151be637c8c310df51be61d486f8995f13bc27e825081cb011c65740e381c60392630c2a71331180e1db860286e70adc165837318c13206141822101721852625c50f190129e615c8a78897b12f40fe4a0d873e273e1a582a907e60d9a36ac18d019a08da276c53d0a0a312a07bc4bf139d03a627d84ed049d038607080e901ee283217fc6d50de20a2c36b4297852e0bfa657c167073132b61d183a911b92efe10180ef03f107465df81ac82eb05d40e8479d88fa06b21ccc29d0f39036e06d8398995705a45da8ca9807e0342601c6dd106609a446c4ad398062b4c3f54ca7921a0ea44714ad3980609e44164a098fe21fe41458810884b2b2c2128ace81cb282452e80e51599282607b8a0894ff257c49a447588a211d253dc8ed122e0ea449a41d594f607640ea8a7e94f729ec0eb8ad2994b23ac3a880af1089328e3ff88050752203a638cc630be9300e13e82770ff1286650c86d68a17142c28781670335300601c80d693bb226c44581f88c6b18d44ee4bfb97f61ada5ffc3ed07e21c825fdc7ab02a21c725cec79317de1eb254ac35117f52a261fe8157188519ae0658a888cd319ac33782790cd12a26142840118251a26039815e8cdb0d2c1cf83688cc312ec5ce46478d26191c33686610d0a071434d46618d16017402b805b00b2018454a8a8905fa043434440f38cc203ca5cec3ff058a0c7a585c2bf14511a1e29e853f0d0d2aae15c831e8cd709dc13e866a954f001c00b819a951b18e413486729437015c02d85550ab207e24e3c9c7154d046e5468b0b02362aaa4fec07b052127b61a883b1072916a62d48ae089f30ffc16284f90bf9279629d84a707ee0dd24cccc0313e51d9e1f883ed0ecd1dee5ff8c008ee71dcc3bd83eb1331217e14083f106e9207615489f28fdf0f0408147d598e223ea3cbc797143609144f64797848609044f242d785ae0e523c4c79710be05fc3f7417d8f1220740be87d48ae715cc23249a188a22682398c4a5173911fe3b780ad0e610d161a281590899092e23f89fd049613fa650c17f0cb127f610389fc83bb09e40ee46198c3228c264fc21f02d1291e52380209247202449181c5116905160a0813b028a2b3a548c3510baf14b41ca451d8696147411e840f073a175a037c401152100c6018806e8bd70d442f5498f93920fe41d8897f8082073238bc401036d0f6e1a083da8743263c38b83a112fd25ae277896a993b24a445a828b10f529e61ff81e6812f111404b844894a714141fa837481e729e455481191559012e013804a81c7038c07980f514a506f609f8abc809706f40254c9b878a284264cc21b04e1206e122881a96cf15ac2264b2396462d9a101c16f040606aa64bc315006a01dc5ee432986520a8403240818932020264ac86f04ba20ca649c52905b611fa648c0c70329323e6338021016a06ca646c3f9068615b42dc4a3f869628fa599c21d166631e25d6c4ab1187140c46184d309a22a725cdc0c70796073a5a3c0cb042918c63188b9a965f143c597432187fe0c82548cb6f03991e362b082088d2b09ec1ba4691808603b2346cbad07b919c63db8649908e09644414463977e06ba191c05b00ae07c4324431582ce06aa113c05b04060212046c08d06460c54036800d044d020623180f880eb1e3434a807507460ea433886910d1a14b4040478d8f1a01d634a86a100ea14945a3478d8ce21e3434a852f15222d1e348840f0d492a462968a908f1b011c338825d0cfa09343c686a48b7f10042df433187de0cc211fc10d047d273620089cc95c3086413b82709037090c5a34635848609045704081810209741348635076e106c40d4b5188a212c45a84c8b842e0a4a644c4f903f931760cd819918530a0c5da459d80d216725d9c28518b927561fd89d497331004614475997321d625b4cbb316d1064625f819093e712944f945fd897617f2643c52713ad209600f8824914f140c4534c8587d20c12641c517074e14ca640c2830ac530be308810d185d30e61e38a1097f30d0c267458987d60d3405583690b1227da315c62b13e12e062058582863f015c02e831e948f318c523425b8a5a096a043cb8109fa17d2037c08700dd26a64d4883a84b730e412d8bf898ff13ec2768250826b100460980c10269306e03b8160941f14b460d4991941e264262dcc0518b531ae0608157078e044c50182089847064c635426398461e6c13186b6984709ac6114adf95be20ca599c16716252cbe10e879083bb07140ee4a93856e0d4c0db49bb95262ccc0eb8b2e81db017463f40e1937603b40708a5298ff0a6c0104c7d8fd2004263dc4fd036528ee2838a3a98d70a146354c79962617d463bc2070359301660286cf04d61e4a635cb8718ce31aa63ac52b18c613fa639c83718e3099c3d34c6f97e620d2636cb5b167607545aa4c6b817206ca523c52d148d) (ReplayFast.packedGroup 6 0x9d4046869312121d1446f83f506760d0c19c88cd120e12b4262858f12060a240d4824c811b0a1c04683eb07ce1d02046c10f0506101c143808d069a20d43a0810d044e0f7c12b85b7093a239a12bc49311cd089e14188350ab226940878a3b120a09d42f0846f09e60ddc2d8849511cd023608782830ab2269451d8905080e0a1c13a808d11d620d43a085130432043457d83dd0bba17842bd84f30b621264473408d821e0a0c2ac89a5147601fc4828407050e09d40e9808d068624c43a78843021a2bec10c80af07ba0cec2ee85e111ae2ea427084f3170a12c411985bd0b6200ac13380f8811b2414203833b011a12b425188d4811b0cec143827515f60232087c2830ab2269451d807f080e09d445788ab069a0cec4548b85116d025e024839b012d024e1fa810d069a089a03fc04907360a0c2ac807f012618744db40938ab201fc024839b0ac211340a682870506024c1dd810e844f1a3464c410f84ea22ec3a88845121223ac440810d0a5216142c54093829a101c143828304ea14bc53a8a7703ca28f41f3834d021a2bf41ee828b0bc220ac2708528811b1d143a6879f0e7d01fe1418559134a28ec024839b008e15842268159082a101c2af827500fe169c042832b063a1a4c347868b069a2e1434d407f80920e6c2b08559089a10540ac8227020a011c29684390772036a024c08d077a043c04980478a5a011c024807f072a0a4427e8256812702342ac8561077a024c222844d082a0564087826d044e14b408282ed077211de1ca8439995e081c50e43b985a6014407942ed8a5a0a4465782e901b509b61de86d304b70b8c4c840f380f6318c079422798ca0a1c141822717ae0a445f18207162608946008a1503e1089e14382830ab6154c63f824d18be089c06b8c01142a001c41481f083cb21b4354882c812702341de809305cd043e04683bd012f156430e810e812710e420a8097011a0ef414382830ab218740818107008a00cc04980d7002a007404f808501e6043e1418af481e714b42fd8c70812f02341de86d30ab226e421c82ed020d023604682830772156404b40ad86a22a5423b8b7c812f1b4c171823b04b627b2046c287021e0a0c06986b5077215842ac809717922f8c0ad844d01e602340f280ad105e043408b872b0e1e2c8424e8b2883cb2ab409d8aa8812f0a1c04b810f0506034c35a83b90ac215640f2844d029a056c04488a504da02b42c480a90d61162641c86cf0b1220d2056c701015a1b32136c14315510796143810f0506034c5c480f3011a07941368aa9156a2adc4358ab084db20bc08b8b2516522c84136849d0e021b6a417cb0f027a2b0204bc2870772025a380c0a9015620ba369c3510c4d1ad61dc8287050615642d4c61d0e7911262e4865a88270a242d4414f8e7a104c48488eb11761bbc0a7858888271cf413486e30dbe1b5c1f3810d069a02bc1b485c70bb2104c1ee40978ac2156404b815b089111fe35a847f015602a442a46b58e021ad405786d2987b20b42c5882a92f71dc41f8897a90b315644ed484b8956212a3ddc7bb09561efa39ec7290d6609a43a844e98db212ac27446d98f66210c13286ec8d6302bc36f40ad8db21cf405686b08db302bc05486d88d53097445d4583880e162c42c858280eb01d43544391999a2442173c2e7072126f613387a089d320f437382650f5905d627884e909ee13f40ba40c58516160a05bc0b7018a00824dcc3f9137126d625889bc8a5309fc4da40df8a52037a54ac50d1529077625481dc88eb145423a41358cd604d218dc3c5063516f61fa85bc97d30f2c5f446d585061b52548c3ff18790f6e25b83da93230edc5484227808e089a095c52f132101b6095806c931f0d444c748258032209251bc501146d31ae1fe8c6a8ccb12c4332446b87e611aa2dec27f0b792a3654686a29323144c4c8409987f6026253aca751211049e0448126905307fc4144a1d89de28724a3c3fb09760cec4a34b758ada2dd2668c2f505e211ca667c2070361333637581510e9918661f782a907521862665c0c70c0530661f688c51969181e20080c10796181a4fcc2a70d59135e2d9853309ae27e25f4c0c50582073a0bcc1a702f12f6e28285e28213030408445bf878e16fa57dc3eb021a30624dec3f317b526e61e3835105c2189a233c5f10b92119c2a289bc936b02bc1fa811e8b4b119c2d28cc6935f26b44d784c7136926b626184c5135926de57d8934936726cc4dc84c1136d2df6294839494fb12945f441df850201841fb8b7d03bd076e1ff81cc83ab076c0ea8a7c85c30b842224cc9812a0582663c21904ee08ca662c25104a6081c0e84c47988e05a265fc421194732fc6514cc386be16ea660c53f0436181265fc489187730ec4044cbd82f62eca61dc4c5102127065da81c90186039a319c39d0c65061e28383ed075602b44e08186974f23ac4d286de830f141c1f680ad030d270626f85e28ec70e8c4e0445f8ec6117c5d3800b019d0c0e228852106052bf65dc862f0b56176c61d827095c71c9c13c873a8c3f141430f4ad186162bf20edc05f03aa2b440ed8ae299772cc40df8a689973002c00d80d08d2b14fc34a4a6f814229ba192c415088e0c941c846218ad208ea2aec5cf031e12f2036c089007300e40364373831e15742b083730c4208da65bc50f18ce)) (q (ReplayFast.packedGroup 6 0x8cc64784fd09ee0a945f8814907f607b421d8b0715e2132c0a08be50b890c46022803502ce0b840d5807b0616020c0778489090e0bdc17a80ea8617037c1ab8a5681d7105c5848b0701d62bc2181caf715ce03ac57c42ed99a22fc2173c3eb11bd026e13d886d01361e82172c879123e09843d642e38e3a1ccc130875085470a8c59740a5803a029465b426986162b441348a8285c3325c01a8bdd00ee218429581670906066c14cc21d0b3509a61888b02829312fc3884145827a05140a48b1084b70e7c1d487cc84af00d404782328477107c225423382ce039c0cd81e5850606ca0dec26110fd05463cd87a105161eda075c4cb01d5050626583348007000c1a18c488277141c2908181060615043b240f98a4e0f5407c8bae82431d4c3a784c50e9503e62b4874f09121d2c262875281d7259c4d38995073a260206bc0d7028204f40a38b0c81af035c09d81431591035e0de8ab881a72ed414740a9935e26ca04fc31d137e0c6203ac4b309621ff2023c3cb14f100b61cd8102800b0794002802d0ab2011c48a861d0786035c3724047808e15640028909013e0792023c0050152011c475856116160014054891f008e23ac03a84b101f101d60548005008e23ac2b08bc3014e01d4002892708a222ec0f28b430b4902a62ac8005008e08ec0f287a504ca2e9a023c559008e0e6c30e83ab06ba0794002802d050e0a0c45d87510dde04340548121127217842708529029a0122054c005117607941438751021a0d741418ca501d62b84016895f14f5011e002802d050e0a0c1198047117604343a8404785060a1c016800503ca08cc2b085590152043402340a986ba1cec05489a502ba034c36b8151077e2ab2119c77b0ab2276c1a6835d194a196c2e385d9081a0f720f2c85903c9089e29e853f10610806281873083cb0a0c002884480eb0014141848900ea21120a7c5ab0bb609c426f85808243315449a40eb8b5a16bc2e5840908de196c2948427127101d60028489117601d4484810d005a24541438bf7126a0484075892c824322ec29f850704ea16dc1bb846f0bd2127449640f983de2362075c4a50946247c240893081af09943d5409f8f52099460b861c80eb15641418287000a1d443948047934a1acc132871c801f1124308400581f200b4143800f000a14bc14185610ab6154c13a809f15ea0ecc03a81ef14520abc16082690ef614fc2978501008e1cf45468bfd0dc6300c0868c63096217d42098326808f0ecc03a8a29008e264434482e5020d027e06b800504ce1e94090800504ce0a1c00780eb0a5e0a0c1d482010ba213840f2814d013e012457a409f829e1c32024c3c10206012400d8359013e037c63c41e5850e27dc38e4121950a001207cc00504ce03e43d4411f894e187a07cc561000a2c2c133802d050e1dec06b800f01d609d40e9811f021a03e208fc2870e3903e613380f90b5a172c10087a481f3099c230853f0a0216c43d2834d075208042f185d10b9613842ee83e109ca048424d8cc7005603e206bc02d050614bc626400f937a00160f28283005a03ac002882d107620e41d7815113ee13842f6861b108d001614186cf005a0a0c14380050ce6047a002c005001e01145c680ff020e0edc06b411f850620b40f2802d05060a1c39680eb0ac2156c2a98275078220ec41c810d044e011c41a82010b8e17442ec84e11272047c203814d0be60d64024422783ca0a0c41c810d005a20ec29f82870e5a14bc075850104ea20ac28c821b044e29dc1a683a90402178c2e385d905260f8424b8840844f14bc14181e51072043429f802d050e1cb4280856104ea07bc5858833107a12c41bc84f3187a26da100c3a90cb5011e1a8860314522fa41578047016e318c0b98b1283cb0a0c143872881d700b41438283044e08040f280eb0e5107962978c4d075231ba075c1e501d605341418227014e1fbc36741e584020a0c016822703ca20ec41c8835021a0d342f28846830b0dec0c24227850e089c0578a34844f2fcc100c561014e2f0a0f2c2870ac20a0c054c0a70e7620b405780a91156180c36b410f8522080426740ad85b62642040c52d08ed012608181070066035a016c04907360a1c141855b0aa600b44c789c90da60eec04080ad0d061a1402381e4815b020413a85590aa6156c2b08283050e01241cd802d015a043c0408049073600b436989c9131e0a1c141855b0aa6317c12d80ce821f0a0c43440ad87761b4c4e4898f06a21d4448486a3126a1a84086804705c222044af8582808f317c4f480cf008e318a04bc3eb121102361f586e281030204016804907361584141828707762724585845f011a264457a408d85c61b4a040c02d00920e6c27d85530159011e14c8990805b0124016839b008d01fe44182610f6d011e2ac856105ce1112016c049050e0a0c2ac81d3080e011c01686e311be0eb44ed8908805b00b441a86df077609a4475402d920a0e6c2ac85a90ab209d403f802d0dae0eb44ed88ba805b0d341f38505021a0f742ee85e11752172c27084f30776023428983ad09da1b3c10c80af0b7a16c4119857b06d600b41338080811b11fc37780f513ed01fe37883ad077624d2023c407050e09d403f80470ea622f448588ed021a0cec1a188db126612b4276404780920e6c04b80470ab2269403f8407050e) (ReplayFast.packedGroup 6 0x1e1c3ca44e58a1a0f0c21344df92c625ca269c7c307461f121f0c00d07c11266066849885670ffc1638209039a0acc05b42c787fe0d4c1e180b7058e079a24dc97f041104260ab810883bf12d40ef4499817a008224bc91b0986248224ac76707ea1dda1cbc283043a30a41cb8168813b0274068414f84f60a2c5c0840b021a053c31743b187621b4a249c56d06820fec226404d82ae013432e8b79006203fa1dcc3fb077111fe0ab810286df0dbc3124477850a168a22fc02f01fd10060638600863b01dc0af4317842607c2123c2870639044e0f981f90117022c109403d880231ac2df80c1078e055c06b844d007a0c5c5018112828b051412341e3828a078a0a1c14502850c2e0a2830a816f051405b40f3828a03ca1b9c14506e5116e0a28cb2889705142ae4449828a29ba223c14508b50e660a28398887705143484429828a31c2213c14518e910960a285ce80df05140374421828a323a076c14501d910760a28c228177051405d4413828a319a206c14518c50cde0a28336881305144f543e1828a20921efc1450b4d0e5e0a2839687bb05145c34085828a021219cc145067100860a28020878705145b743b9897e312a1d5c17b14b50df60bd865886f71524154833309a613544e98a1e866b02fc3c5429787e60aa414b84d309aa274c3564333936a28c2195c09f065601aa044c3fb068212dc5ba844d06020224096809f065700345cb431d897e01a40fc4311843a0a0c0b441db82f608e20ecc4b7171d071e29e8b8280c70acc0ed402b805607640b180630afa071a184c145019231a2049c27b01250c0e170823685db09ec52942e189fa28420dbc4fd036d044e099862302250b462608840855714f46424299850e01a425f81fa852f12c430c42058ada2b720f6c0cb050a31ec38b4145828a07b434c869d098a1a920f6c4890d4219346328b26828b0514632867c82fb0fe42dc4145828a0984326417590362bcc1208ada828b123c3504127894a30b208ecb17048a2af208dc20502e9045e29389e681af10040f340a582fa1e22027c9c70236047408b8a86808b28dc540403597aa0042017c12705c2023c017803502ce0114027847b090611e40cd816703da06ac5e7807b01060c2c20f80a50289013e09382e1011e059c01a8c77009e122c0cd80b5017e044406b404f85ee049c510802f05d2059c0d68081010631dc17a808f009e107c223404f883a013c0a38b22852b145c28988fc824f0bdc14b8295024e288401a8167035a01dc5ee8c5d01060bc417a848d09160a640818bb7176a057c2ac8561083e111214cc167144231dc65781cf015228cc5408c6f098e130c1cf898c852f059c0938a21006a06b403d850b008a0a5a0f1c52d03c50a5e29682e903c70e5431b84f509fa078a14ac167024e288401a8c5d13fe00bc17a848b17ce31dc0a38b6309962d6a134c8fb126a10444844257878a0fe40f3424796de06da119c28b117108365ad838516b1078e5078a4683a71c2c37c40a5814a2f1a093c167006a120c0cd8233024e087464b4127806a120c11984fd02ce066c01782f102f6122462e80df1736085c1728127028321cc47d82610f4d049e2818127048e050449688eb0a76114c2f78658828309843d287b1073e30ca093c87d10e222041cf8517186503ae2958152805f059c17a82f701d628840d68083005e10840a084f10a5a1074093848b04ae0a645678b07085a2c22093c16701d606b4041802f14420504296852718ee27fc17b82f5084210740934143816e073a0a0c02f02ce03ac0d68a2105ee0ba40a084210106020420b414182ce00d417080eb144231dc0a9819b0916050c01782f705d20bd4513814082a70874128414182ce31dc4ff81278282049a0a1c48d04a208740cd414181520e8c47e88f9098623da093cb0515f20c745844115869e237a027c9131222130c48b402f81d6288401a8167022a31742458c7713fe0bd40178af7009e2b9a017c16701d60b845108035022a317423081ad010627fc17b82e905ea0bc4081814115da2bac5778aa115d200bc14a83650556078c2e081431576049c199414181d6288401a8167022a317424582e905ea05040278b0082830ba417082f701d628840b381ad01020454081889b006a3174230808305ea0bc40a08b0515fe2b94551829506ca00bc15585b50a6a052c0a18b07157e049c14b8b03154a2e5c0ab801d0221049e184812717e209a20a0c11501d6288401a816718ba122c027411582ce03ac63b89ff05c20bd406e808f022a2b2c56384cb028217142cf820d01ae074c04e8111017e14da08ac115027e2bda08ac13f15ce05042e1837d01ae054c04e811502210a96478839f11c10a662038299084e109214cc2a5160908ee28b876281d703ac0b380350906066c0f6c47b053103ae01a848302ce066c24482e1090e0bdc17a82f1008a03bc0d58bcf00f6020c185831103da023c168823b01d50b46203844b02960c0a152c429159907b601a816705e2120c0cd81ab00f6020c0738bcf08f20ba40f68233006a011427e8c67054a0bb4168431d95de1594265893285a3166420382d083db011401a816705e20b84241819b035601ec0f6831196de2e6a0f6c045006a0b84241847905ee0ba417a82f1062210840b381ab010601ec0cd80ef01ce0a0c0e9850b0206)))) (q (q (q (ReplayFast.packedGroup 6 0x12f6297850105061e942048473894a14ec1c9834b0da617a2204c6110a660e7c0a0439388a614ec2f886050cb2085c6154115872604521b9c869024e1464131852f0a020f1c1fc80c70412079c1a484fd054e06cc14185c50b82086c1b982e486fb0f1c08243738a76114c2b9436d8b920a0c217818f140205a40ca82a70442087c05380c300420db415a87411426279446442cb858a13e438b85b90d55073e1b9842f031e1b5430a8a930596104a093c0d704c621a428c8261024e004c3ac82a50a66184423986110b9214bc1be81408027031c1e582bf0b2e011c0e780130d22191c2dc412784c6102415287590a5e0504299860f0c2214ec28081270b8a0dd413a87010b5d049e29d852f0a020a0c17281270f49102606383cb008e10243088b6b0a6510262f885db0e7227cc32c82a702f61a421bec42f031e0df430a84fb044210221bec0a70cda1caa181c53b06ea279458d42af88a614ec2f8860513e60d244f140d784c6035c0ab8869017e0f44081403d8ab200f212bc257055e062418140d784c21eac13080d7054a14ec28c82630a5e14cc30885f10b9217f439e837d0f4a1c242548af5097a1e0a1bec53b0a3214bc1be8709094a0b921beca7711c60a141be81948bfb146406b82a50a6618442e482610a7614bc3d285fd0e6e050431680a70e611cde2a382788e6312f457a45fd8a32035c15285330c2206742f882630e6216b432c85fd02f62ecc56947318a32035c15285330c221cc439b88f28e63035c13087a50a9209d428c82a50a6618442e4860f04ba14ec28085ad024e1cc225ec42f031e320430a84fb0813087c20484bc8e57122c47484830e551cf605380bf04ba20d431688368e6f232c4da88dc81af2dac06b46079462302c15385f10bb627cc30340d784c6030428c85330c22176c39b80d7054e2664303cb8b0c0e1ce6468890d11e6274448047378796098a2cbc18f057e1b522c0c7db09561f8a065c1ed019511de2098168883b082c40042798f561e943c187a104f21c220f6c1ed0cd60adc20e42ed8e3a1e8417687a488e714ec280871d0f5616043c140ed88e603b407b40cb88ee032c0f680430b2d1cd65f78b9d02fe1faa398c8371066283441a472d91d21cae26088e484e723fc13988b08bfb12942fe4721842e05a238fc4a9094e1fca2fecc3308a626640bd82a7038516d637c85e8855716d439a82ab0e6d1606254885e89f317f4330858109f11b5614189ef089612f427d86d4893313f424c4109878e042214bc3a9052d07661a081d88e2f0d4c548443387da10ca386c53f15f51c2e1d48c188c6314e4318470987da32d2294c21d19550e8629483a08bbb087463c4373885e0dca225c42f0895107620e85dc8387091c0e1859c8e03049c36646fd8d660a0436346f990020a043a1412788a6049a36dc86d04f61cca369c99311591b3e48888e70c5a23da093c34b1916049a366c7ff05021d02365c73f05021ff235ac6b10666284a358c8a904f61cfa356c8b704f61d32020c29d00820b32354c2af0bfd1a9662b88ec8b3f167c47446a192da244a34ec37d17651a6639c83eb1131126610f84991962104a349c88d0d070fb444b46818d061b7a2f4c8dd14a61d0a08ac11511b90b0633585e8855f0b0415784990786326a322c64507e21a02348c1e70ac2065213ec79304fa1e0a347c27711691a364a9883e8d172d3c41a46858d0a22ca344ca8f10851a1613d87488d070ea460f41f38aaa15640f9467d818e27221a7c34f08222bea0dec1bd0f6516ee10b85ba8cbb19741f683f50ef119764ba83f10ed1187630e876b07e61d7230ec3f507ee24ea26cc4d90c391936057866c8c6f0ea41cf88568c4b227c1f887388c4714e42be461f8c3e1db41f889768c3f0fb41fa877c8c3b24f41fb876c8c370b0401f81e68c33196c33689828c0723f41cf88ec8bf717043cc45a58b4a224226fc98509bd17ce50688f48bdf23941d686e88b5f16bc3a445ed8b521c722f4c0cb050a07b42f2c1b305820abc20945e392e2245a2f0ca7707da26a22eec2850a96065406484128bb321b413c87f08ba317443b883f30ec117461fa83f71281173e39983f510e1171e2e387f5094a1fda2e3c4a9096622822e2ca7d17a2246a2e1c1690366002465445c184c21e822c2c00d00d5160e2c283f50b0516fe46883f70e9112563b3849512e516ae2d58bff0f8916f61f483ef132d15062a081f28b730d541ee42738436071408682728b6f203413e88428b6b0fdc1f588848b631e340d945af8502201a2d6c52f05c909fe1fa827e89b30fd41f9875e86cf13641b345ab87ea0fb439245a985021e0a27bc3f507da1dfa026c50f0c520a1405f84f70099169e12e883c8b4b0f9c44c45a3806204e2269c89b09a5167e1cf88f88b331c6425486ca8acb0f0c2b245898f920e7c3e745858f720fdc390458387e61c7a0a2cbb50ac205122c0c45708b212622bec53b0fcd134e0d681ff03e5096e12d84d28acb02dc61c455d919212d43ff455b95362c7c08c8b2a85af0f0416b42a5995a0a922a0cb4d03ed00de01b81048a6f09ac38e415f80f2057a29ac56d007914a62948965074e1bf2294c3ad073e1c22290c80704f222ca13fc27f015e2f6a05dc2af0175142e259885e8a0f2b8c13d82810ff113d600f800d0331074665781d089db) (ReplayFast.packedGroup 6 0x16cc09482a70a2a21ec22a848103fa1e6c0de886d02f6082c0ee410185060402051c04d0a76140405185c70bb20c142b385ad0cb201343f8817f0f35047e08f8177809a21c2051c04d10ee098c026801310d2047c051887105060ea443c81378a76129452d85b302f613540ca80a717b5028e36d828300d202fc2018629014604da08fc86902ee004e02681f9009a004c0f6804d03ea088429d811f0e3e16cc28a804d090621ea08fc04d03ea004c11088690a760a0c0c78a01032a0a9c0538257111e047c443425794020a9c026853b10de21c4253870a844307d4026826310d2086e36d82210bb107b643b83a910e1004e13181f510d207b400941f5809a07d40fcc99b12b907d602681f9009a098c43481f50db614bc10d8256836f031c52d820102f60a9c64882390ac206da12bc53b0a0207dc18383b510de21e43f8886d061e21d210dc28319220eac17241f990ee21bc43c829710e107d6026826310de07d443c41f7894a129c44441f590ee0a5c4388bb110e6303c1d186068323198406382ca82ef098c099c0c7008d036e10981f681af119426d836a809b0134521409f873e0cca04dc34b0865022602d805703f101ae25b809a809b013406b82630a5e1404434813901b601ac13087a50f060b8c2e083f5043605dc145807e80d701ac434804d01ae098c20180bf050a02241de815702660c944a387e9003a2f1a044c0db04c60134434806b0916309c0c8406b81b6098c06b804d10d204e428c825703ea022413087a500d6125c48e406b87f6098c1de85070b8a09742af8559067611342228159082a0c0404f806b001a1fa212ec1cf08a614ec2808a5b0b6605ec16485bb02d102261fd83bd0a1e12dc249856d06822dd4044828f02b2158c20a83010b0a31f212bc86901ae098c05f81f5077a11fa0fac869009a098c06d85c50323035c09c853b0a32095a06dc26301ae0134434800501b60406217818f0202030c05a844b056a11da080c18f097e08dc08084fb182904060c7842f046e116c27d819081b714bc172826310d2035c0268139020215cc06d81cf87ea0f7206dc86904c6013406b80050202097406d8519027215cc19d82ed08a614ec28081cf05920abc16f837f03e90bb6130821b0bf507d622983fb097e001429d865913e605ec1538169063213f410b84f105f62e940fa8407071d0b261a6835f115e1d1413d8200839f12940e740db877a001428784930ada2de45bd828f09d600445d280da839f14042998611039e0e4a157c9070986242a0e7c611069a073a12ec26301ae0134434810102721464130852f0f4a0b2417284a50a7614cc1768610839f1d1434a88ae82730ffc6654101800a100c05f8c130272063c08041398a5e087c5d8851904c20b945d987ab0f4a05ec1d48c3281370ef41fd849306822dd40ac832b06010136026809b09062f9c261825c809b0984026807f098e12043d7404d839e2ef428082af0272035c13188690cfa01345a4853b060a159c130852f06050abe09c826310d2073c0268506839f21a4161809b8136073c09c853b04c614bc2808b1d055e2d2418282610ace0c0e17287a5103a1e8a04dc09b04c604e4157ca8904f301fc26181bc84bb24cc2608928839f073c09c80d707620a9c1318bb10cfa0afc12e427787ee0fa43a2425d84ba32542d3872907ee08020e7c13901ae098c5d8867d04ee073a139ca491085073e12e882c82730abc09c8303039e2ef413c8bf504c6035c09c850706261d1c402853b0a020de4279827286272ef41cd853b0a0209741bc830709c20e2c18980c7199618242b086470bc90c4e5de872910661fac0308313054e0afc100883c86270e6c30480a71072048c17e842d06250c0e1d48572839f0c0c434827901ae001409c853b0a3214045fa81cf04c20b0c65384a508a6080452d830502f605a410b857b06be1e920e7c39b04c614bc06381cf0c120a9c10082e4860709e404d42c987521eaa04dc52f01360b8a13bc277145509e609c827907520abe13087aa84f3098c06b8bb10ae504e629d851902722ef413c8bf50a0e16ca13cc139177a035c29d851904c62ec412bc26104f104e6131813910d2073c12b8bf50a321404299836d0c21095e09c826310d208860c78bb2827314ec28c826310d204e42e28221121a23441f785210b65088628c825717ea141c11042578a3232f461941398a32095c5fa822104ae035c43482630a5e0b9428c85330c2230cc0bd86b5076e04e212bc8690a3216b429986110be21a7413142218a76140429985b30c220c0c3ad421f82ae0cd20e7c0c7039d04e61418501018e1c84157410189760a140b484fb0442087c0fe82b505920082018c3f9078e031c3358157050a04e412b8031020110262b0855f19110df633580c70e2e1264314437389760f4424182bb128e0cec38883290ae20be2162c637109a0e8c428412787f20f1c1be82f103cd035e29d851904c614bc28080d7024e0dcc2048869058a09843d9814105c61e9425183f5073e14cc2d9861106da16a21eec3e70e890b0e0c7842f050628040b482b10586104a162c263078e0fe406381cf14222a4c0f384fd06aa0b1432383dd0471102624583738a5e0b94130837310d2035c28c852f0a0212f42b9840908a6129429d85b508e60d2c13a8cc114a61cea2b9c2610f49)) (q (ReplayFast.packedGroup 6 0x11fe13d870c8477129411d447d95be2362239c4b1109511ae10581de88cb1f5c3de82970f8d116e28683510a5a26445f48cc505a6103222cc7cb0fb20a5c3e04457932211f458944098906102222ac52f18de1c2c62641138226134a226cc7307463132222c7af04ce20fa209c67304ce193a0a1c351076e050a204c0e90916102211bc501046e184429984d1118908de2e48236881314bc1f4ca811466131c2618924808b14bc022436798de0e7c6394179844605e2196c351076e14b419642c385d62912158c2f5020d08de1b383748227226c0d2811281d30b0c07482850392004a074c48301d107f60d38bba81d308dc00984090c0203a40e4848b0abe07f415883e90826180c180839f1496131c47a44138026102407481c90abe07f4158860107d204ac2458a390a0e08dc2808533120a111440a86d0881310242458425188910263118013046e140428384090c0203a40e4848b0abe28e40fe8583067a0ac41ba83e90c2204ac29985890826112e26287ae88271f2c1cf87d0881308dc24587b7082610241d687a488131b0435f84c10d850fa6427860b08120a42074c45908ae180461880b500420fa407444138a0e188c4f8861108261e94529871c884b09ac37584c30dd908de15f8013043a08dc06680bd09f225840fe864708490e961d28826888b174426c84c30c3911063e5817f103110f605c821d0a1e062418483990546167209cc599094604e2217c63f0c7a18ec14b8640885b015c0398c4e871b0e343da4427843a152a209c78309521ec20dec1bd0b01102e24180e6881301ec0d2802087d305cc212807b0359010e0218c0887cf15640d943dd8d8e0e9c40040db80ae01cc06d431780b6015c039807b062d05ae287816a87b7073c19543b58abe2fe21c6c38d12610eae4ac899d05fa26aa010c0b5018600821c5c2130a8102660ab809886b70d6c1c587dc871f05fc52d438d8416203a1c5c4ad0f750df60bf81ec86f706bc5108c9e86db0aa45a8435b89621eea19ec33d0f1e12d43df434f869e0ebc1d186ba869f1f341d386bc868b0f943914237881208da1a0c53d0a7e1fea19ec4af095a1e1219ac01318b10cae3a8827b1175056e1fc815a838b07144d5429d853a0d6a190c44f0bbd0c6e29986110b9217c461986af1316256c4e7897c860714041bb85b3086e135428a830281d327f4074417d8d9a0e7c37c415b82fa31040ad4313825616ca187c4f712f50c0e3ac836911c90c0639688e685db12c41bc42e7917a09ec3a942e1896e0cf415c832085bf0aa45328b6c85971bdc38182970e250b261f98be083ef07dc5b942b596ae0d9455941f7942607dc3424185830a15e2157c3d10ac215641a2415b82b61132155c0cd0441071646081c51045008e01188048517056408341cf94260e7c3694137826e25bc1f5876e80ff073c03f41f5878e031c0fa4279920a16ca13bc3cd0412155c5d742638afe16bc365837b0d990976220843d1895095e25984ab101908861e186a8843f11440f6421b87ee2e7a0fccb61093a2d520fbc37b0d6107d617081b283db140c54e41dd8dc6102c372406580ca0be20edc53d0a7e22fa0e3c1c7095e12b42558812838f071c41084b512ad071e25884b3102d0466329865f0cc611ac32b402b94b229c45208a6714be297408c802a837b129425187dc836f10440e34191832206d40dc8a6c8323298c0e08b4082ef05dc122824115f105de37a8b4a82731c6425786c882671bfc38a870f0cca1bca068c27b069d003600e800d01a102ae0558132826f0fd41f3877482670fd429f827b17b504b62de894907ca2542094cb7517d60f6a080c10111c5000e1fc81e70c4e32341c68002823f232c1d386dc82030e7c47940a384ee23341f5873e80ff0b9c3a0406b8e4a0fac3e9404d8f22111c21340318a2e0e8c2d9402d8d020ebc1d688e08027013443e82790916004c434806b04c600b402680310252173a016c263009a004c03588690062173c131804d002601ac43480310b4a21a40098263181e00b2018c3e30a8a152428083c7018e079c15380310d3227cc2b38047055500c618d803080d7013443c801304c6047c43480a30a76013425284530266080452d82a702f62ecc080813700d604e4096821702ee144c03f41778a02330c2d9412d82d208e42af855901861c440968098827322542618892826f296c0bd82010a02129429d832708a60a0c0b4821710e204dc1af8531052504060998501094a14ec183837f014601340804133823e21a4009804d04c61b6c094c3bd02ae02fc081411f8a5e0b940948869181e028c29d804d094a047c2d98871073e21ca08fcc0f00260134131850104ea047c438887308e62b0a094c04d10f201340fb8869181e028c009853b04c61404094830706fe0402094c6db005b055c05f8bb302f600b4619411f843e1762080c86f103a21c2051c01304c621a40638c3909fa06cc13a852f036e0b92009c04d04c614bc00980a302021a4c0c88af48203004c02682630202047c09981ec823f028c026811f0d0605da08fc1010146004c02682630272031c607871706fa18943228c330932076a080c0a300260134131852f0bc226a41f88b8b0e65028e009804d04c621a4051819103da047c131801310d2028c080804d043612ec29d850110ee1fc425483070e16) (ReplayFast.packedGroup 6 0x1544137400d8002121c297800d04b631cc6268c6f02560d2c1f685330c1e185c2e984cd1502103c218813d0711003600084870a5e0f2c0068bc109de13f41288c73189a04ac14483a30a66183c4c3823d150100360fb806102f614bc0f040018a5e118424880110082001416d8081039230a40bd818d014e0134000801500ba14a4006859d05d603da006c07317ba01f400c842f059a0d1c13582f907360462000c4610a5e12440088041010200140e4818d0312013428782db011200041a281e2800312fc00281c9031206346148449043a143c16d852b0a520034306860b13962eec20382ef05ee0bcc23c824b0002154418c4089800a07240c4818d009a143c0bd82db08c2026c28981e3073630cc099826b08c9013616d852b076619fa020c04106220202020c01108c214bc248852b0102143c10e818d031230a4141804d03a60f5c04480b904a606a43ce8479005e04c427f83490082100c076843d097e0bac18f40418a5e074c1eb8131014e0874287852b08c2010417c832f013614bc0e989f10c2e133430885c9126e0da411b870704d6184c37d409b859609ac22c4089843a143c29585291776028423c802f026213fa026c081043a14bc0088461092214ac1298479043a06340c48c290a56094c017821d083202f45a3850f188a05740268bfb025e0f8432784e4809b09ac382863902ca0f0c0264081980a0046230852f0922004400280ad05b60f0451385d701020d641ab8a1d034e026c05d84bf01120c2c19b8051057a0be205dc1c9052d026e4b48ba308350046008831108c214bc008823b02de12fc05d828700d2096c2978c73189a31bc28b809b0a6502ee12d852f18e6313463788670a2e14cc30885c90176089c502416f897e12441e583ff05722f0418f84fd058e05e40b78bba84cf0b64042423b802201845db829703ef0f2c0608c0b05e204120dec1bd04ce218a008c4610a5e124400881f7047630a40538bb702f61d64152836305cf284c3698a3f05cd08ee15284bf0a5e05ec6398c4d18de145c1a583ed0a6618442e4823b050e01a4219423b8176219c46141f788c214bc248801102f6011c06381e198e6313411d8a32802314bc0bd8353052e2edc2b7875500221284152846103ee230a008c283176e087428784050ac62eec0d481e1071601e45e48bf100210a5e297847d189a0a5c637435386a6031c61443538a5e05ec230847d18e631341a9851707460fbc46185330c2217c42368b7f10cd0dae126811b82362c4a1b1c77b14b62eb449542d38cea190c33c866f047e19da079c0f305a60202116c5c90b4217c4281846914aa08b41b1860481771d6425580bb1085089e3ac8867054a14cc30885c90b6614fc1138231115a22c431688aa81771d3c47c864d11d101be05d806e86a3237c1f288e0846f1f143e487c3046e1ee216cc49105b20be21a2c2ef152d0b1627584e284b7096c13382c484e3007c32a414b8a720de4279810d08fe052c138434189660df2198c72f07ea214a193c50306ea229c113818306810b3e15c800280d701ac1f88344846f103c1984003878a000a030c40900c2234411b840900c21a1211bc40900c208dc19382cf0b7e16b428089210a720dd430888f3146e320c08084010dcd0c9e1938237096a01842048311100d0c9e20480610b590b963d6826b0dcd0b3e20480610a5e08dc10382e4846f10240308115979a20f2030c06104ea004c0e4886700c1027e28b809e80c3004c0308115033e10045a48115002601840cf84010c02029c11b82939196236c51f88c8846f04541038012833f30943d1411580c22b7a007c00f13e101860308bf500c2004c08a819f039210041418207054a12c411b8a370882230a0cfc29300c212c42978539033e0b3c58a803118e50b3e41d8031106d067e28084b10a720dd42fc8013146e0e6c08a832706a226442f582cf080e163c144824d033e11d44e58444864f14e403084b118de0aa422a411580c212c40098c05043a072462285530ac214e451b84b10a020c142b3839b005a0c9c1a7826b022a1b92193c35113d2073422789f886430e8c370411580621b82030c0a300260184190811508020a4a190c061002612c4149820711da180c11b42938a5e2a0208acc4500c3004c1498115080201841fb80f18a6e1aca030c01309620a4c10e81c90aa6045429c8501060a159c190837909c228dc1cd840105060f74030826b0ca205fc37086d70d660a9c0ef80d1183a000c48340618e3a1adc03080f086430ec419089e8822b2d240098293040e14e42588501060a172c2b38601014e0724141811506d60c9c239c7ff1942239a1b5c7b1103a1e921adc53909621404182856706b61ffc3d28a2511c9081e3058979040e213a193c2a906d50a4e05184730a7212c4009852f0a02316c14980ad18e60c9c133871d0f4203443d443278a721ca441680d110710a4e2978c5b0962004c51b839b0a261404222826d0a720c142b3832707f211444d086af054e07341a4829304561ca4416883901a220da239c4b100262d2451b85390a5e140462d836718de0db422280df08720a44657435b8a7212c428083050b960db42f9435386a6099c1ad40f58a72087a078c0f501e2048a11bc2a9046d0d4e239835288bb0eb451b435390ca12b4424417988ba05e2031c35300c5))) (q (q (ReplayFast.packedGroup 6 0x19636386e50d6e1bf437583f1071d014e281805304d61e0c28587aa80a7140c363850b0dc900b6029852d006600dc622821d000211845a3854b042a029c01f80e7049e0a2401689f10c5618440ee85c904d6018e3d2865b0f51014e0198c450a720004281806913e2184430b84cd00a603c403184b310be30fc3d54063900220141d286c680a700cc01b8c4500d227c430885c90a2608745a3854b042a05ec0538c330d9d00f62598bec806f3014019c03d040e000401e806500c624140198b6900fe01145ec84b303da114401b403380c600f41de8157064a041c081803300a603cc0424037806e1112031c001007a0194637852f189a0fb41d4804517b212cc031408797be0d42032c26d065900f60328295176e000401e80870a8a12cc3ff880110221c9c1a5839f10061fe42998411185d021e032803d052a2edc0008503009a180c0be853900f201fc183837f08e60e7c4008ca111ed01e63d2839f0f4d013600085330c2201e403f804c80f31e942f6871d0f6e14e45294049852a2edc10e8001054a14cc308860f0b92261c03c854509661ffc4028801102218b42078049014e179c11c814d08bd01e62998611000201e43ac804d809a140c0bf87f90d2a1c9a03cc5ed0b5601d62d98a370af9019601e8c7306ce000428b852f008a0222031cad31185012611e8289049900f601e8001009201d41e5804705c20ae40318571180e121c03240758a5e1184248803d07960acc11181fc80cb01e419f806480932e2c01e404588c21cd201ec001007a01145db8b4900c205ec03a8049009a05f4301853903da1144243835b11a501265a4806102f601d4281804902fa180c29c8b9f0b3e019c1cf82a91195019e3a087ff119230840ef404d8a0e230a024c06102f6118413188c2808b00f42978c7308fa027c637403d800211842868045078e0fe401e821d0802031c0fa80091872079c2ac855309de039412782910106107c161403d808a1184000803d0092065c030404987f2055c06085a3021100f60228001007a013403040458002011410e80cb052a1004063817b0a0e06cc2b089050ef601d42d98c37173d01160008461032e0124000804480930124243812b04ea0004297844d00ea14cc30888cf064d012602482750a5e000423081c700ce018460582a7189a31cc23e83a307de145c26b4067800201362308196809300042308197008b018460589cd02aa0d545e3401988c21242008caa70031001625f8005048e0044089811a802300142fa824d0446134a006c0050782012400c831d02be16341ef81fa80030044297800108c20034022852d0506072410e8491097215b41a1804d04a5014610e89fd04a100360068045802214ac10e859b17750036008800d188a14e414181c9031205ec614821d0a5e00042308491097215b4043834305560134028804504a613ac1dc4051843a0ff41628252809b222c2674045833e12c4053807f05ce14bc18981ed08a20e82008cc05001b0034103800d000211842098011006f0ef406f82db09ce287421c8a27034e10540f1808500a20a2a008c52f00220ef4002852d092200642b68a8900c201240338b7b02b203cc16b8084801b00dc243800d050607240c4804500f627f40d6824c808b0004006803707a20a0c0e48bb718520e5c02282ad025101160bd80c7014e01145c981cf1692296a022c12b0aea0c6c61985450082239a01bc00d0a5e1184248803713fa03aa01bc00108c214bc1e88491001a30a41cb82d5006e12fc1fd833b055a0be418c808f08860a8a01bc00d05060724614817b018e029c5db804d006e144c0228c3306661d5c51f8942806f174401b85cd06fe1964497404d920a180c2308955008a0e7c3ab804d128a130c4a1404d8552073c5cf404591ce130c474400d801a0d9c026848718e600341b38c6f0696145c29784610a660ccc308847d033a026c0de8a33008a114c63081c2808b14bc54085390a6618442818461037a28cc22984c318661814139822b0662011204dc52f18e6145c006836702f602266198a3280cf019c15e8148809b0004297846109222a24519886700fe1294022400d88260004230800d090e14bc02681f702de0182026c3f9078e09c430d8565081a07f2006c0010a5e1184248853500060b3c540806110ce0a9c23e853902f612c40518b9e80030004243800d009a14b4141821d02d2182c040cbcb04a501360068283043a05a40bd852f009a02040e98c450a2630cc614852f03a631144f886110b92029c3674087850608740b4818900f60a44126825108f606b2040c001090e00340268c4500d227c4308854f050608740b4817b0a2630cc5a380f11852029c000808105c2017c3b983910d5a048a040cc4500d227c430885f1168e03c410e816902f6140c0cf84b107ee1a5435788b480d30d3c13583210dc901360068283043a05a4000804d090e2cca026c001090e003461480c7050608740b4817b014e04ac1528533186618442e486ce8083196c33688ee806f1864476400d8a5e316c000841308c200340088297090e104c00884b907820064002852f189a31bc54083ed0752144c01b80690532091c4ee836a806f0f04024814d063a179c2038291010d00661388969085210345e58b1280230edc4c8801108ae0b74111840d028602dc01b401188b6) (ReplayFast.packedGroup 6 0x16293894d0009004610e80bd050602240c481c8800b0044043800480230014008809918520a0c0e4803f03120f0c5a389f517e900460028087002200143bd80c1008e233a008c09f000a00442b48053022e021a029c00507ca013602687a8802300141f6801111d223b4262848911c90046002801107e20f941f780f901821224023894f025a13144a5401189120042026c83904ca1b8a008c6d9015600141f680990a4e00445d785550ab2037c1f1846100de094c08981670c36066a008c00507da0f2406f40058132001429380cc801b08740408152800b123c2448005122e268c48740058a4e028c1ea8baf0aaa12242478099009a014c49485270132028c1ea848f09122ebc2aa804d00a620fc29c85270132028c1ea848f09122ebc2aa804d00a60d742308925095601940068011000a234c34780d7855200b2032c4ab0a7223d41a5839d081e09fc07c868f0a0600b41648255054e28bc469405381e6114406780ed03020d742308539098a014c47c800d0022001446b868900c9014e28d853908a20d2c1ce840f00a6151c11685d50c5e0e240a3823c80a7146c29c845103da08a4029404d8146122406b804d107e028c06b804d091e03ce38d8846809b149c1ea8baf0a9a1224247804d08b60c0206fc4c511c901360c0852707aa2ebc2ab8489091e037c49488e5124a14e4255868f009a2e7a06fc48f01e6037c47484c511d903ce47e84c511f1037e228848f01be03b649984ab14160dfc51688bc81bf123c29c84c501da09cc117822901be2e62076c4510302123c0f684b111ae22e402389f50432029c06fc3490275035e24487af091e1ecc26287b68147149c0518099019b0a0c0e48189043a122404440a3891e1b6406680ab098a122405140cd8f260334247846109d202ac244853904ca06043748451143207b2066c489091e1b6422580ab8f6e314c42340a38dd2099441f40998132123c24480ab01462edc05b861f061e131432e40a38156123c24480a30bc61a8426288e507da243a051c0990a4e123c24483d5175e153405580cd014611840cb821108b6033c06b820b166e037c48b84c5121d037e211842b16722e4459a40d792260fbc1f888d717161d3a067c7b7014b112c3d940a388c202941f280a28157149c04c83d5175e1564244848f08c2033c06b8045043a2704129404581be011423081970966084405580f30a72285c07687b681e712cc5cf81ed08a220fc49287af006e082c1b28b3681af123c24480cc819f149c04c83d5175e155c24782110912118405b819704ae033c02280d701bf16dc60684c50d19035e06b80df0a72285c076c20b1265037e0f6803d08a220fa06bc7930f6e14e401e40cf891e02dc24480ca819b30ec40640cb95a60114408853908c2207c10f8808816f087408b80c707cd02ae34588ed01ea2392051c4ed0f0e05fc3f64099813202dc244848f0156028a05ec21d017a0234064c2390177094c5e5825081570874293846101562ebc2ac80bd0b8502ae293848f08c208741cd83bf017a170c13a875908c2207c05d80c911ca23d43a588b5069602aa064c4510d5e07b42fb853f086e22ac45689e10e7502f610e8427042a032405e40bb815a1bb2051c489013e1b6405180bb015902de29384610792123c5d78559091202dc10e8bb50392033405ec0e704a502de36c80ad016e02ee13280b985a220fa05bc44b0f6d01be27e8223044a126c104806f019d02b637484c50de1028e13e87830f6e1adc3c987a5096614e40c340a196ee1faa04fc7ab10760994372409b8d660994394409982f602642138044813305ec2938045043a07243008559175e0f24244808d997202261288c7704a50216293850903a20932032c50307e60db2024c93f013204da016c503173e0c1411885670b96035a000c4610a5e00040168017000e0054024819900ca316c10e85930c0101962308001005a001c00b819900ca08740e4854b0abe1584555806080cb3014024c02d000e005c000846103320124209805d00ae2edc0e480610abe277a024c461000200b40038017033201ec20984010522182c02440538a06165201ec183007a013661a8032806f060c019c503178900b60008033188a014c078803704d61e0c2f684b3005a1e941fa845c805b0004029803704d617b401980f1005a01341d882a70f5202143d8404d800200dc13587830966014c2f6803301e2311428985390f4e0e9c2d983eb0f5100de019803700a603c40168c450a72000428186c70d6e1bf4259817f009a019436f83f50dae28dc5cf81ed06be13740a586e280cb0ec4153808d173d013600086c7096603c462285130a5e019424f804c80cb1b1c35b817f09661bf429c821d08c20fe4044839b00ca186c073825309de17fc5e082a70436047a044c6c70966144c29c808d0b6502161f5820080cb072403085590676056a029c02d006600dc622821d000211845a3854b042a05ec27a80a7007e0c24073816d00a614b4127828900ca09ac3d287a9075a003a032c3fd188a1b7c371834d001e0e6c032862f1772101c10286ed192613142f74065850a3114289850307261baa029c0010a5e127c12989f10a5618442f8805304d61e943d387af08a2119a029c6c70d6e2894374402d8066311429c8001005a03c4029861113e2019413583af0f55)) (q (ReplayFast.packedGroup 6 0x465db80c7014e0f440224009800a003c00380c7014e2edc001821d001a01145dd8005016a000c0618447018e2edc295821d0a1e00040d389c101ce00842af8553055e036414e82a30396301c38880610079001e0028003043a2eec002800f176e00340038011043a06cc2a98c2904720024001852b0a1e06a401780e5055e0f4419c82668023000461481db0d0a125448f84df103e00fa003c005001e30a410e8239000606cc2b08006801f0004021800d8912000e0028003176e00342458010801b00340028003176e109c10e80bb0a4e2d1c24f8427176e087410a80bb0a222d1c29986110b923114053842500c500360028003176e004424580050006109c10e80bb0a4e02a2001c0030916000c0028037002a003c0bd8047006200345a4812b0a02029c01186030a7201e4149859f00ce0e7c400846b0e85008e5a4804f0a6618442e48040801b003400280310256000c0078037008e01c400a82350326062c0638221033e03c462280690ade0fdc01184a1084a0132011c0c700d2311410e8089058a0dc4011404f96921b342ae8a3711d901362f68074804710640ae853901e20fdc28380d90626156c25a8022808f005400280370006029c006800f009e00c4095804706e60a9429986110b920132023c12b057612ec11a8193014e0874046809d0916311402389470e220cec194828d05f20e6c299807f0c22172402088e5098a23a2023c0f107ae074c0ae856f0a660b1430883e30b9210640208707008e0a342ad403180060034018404f800612ec00a8005006e08d40c9818b001a087411083ff0112122c2b782c4809b141c48287590606010447384a90ffd011e0ae80e30eb21b7c33686e0806f0014006800301d200c624580a8802b00140068003001e087411c850702f6062c0c98031006e0054026848b008e140414a8b49009e205413c86030b3e14e4033839f10021d0c23588ca809f0a54311833d00f216ca023c17b008d01360078372806f000c006848b006d011e407899f071a2364475850503be1d4201bc0a9188a10940524031800a000c018821d0472062c01b8032807f0a542d94031800a08740018239032600340078031007e14440e983d709160844026824d05122f245ee819101c2011a026c507005e038448281390eb216cc377404797f61b1435c86bd0c661aea018c21d0472064c0c582bf0289003e141818f039100362468003800a00040068003006230a4053891f0202248400788e2808b000424a891f124223cc51f88e28063000400685af0006076c48f829502021d2447183f50b8a16ca001c045000a0034008821d0802031c0d98c290abe15640188003187225ac1a1810e806300040ed8685123e1d2448688f307e217140184045892200360028527008a0a0c00681c8808b004405b852707aa2ebc2a68559176a072406184f5172a05aa008c0010022010e172891e802308742878527002200fc04480bb04a607240b985590aa60dbc27f403f843a032201ec781118226741d581c5021a2c62002c005091600142418005091a0fa201ac035073100de18e81ad0ccd00ce0d180fe800b0004002811516e100160008115000900b629c8031074613243094005800a00042448019923a24642628920802b0fe41e3856507860adc0e6400f801e2402002c001123d000e0b3856d035a07fc1da40018006121c0028001125a24d42638926800f010c00c4003800e000c10e8015177606a4148401981ce2eea00ac00301d6001e0028018800700040028845000a000401f8003002a2a045448931098628ca001c015007e0004002875114a22a0429c800311d60fd4003847d07f600cc4988c43029a00b42528a32805b0fd40578503005a0de415384e1009900ce1fa80af0a72001400084ab168600ca001c037000200143a88a51150214e401f8503007a24c400182cf054e11f425883f7090e2e7c4d081810fc100f601f83f9002a0f4400080050ea2294429c8503095600f423e83f7008a00cc61a8ba0808b00140008b42807b0fe41e882b903de2f0419d80b112121f541a482fb07d606da01bc001000a00fc00a804507a2203c259875114a22a0429c803709662a0429c83f9059e011c01e404d8246017c0ec404787ee11f2022c001000a203c42d8751150214e401f80150a060e340ef847d07f60f440028001101e12cc3a88a51008a00de47580af07ea00da022c4b3000a000404b803c807f00140008845000a31340008a8b14661ed40c08a0714b500560028c5a800f12c406b40058a4e001400b807b002a08740038485035a094a003c015000e00142938461061a087403d805b0a4e15542ac89fd01b627041274015891e0014003801508c22a9c6438317007e021c2448045019500fe1ea8006802b11840028aa7000e321c03d80730a060f3408b85570ab215a450d832d026a084c12b86690d0e00543bd837708de0b4c0c08a5b0d3500562308aa70c960c8c035803c800f0014003852700a1001e293894d007e11840028aa700e6001c5ee8057002a016402380d502c210b404d804f037e0e1a023c03f000a01f4230804d00a6188420d804680a70014026803f08c201cc0038bdd00fa01ec02e8059082e161c023848505220212023caa700f601cc02e805700b60c5c36c8213014219ec4d8820b13760f6459c403f8c9e) (q (ReplayFast.packedGroup 6 0x23d2006c009000e001408282f1006600a400e817700820844026800d001e06d41228ae6801f084459f8aaf168a0d94010400d808200741208243008a082c56a4009800e00cc020801d0002275c278852303ca00241208c9d008a131402e40098082001c01989d709e20794108801d000a0414174817507760bc4014817700120ad400888dc801301040da800d070a2b5a003c0050066006400e8797008200040478025005a08440048283024a008c05f858d13ae15ac0038523188e01b4027800f087e29cc2bb84350086015431a82fd07b2236c628811c800b00cc00c82f7005a001407d83cf19910016020801905ee00b41088283000a00740128033032a003c12e83d5183500de0208030806700740208261006324c449a84c31259006600c8023804600be24480368033010400e82610032123424180a8803300cc053801d04c2006401880c711d600ec083817705d200ba01dc01d04c224d400083d10782245401e8a7f0a8500be00e8261003200cc01880c701861a8c05a80410922111c649801d02ea014c130875111d60fd448f8503008224c449a851f095600f41c28383005e09041ed8590805f2b5c09f8ac4803301042448019003a0f5408382e902ea05dc029848900a200cc0538041007200ec4218933124a1a7c014853908a223a41fa802f11f2016402b803f101900be1c0839d005e244c4ea88d6807700741ea810705d205d40bb84890066029c02d803b0d4e24a401481a108a223b402e805700b223f41c0839d005e245c4ea88da80bb010400e82111022082c56a8243167d016e24484c3009d016629283570729014e020803900a6122401b8033017e02e442140378082007412f8001015a00da029c023006202fc019402d803a00b4122824300a5015e02b828308ee062421040578506063442e405394c2070459f405180820482027c04117a501364028cbf10190126020801d04c200e44228843108e1224023c4c5107d0106023801d04c2123c011804d009201044754049818e049a020c01d04c2123c0268023008209a445d800114fe2a243a880930085010600e8261091e008c0268a89065622ec023800114fe1d442b683d1126a14e4245891f0cfa23ac0218049021a024c2c5840709e62dd402088d8809b122c00e8261091e247c2818047126a147c29c80230002245402688eb009e0a1405f8bb30c52034c0bd821714fe121c493837b03421144557805111f60f045a5836506c229aa028c34b081e18c2027c48f003a09843a888bb091e00741308915126a053c021404d803a098449a82c11176010c0a78750808f00741308039091e211200ec04700260072025c283042100a61e68029018e13bc27885b0807300e412c80478002220c244887b0002123c262887e8087000443a890b04c224242478489120e1314481403f850200fa020c50305d900fe2288340806f1bb412f887e805b00b40da81b9149d00b652681c115a9009e2628041005a1224013402d9232140c25580371205009e13d802d0082103c01f862f018a010c28184ab006e009a021c001114500fe13d802d07e214e42ed803f047e2672020c48d090609ec4d6802d87e2103c016403f8a060a7a009c001002500f6000814080770004324403980022d9201bc53d01a100be1f982de80570f4c1588b6680530f3401b40278002227200ec0011101006e00d801d0912333a00ec01b008e00ac101801d004e05446368783050607cc6234027803a006c023802b040619c40138c6d0f0607cc5d785230896123c3ef40278056054200ec041003700ac1018af500460a3c06e815100360c540b38a21005e01ec2388a71004e0a0c0c6842100261f9400e81f908760a845ae802916bd009e0158203051e054400d80ef16b628845aa878303ae2a6401d840a803700ac1018af5051e054401180dd16ca2ecc02882e3007229c4013824903fe002c00b801b003e05c423b828303d62eac01e88c6804f009c5aa816316b631b40c2804a80732bd40118bb30056080c1478151007e31b402181ab00ee1e0c14181f1021600e40ca40438646002c00f847705061e0a01fc24903fe02440058017003e083c14184768057080c01f8af5051e010c077824903fe014400580170036007c0b881bf08ee0a0c0f5820f175600f4048802a808700fc147804f009a06ec028803f051e00bc0218a7080a3010c59d404d851e0132027c03f051e0704026cb5b0087004c53f403f808e00fc0214047944607fc291848501162ebc10885550ab22efa021c0430912123c60880470376333c5ad824315dd011e0178b370912333c59d82f5091e2cf426580b2808b08cc499404394da06ec0208a5e807f07040df803f166e01062448a20807f1224511403d8a96044201bc0c7000609da01ac001051d000e27e84ef000606ca018c00115e9008e0008334802b0054363402191d2082c3ff401584161bb2008c20d15cd003e0f48210801b107447c400981062762003c56b0771001604a8212800715645d740018006000400284830d2d0016001807d00f601cc4fd89fd0499000e00180051312000c00285dd0c16213c0d282908007001c2438002800f000c2418005000608745dd8005001e2edc00380c7014e003402280b5000600241cb801f05060724295821d0a1e06a4017801105aa0ce417c829b0069) (ReplayFast.packedGroup 4 0x3000a000424480ce800b123c001c00100261ed2000c01d04c200dc001800100920014244837a800b000400180490a1e010400e82610aa6001427e84f1000e118a002c003000200140d7801d04c20104003c4890061001602482830002000c1018005003a09840b38239000e090c53f8a0903aa01241418285000600046038077091206c2003c00302ce002c0248283050a00041478005008200741308009000e270c6038077036212241c68cba800f01240008003051e059c0048283000e0a142ac8041003a09844078811101a1fe439389a51002009c40289d708f6248c263880a801701241418007018e0a142b0800100060a3c002820300820074130808f01fa15c400d800b03aa090c4e180088017203c406802b1945002600280010006080c5a981bb1659001e000800304060a3c0028041003a097c17f86c7002a2cc45a981bf138a0a3453440058092000c020800101de09240058017003e012c23b4003806a007413080390006211424480390006211c02080471085000e019802f000e0074002817700660004014810505e2000c12082430d4a2a7c1b28ad8800700740038005020a003417481750066000c0f284f1072a122400482f1005205dc0078ad7155e2d141c2836511b9003e00e81a1048a24a4472890f0a3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18978 : (runProg 6 (evenMask 217) (s18978,get4 s18978 0) p18978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h3 h15 h28 h32 h55 h64 h75 h84 h93 h96 h100 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s18978 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5238 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1163 71),Z6248,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2393 126),Z3830⟩,⟨⟨(R u71 Z329 71),(R (R Z5441 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1520 62),(R Z6909 u75 75),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u116 Z2693 116),Z4344⟩,⟨⟨(R Z594 u75 75),(R (R (R Z5626 u32 32) u96 96) u109 109),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨Z1898,(R Z7273 u75 75),Z1898,Z1898⟩,(R u62 (R u57 Z2966 57) 62),Z4866⟩,⟨⟨Z879,Z5786,Z879,Z879⟩,Z2191,Z3413,Z5045⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5300,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1271 121),Z6432,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2454,Z3875⟩,⟨⟨(R u65 Z422 65),(R Z5495 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),(R Z7042 u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2772,(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z677,(R (R (R Z5642 u32 32) u96 96) u127 127),Z677,Z677⟩,⟨Z1976,Z7430,Z1976,Z1976⟩,(R u57 Z3032 57),(R Z4911 u84 84)⟩,⟨⟨Z926,(R (R (R Z5834 u109 109) u117 117) u127 127),Z926,Z926⟩,Z2246,Z3564,(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1346 28),Z6727,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2499,Z4028⟩,⟨⟨Z479,(R Z5575 u93 93),Z479,Z479⟩,⟨(R u100 Z1753 100),(R Z7184 u75 75),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u55 Z2826 55),(R (R Z4764 u84 84) u117 117)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R Z5716 u127 127),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z2070,Z7584,Z2070,Z2070⟩,(R u62 Z3183 62),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R u28 Z987 28),Z5980,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u100 Z2277 100),Z3691,(R (R Z5147 u84 84) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5399 u117 117),Z267,Z267⟩,⟨(R u28 Z1403 28),Z6809,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2560,(R Z4170 u84 84)⟩,⟨⟨(R u28 Z549 28),(R (R Z5610 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1845 100),(R Z7224 u75 75),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z2948 57),(R (R Z4829 u32 32) u96 96)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5754,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z2140,Z7783,Z2140,Z2140⟩,(R u126 Z3209 126),(R Z5011 u127 127)⟩,⟨⟨Z1103,(R Z6172 u75 75),Z1103,Z1103⟩,Z2320,Z3741,(R Z5185 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5242 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z6272,Z1182,Z1182⟩,Z2402,Z3839⟩,⟨⟨(R u71 Z362 71),Z5458,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1553,Z6920,Z1553,Z1553⟩,(R u116 (R u100 Z2700 100) 116),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z598 u92 92),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1924,(R Z7287 u75 75),Z1924,Z1924⟩,(R u126 (R u121 Z2992 121) 126),Z4871⟩,⟨⟨Z895,Z5800,Z895,Z895⟩,Z2212,Z3454,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5311 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1289 28),Z6472,(R u28 Z1289 28),(R u28 Z1289 28)⟩,Z2463,Z3879⟩,⟨⟨Z452,(R (R (R Z5510 u32 32) u93 93) u96 96),Z452,Z452⟩,⟨Z1729,Z7064,Z1729,Z1729⟩,(R u62 Z2781 62),Z4602⟩,⟨⟨Z683,(R (R (R Z5646 u32 32) u96 96) u127 127),Z683,Z683⟩,⟨(R u71 Z2016 71),Z7475,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3058 121),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z961,(R Z5857 u117 117),Z961,Z961⟩,Z2254,Z3589,(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5367,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,Z6744,Z1358,Z1358⟩,Z2503,(R Z4124 u84 84)⟩,⟨⟨Z483,(R (R Z5598 u32 32) u96 96),Z483,Z483⟩,⟨Z1757,(R Z7193 u75 75),Z1757,Z1757⟩,(R u55 Z2881 55),(R Z4780 u117 117)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5727 u109 109),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z2083,Z7599,Z2083,Z2083⟩,(R u62 Z3193 62),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z6016,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,(R u100 Z2282 100),Z3708,(R Z5154 u84 84)⟩⟩,⟨⟨⟨Z293,(R Z5413 u117 117),Z293,Z293⟩,⟨(R u28 Z1410 28),Z6830,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2584 u52 52),Z4192⟩,⟨⟨(R u28 Z556 28),(R (R Z5614 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z7240 u75 75),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u121 Z2953 121),(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),Z5759,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2159,Z7827,Z2159,Z2159⟩,(R u126 Z3301 126),Z5016⟩,⟨⟨Z1115,(R Z6188 u75 75),Z1115,Z1115⟩,(R u62 Z2356 62),Z3762,(R (R Z5191 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6316,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,Z2413,Z3859⟩,⟨⟨(R u71 Z366 71),Z5467,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),Z6950,(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,(R u116 (R Z2714 u84 84) 116),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5634 u32 32) u96 96) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1937,Z7304,Z1937,Z1937⟩,Z3018,Z4887⟩,⟨⟨Z909,(R Z5810 u127 127),Z909,Z909⟩,(R Z2237 u75 75),Z3489,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5332 u93 93) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z1302 28),Z6584,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2477 u64 64),Z3883⟩,⟨⟨Z461,(R (R (R Z5514 u32 32) u93 93) u96 96),Z461,Z461⟩,⟨(R u100 Z1741 100),Z7114,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u62 Z2789 62),(R Z4737 u93 93)⟩,⟨⟨Z700,(R (R Z5650 u32 32) u96 96),Z700,Z700⟩,⟨Z2044,Z7513,Z2044,Z2044⟩,(R u28 Z3081 28),Z4950⟩,⟨⟨(R Z968 u84 84),(R Z5867 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2269,Z3596,(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5375,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z6759 u75 75),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,(R u57 Z2509 57),(R Z4146 u84 84)⟩,⟨⟨Z488,(R (R Z5602 u32 32) u96 96),Z488,Z488⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),(R Z7203 u75 75),(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,(R u57 Z2938 57),(R Z4795 u117 117)⟩,⟨⟨Z771,Z5733,Z771,Z771⟩,⟨(R u121 Z2112 121),Z7627,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3198 126),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z6048,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u100 Z2286 100),Z3715,(R (R Z5164 u84 84) u127 127)⟩⟩,⟨⟨⟨Z298,(R (R Z5433 u32 32) u96 96),Z298,Z298⟩,⟨Z1470,Z6852,Z1470,Z1470⟩,Z2613,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u28 Z562 28),(R (R Z5618 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z7245 u75 75),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z2957 121),(R (R (R Z4837 u32 32) u96 96) u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R Z5767 u109 109) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2175,Z3318,(R Z5020 u127 127)⟩,⟨⟨Z1123,(R Z6208 u75 75),Z1123,Z1123⟩,(R u62 Z2364 62),Z3776,(R (R Z5209 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5276 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),Z6404,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3866⟩,⟨⟨(R u71 Z370 71),(R Z5482 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1689 65),Z7005,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2726,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z654,(R (R Z5638 u32 32) u96 96),Z654,Z654⟩,⟨Z1971,Z7337,Z1971,Z1971⟩,(R u57 Z3022 57),(R Z4898 u117 117)⟩,⟨⟨(R Z913 u84 84),(R (R Z5819 u109 109) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2241 u75 75),Z3521,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1337 u92 92),Z6660,(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2489,(R (R Z4000 u32 32) u96 96)⟩,⟨⟨Z472,(R (R (R Z5518 u32 32) u93 93) u96 96),Z472,Z472⟩,⟨(R u100 Z1749 100),(R Z7173 u75 75),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u126 Z2813 126),(R Z4758 u84 84)⟩,⟨⟨Z704,Z5710,Z704,Z704⟩,⟨(R u100 Z2061 100),Z7519,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u62 (R u57 Z3125 57) 62),Z4960⟩,⟨⟨(R u28 Z978 28),(R Z5872 u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u100 Z2273 100),Z3642,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5386 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z1396 28),Z6775,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u121 Z2542 121),(R Z4154 u84 84)⟩,⟨⟨Z492,(R (R Z5606 u32 32) u96 96),Z492,Z492⟩,⟨(R u100 Z1797 100),(R Z7219 u75 75),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u57 Z2943 57),(R Z4816 u93 93)⟩,⟨⟨Z802,Z5741,Z802,Z802⟩,⟨(R u121 Z2125 121),Z7698,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3203 126),Z5005⟩,⟨⟨Z1082,(R Z6104 u75 75),Z1082,Z1082⟩,Z2310,Z3733,(R (R Z5177 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5437 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1509 62),Z6897,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u116 Z2643 116),Z4288⟩,⟨⟨Z583,(R (R Z5622 u32 32) u96 96),Z583,Z583⟩,⟨(R u100 Z1866 100),(R Z7261 u75 75),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2961 121),Z4859⟩,⟨⟨Z859,Z5772,Z859,Z859⟩,Z2186,Z3352,Z5037⟩,⟨⟨Z1127,(R Z6224 u75 75),Z1127,Z1127⟩,(R u126 Z2386 126),Z3786,(R (R (R Z5222 u32 32) u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1167 71),Z6252,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2394 126),Z3833⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1544 126),(R Z6911 u75 75),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u116 (R u100 Z2695 100) 116),(R (R (R Z4370 u32 32) u93 93) u96 96)⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R (R Z5627 u32 32) u96 96) u109 109),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R Z1920 u117 117),(R Z7278 u75 75),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4867 u127 127)⟩,⟨⟨Z882,(R (R Z5795 u109 109) u127 127),Z882,Z882⟩,Z2194,Z3422,(R (R (R Z5060 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5301,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1276 121),Z6452,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2455,Z3876⟩,⟨⟨(R u65 Z430 65),Z5497,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1703 65),(R Z7048 u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2774 62),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z678,(R (R (R Z5643 u32 32) u96 96) u117 117),Z678,Z678⟩,⟨(R u71 Z2007 71),Z7456,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3046 121),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5847 u117 117),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,Z2248,Z3566,(R (R (R Z5116 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5349 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1347 28),(R Z6731 u75 75),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2500,Z4060⟩,⟨⟨Z480,(R (R Z5577 u93 93) u117 117),Z480,Z480⟩,⟨(R u100 Z1754 100),(R Z7185 u75 75),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u55 Z2827 55),(R Z4765 u84 84)⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z5721 u117 117),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u100 Z2073 100),Z7585,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u62 Z3190 62),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z1023,Z5984,Z1023,Z1023⟩,Z2278,Z3692,(R Z5148 u84 84)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5404 u117 117),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u28 Z1404 28),Z6814,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2567,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u28 Z552 28),(R (R Z5611 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z7227 u75 75),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u121 Z2949 121),(R (R (R Z4830 u32 32) u96 96) u109 109)⟩,⟨⟨(R u1 Z817 1),Z5755,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2145,Z7787,Z2145,Z2145⟩,(R u126 Z3210 126),(R Z5013 u109 109)⟩,⟨⟨Z1105,(R Z6176 u75 75),Z1105,Z1105⟩,Z2348,Z3756,(R (R Z5187 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1195,Z6276,Z1195,Z1195⟩,Z2404,Z3841⟩,⟨⟨(R u71 Z363 71),Z5459,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1566,Z6928,Z1566,Z1566⟩,(R u116 (R u100 Z2704 100) 116),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z599,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z599,Z599⟩,⟨Z1925,Z7293,Z1925,Z1925⟩,(R u126 (R u121 Z2996 121) 126),Z4874⟩,⟨⟨Z899,(R Z5807 u117 117),Z899,Z899⟩,Z2220,Z3456,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5314 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1290 28),Z6500,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2465,Z3880⟩,⟨⟨Z453,(R (R (R Z5511 u32 32) u93 93) u96 96),Z453,Z453⟩,⟨(R Z1736 u36 36),Z7068,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u62 Z2783 62),Z4610⟩,⟨⟨Z689,(R (R (R Z5647 u32 32) u96 96) u117 117),Z689,Z689⟩,⟨(R u71 Z2018 71),Z7483,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3059 121),(R Z4944 u109 109)⟩,⟨⟨(R Z964 u84 84),(R Z5858 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2255,Z3591,(R (R (R Z5120 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z5370,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨Z1378,(R Z6749 u75 75),Z1378,Z1378⟩,Z2505,(R Z4128 u84 84)⟩,⟨⟨Z485,(R (R Z5599 u32 32) u96 96),Z485,Z485⟩,⟨Z1758,(R Z7197 u75 75),Z1758,Z1758⟩,(R u55 Z2888 55),Z4781⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5729 u109 109),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u57 Z2086 57),Z7601,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u62 Z3194 62) u64 64),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R Z1072 u117 117),Z6020,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u100 Z2283 100),Z3710,(R (R Z5156 u84 84) u127 127)⟩⟩,⟨⟨⟨Z294,(R (R Z5414 u117 117) u127 127),Z294,Z294⟩,⟨(R u28 Z1414 28),Z6832,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2585,(R Z4200 u93 93)⟩,⟨⟨(R u28 Z558 28),(R (R Z5615 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z7241 u75 75),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u121 Z2954 121),(R (R (R Z4834 u32 32) u96 96) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5761 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2161,(R u126 Z3302 126),(R Z5017 u117 117)⟩,⟨⟨Z1116,(R Z6192 u75 75),Z1116,Z1116⟩,(R u62 Z2358 62),Z3763,(R (R Z5195 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5262,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6328,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u15 Z2417 15),Z3860⟩,⟨⟨(R u71 Z367 71),Z5470,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6953,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u55 Z2722 55),(R (R (R Z4440 u32 32) u96 96) u109 109)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z5635 u32 32) u96 96),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1948,Z7308,Z1948,Z1948⟩,(R u57 Z3019 57),(R Z4888 u127 127)⟩,⟨⟨Z910,(R (R Z5813 u117 117) u127 127),Z910,Z910⟩,(R Z2238 u75 75),Z3491,(R (R (R Z5075 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5341 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1313,Z6592,Z1313,Z1313⟩,(R Z2480 u64 64),Z3885⟩,⟨⟨Z462,(R (R (R Z5515 u32 32) u93 93) u96 96),Z462,Z462⟩,⟨Z1743,Z7119,Z1743,Z1743⟩,(R u62 Z2790 62),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z701,(R (R (R Z5651 u32 32) u96 96) u127 127),Z701,Z701⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z7516,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z973,(R Z5868 u127 127),Z973,Z973⟩,(R u100 Z2270 100),Z3620,(R (R (R Z5124 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5379,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z6760 u75 75),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R u57 Z2512 57),(R Z4148 u84 84)⟩,⟨⟨Z489,(R (R Z5603 u32 32) u96 96),Z489,Z489⟩,⟨(R u100 Z1793 100),(R Z7204 u75 75),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u57 Z2939 57),Z4797⟩,⟨⟨(R (R Z784 u8 8) u32 32),(R Z5737 u127 127),(R (R Z784 u8 8) u32 32),(R (R Z784 u8 8) u32 32)⟩,⟨(R u121 Z2117 121),Z7634,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3199 126),(R (R (R Z4990 u32 32) u96 96) u127 127)⟩,⟨⟨Z1076,Z6056,Z1076,Z1076⟩,Z2287,Z3716,(R (R Z5165 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5434 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1472,Z6866,Z1472,Z1472⟩,(R u55 Z2632 55),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u28 Z563 28),(R (R Z5619 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z7258 u75 75),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2958 121),(R Z4855 u117 117)⟩,⟨⟨(R u65 Z853 65),Z5768,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2180,Z3326,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z1124,(R Z6212 u75 75),Z1124,Z1124⟩,(R u62 Z2365 62),Z3778,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5277 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),Z6414,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3868⟩,⟨⟨Z387,(R Z5483 u109 109),Z387,Z387⟩,⟨(R u65 Z1692 65),Z7031,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2729,(R (R (R Z4456 u32 32) u96 96) u117 117)⟩,⟨⟨Z657,(R (R (R Z5639 u32 32) u96 96) u117 117),Z657,Z657⟩,⟨Z1972,Z7366,Z1972,Z1972⟩,(R u57 Z3029 57),(R (R Z4900 u117 117) u127 127)⟩,⟨⟨(R Z914 u84 84),(R (R Z5822 u109 109) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,Z2242,Z3524,(R (R (R Z5089 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5345 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1338 u92 92),Z6713,(R Z1338 u92 92),(R Z1338 u92 92)⟩,Z2490,Z4008⟩,⟨⟨Z473,(R (R (R Z5519 u32 32) u93 93) u96 96),Z473,Z473⟩,⟨(R u100 Z1750 100),(R Z7177 u75 75),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u126 Z2815 126),(R Z4759 u84 84)⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5713 u117 117),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u100 Z2067 100),Z7535,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4966 u32 32) u93 93) u96 96)⟩,⟨⟨(R u28 Z981 28),(R Z5964 u75 75),(R u28 Z981 28),(R u28 Z981 28)⟩,Z2274,Z3649,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5390 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z1397 28),Z6788,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u121 Z2547 121),(R Z4162 u84 84)⟩,⟨⟨(R Z517 u3 3),(R (R (R Z5607 u32 32) u96 96) u127 127),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u100 Z1799 100),(R Z7220 u75 75),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u57 Z2945 57),(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5743 u117 117),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z2131 u109 109),Z7701,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 Z3206 126),Z5006⟩,⟨⟨Z1088,Z6124,Z1088,Z1088⟩,Z2316,Z3735,(R (R Z5179 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5438 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 Z1510 62),(R Z6903 u75 75),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u116 Z2648 116),Z4292⟩,⟨⟨Z585,(R (R Z5623 u32 32) u96 96),Z585,Z585⟩,⟨Z1871,(R Z7262 u75 75),Z1871,Z1871⟩,(R u121 Z2962 121),Z4861⟩,⟨⟨Z864,(R Z5773 u127 127),Z864,Z864⟩,Z2187,Z3373,(R Z5038 u117 117)⟩,⟨⟨Z1128,Z6236,Z1128,Z1128⟩,(R u126 Z2388 126),Z3803,(R (R Z5227 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5240 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1169 71),Z6260,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2396 u109 109),Z3835⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5456 u109 109),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u126 Z1545 126),(R Z6912 u75 75),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u116 Z2697 116),(R (R (R Z4372 u32 32) u93 93) u96 96)⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z7283 u75 75),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4868 u109 109)⟩,⟨⟨Z885,Z5796,Z885,Z885⟩,Z2198,Z3451,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5304,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1277 121),Z6460,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2459,Z3877⟩,⟨⟨(R u65 Z431 65),(R Z5499 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1706,(R Z7049 u75 75),Z1706,Z1706⟩,(R u62 Z2777 62),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩,⟨⟨Z679,(R (R Z5644 u32 32) u96 96),Z679,Z679⟩,⟨(R u71 Z2010 71),Z7457,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3047 121),(R Z4914 u84 84)⟩,⟨⟨Z954,(R (R Z5849 u117 117) u127 127),Z954,Z954⟩,Z2249,Z3568,(R (R (R Z5117 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5350 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z1349 28),Z6732,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2501,Z4064⟩,⟨⟨Z481,(R Z5578 u93 93),Z481,Z481⟩,⟨Z1755,(R Z7189 u75 75),Z1755,Z1755⟩,(R u55 Z2830 55),(R (R Z4767 u84 84) u127 127)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z5722,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u100 Z2074 100),Z7597,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u62 Z3191 62),(R (R (R Z4983 u32 32) u96 96) u109 109)⟩,⟨⟨Z1032,Z5996,Z1032,Z1032⟩,(R u100 Z2279 100),Z3694,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5405,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u28 Z1408 28),Z6815,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R Z2581 u52 52),(R Z4178 u84 84)⟩,⟨⟨(R u28 Z554 28),(R (R Z5612 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1848 100),(R Z7233 u75 75),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z2950 121),(R (R Z4831 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),Z5756,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2151,Z7788,Z2151,Z2151⟩,(R u55 Z3231 55),Z5014⟩,⟨⟨Z1110,(R Z6182 u75 75),Z1110,Z1110⟩,(R u62 Z2351 62),Z3759,(R (R Z5188 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5244 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u32 32),Z6284,(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R (R Z1206 u8 8) u23 23) u32 32)⟩,(R u15 Z2405 15),Z3854⟩,⟨⟨(R u71 Z364 71),(R Z5465 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u15 Z1569 15),Z6932,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u116 (R u100 Z2706 100) 116),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z609,(R (R Z5632 u32 32) u96 96),Z609,Z609⟩,⟨Z1928,Z7298,Z1928,Z1928⟩,(R u126 (R u121 Z2997 121) 126),(R Z4876 u109 109)⟩,⟨⟨Z907,Z5808,Z907,Z907⟩,Z2226,Z3458,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5327 u32 32) u93 93) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z1291 28),Z6512,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2472,Z3881⟩,⟨⟨Z456,(R (R (R Z5512 u32 32) u93 93) u96 96),Z456,Z456⟩,⟨(R u100 Z1739 100),Z7078,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u62 Z2786 62),(R Z4618 u127 127)⟩,⟨⟨Z692,(R (R (R Z5648 u32 32) u96 96) u117 117),Z692,Z692⟩,⟨(R u71 Z2021 71),Z7503,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3060 121),Z4945⟩,⟨⟨(R Z966 u84 84),(R Z5864 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2258,Z3593,(R (R (R Z5121 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),Z5373,(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z6751 u75 75),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,Z2506,(R (R (R Z4138 u32 32) u84 84) u96 96)⟩,⟨⟨Z486,(R (R (R Z5600 u32 32) u96 96) u109 109),Z486,Z486⟩,⟨Z1763,(R Z7198 u75 75),Z1763,Z1763⟩,(R u116 Z2923 116),(R Z4785 u93 93)⟩,⟨⟨Z758,(R Z5730 u109 109),Z758,Z758⟩,⟨(R u57 Z2089 57),Z7602,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3195 126),(R (R (R Z4987 u32 32) u96 96) u117 117)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z6036 u75 75),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2284,Z3712,(R Z5158 u84 84)⟩⟩,⟨⟨⟨Z295,(R (R (R Z5418 u32 32) u93 93) u96 96),Z295,Z295⟩,⟨Z1461,Z6835,Z1461,Z1461⟩,(R Z2586 u52 52),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1857 100),(R Z7243 u75 75),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2955 121),(R (R Z4835 u32 32) u96 96)⟩,⟨⟨(R u65 Z847 65),(R Z5765 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2162,(R u126 Z3304 126),Z5018⟩,⟨⟨Z1119,(R Z6198 u75 75),Z1119,Z1119⟩,(R u62 Z2360 62),Z3764,(R Z5200 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5264 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6356,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2432,Z3861⟩,⟨⟨(R u71 Z368 71),(R Z5472 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z1663 1),Z6976,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u55 Z2723 55),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z652,(R (R Z5636 u32 32) u96 96),Z652,Z652⟩,⟨Z1954,Z7309,Z1954,Z1954⟩,(R u57 Z3020 57),(R Z4890 u117 117)⟩,⟨⟨(R Z911 u84 84),Z5814,(R Z911 u84 84),(R Z911 u84 84)⟩,(R Z2239 u75 75),Z3498,(R (R Z5080 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5342 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1331,Z6608,Z1331,Z1331⟩,Z2484,Z3990⟩,⟨⟨Z469,(R (R (R Z5516 u32 32) u93 93) u96 96),Z469,Z469⟩,⟨Z1744,Z7141,Z1744,Z1744⟩,(R u62 Z2792 62),Z4749⟩,⟨⟨Z702,(R (R (R Z5652 u32 32) u96 96) u127 127),Z702,Z702⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),Z7517,(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,(R Z3120 u92 92),Z4955⟩,⟨⟨(R u28 Z975 28),(R Z5869 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2271,Z3632,(R (R (R Z5125 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5380,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z6761 u75 75),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,(R u121 Z2535 121),(R Z4150 u84 84)⟩,⟨⟨Z490,(R (R (R Z5604 u32 32) u96 96) u117 117),Z490,Z490⟩,⟨(R u100 Z1794 100),(R Z7216 u75 75),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z2940 57),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨Z795,(R Z5739 u117 117),Z795,Z795⟩,⟨(R u121 Z2119 121),Z7656,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3201 126),Z5002⟩,⟨⟨Z1077,Z6068,Z1077,Z1077⟩,(R u100 Z2288 100),Z3718,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1500,Z6878,Z1500,Z1500⟩,(R Z2637 u52 52),Z4280⟩,⟨⟨(R u28 Z565 28),(R (R Z5620 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z7259 u75 75),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2959 121),Z4856⟩,⟨⟨(R u65 Z854 65),Z5769,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2183,Z3337,(R Z5034 u109 109)⟩,⟨⟨Z1125,(R Z6216 u75 75),Z1125,Z1125⟩,(R u62 Z2367 62),Z3780,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1265 121),Z6416,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2452 u79 79) u127 127),Z3873⟩,⟨⟨(R u65 Z418 65),(R Z5486 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),(R Z7038 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u55 Z2735 55),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨Z663,(R (R Z5640 u32 32) u96 96),Z663,Z663⟩,⟨Z1974,Z7367,Z1974,Z1974⟩,(R u57 Z3030 57),(R (R (R Z4908 u32 32) u84 84) u96 96)⟩,⟨⟨(R Z916 u84 84),(R Z5826 u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,Z2243,Z3531,(R Z5091 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5346 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1339,Z6715,Z1339,Z1339⟩,Z2493,Z4012⟩,⟨⟨Z476,(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),Z476,Z476⟩,⟨(R u100 Z1751 100),(R Z7179 u75 75),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u126 Z2816 126),(R Z4761 u84 84)⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z5714,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u100 Z2068 100),Z7557,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4969 u93 93)⟩,⟨⟨Z982,Z5968,Z982,Z982⟩,Z2275,Z3661,(R (R Z5144 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5393 u109 109) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1398 28),Z6789,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u121 Z2548 121),(R Z4166 u84 84)⟩,⟨⟨Z546,(R (R Z5608 u32 32) u96 96),Z546,Z546⟩,⟨Z1805,(R Z7221 u75 75),Z1805,Z1805⟩,(R u57 Z2946 57),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5747 u117 117),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z2136,Z7772,Z2136,Z2136⟩,(R u126 Z3207 126),(R Z5008 u117 117)⟩,⟨⟨Z1098,Z6136,Z1098,Z1098⟩,Z2318,Z3737,(R Z5180 u84 84)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 Z1518 62),(R Z6905 u75 75),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u116 Z2649 116),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z587,(R (R (R Z5624 u32 32) u96 96) u127 127),Z587,Z587⟩,⟨Z1879,(R Z7266 u75 75),Z1879,Z1879⟩,(R u121 Z2963 121),Z4863⟩,⟨⟨Z875,(R Z5779 u117 117),Z875,Z875⟩,Z2188,Z3378,Z5039⟩,⟨⟨(R u71 Z1158 71),Z6240,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2390 126),Z3806,(R (R Z5236 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5241 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1172 71),Z6268,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2401,Z3837⟩,⟨⟨(R u71 Z361 71),Z5457,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),Z6918,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 (R u100 Z2698 100) 116),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R (R (R Z5629 u32 32) u96 96) u109 109),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z7284 u75 75),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u62 (R u57 Z2972 57) 62),Z4869⟩,⟨⟨Z887,Z5799,Z887,Z887⟩,Z2204,Z3452,(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5307 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1288,Z6468,Z1288,Z1288⟩,Z2461,Z3878⟩,⟨⟨Z440,(R Z5502 u127 127),Z440,Z440⟩,⟨Z1712,Z7054,Z1712,Z1712⟩,(R u62 Z2780 62),(R (R (R Z4468 u32 32) u96 96) u127 127)⟩,⟨⟨Z680,(R (R Z5645 u32 32) u96 96),Z680,Z680⟩,⟨(R u71 Z2012 71),Z7458,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3048 121),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z958,Z5850,Z958,Z958⟩,Z2252,Z3570,(R (R (R Z5118 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z1351 28),Z6733,(R u28 Z1351 28),(R u28 Z1351 28)⟩,Z2502,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z482,(R (R Z5580 u93 93) u127 127),Z482,Z482⟩,⟨Z1756,(R Z7191 u75 75),Z1756,Z1756⟩,(R u55 Z2836 55),(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5725 u109 109),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z2080,Z7598,Z2080,Z2080⟩,(R u62 Z3192 62),(R (R Z4984 u32 32) u96 96)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z6008,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,Z2281,Z3707,(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5412 u117 117),Z292,Z292⟩,⟨(R u28 Z1409 28),Z6825,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2582 u52 52),(R (R Z4186 u84 84) u127 127)⟩,⟨⟨Z555,(R (R (R Z5613 u32 32) u96 96) u117 117),Z555,Z555⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z7239 u75 75),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u121 Z2952 121),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),Z5758,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2157,Z7791,Z2157,Z2157⟩,(R Z3234 u64 64),Z5015⟩,⟨⟨Z1114,(R Z6184 u75 75),Z1114,Z1114⟩,(R u62 Z2354 62),Z3760,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5245 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6304,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2407,Z3858⟩,⟨⟨(R u71 Z365 71),Z5466,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),Z6942,(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,(R u116 (R u100 Z2709 100) 116),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z5633 u32 32) u96 96),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1931,Z7303,Z1931,Z1931⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4879 u109 109) u117 117)⟩,⟨⟨Z908,Z5809,Z908,Z908⟩,Z2236,Z3472,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5330 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z1300 28),Z6580,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R Z2475 u64 64),Z3882⟩,⟨⟨Z459,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z459,Z459⟩,⟨(R u100 Z1740 100),Z7098,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u62 Z2787 62),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z699,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z699,Z699⟩,⟨Z2030,Z7506,Z2030,Z2030⟩,Z3071,Z4949⟩,⟨⟨(R Z967 u84 84),Z5866,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2261,Z3595,(R (R (R Z5122 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),(R Z5374 u109 109),(R (R (R Z164 u3 3) u8 8) u36 36),(R (R (R Z164 u3 3) u8 8) u36 36)⟩,⟨(R Z1389 u92 92),(R Z6753 u75 75),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2507,(R (R (R Z4140 u32 32) u84 84) u96 96)⟩,⟨⟨Z487,(R (R Z5601 u32 32) u96 96),Z487,Z487⟩,⟨Z1765,(R Z7199 u75 75),Z1765,Z1765⟩,(R Z2928 u119 119),(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R u15 Z759 15),(R (R Z5731 u109 109) u127 127),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u57 Z2095 57),Z7615,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3197 126),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6040,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u100 Z2285 100),Z3713,(R Z5162 u84 84)⟩⟩,⟨⟨⟨Z296,(R (R Z5432 u32 32) u96 96),Z296,Z296⟩,⟨Z1469,Z6836,Z1469,Z1469⟩,Z2611,(R Z4260 u93 93)⟩,⟨⟨Z561,(R (R (R Z5617 u32 32) u96 96) u109 109),Z561,Z561⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z7244 u75 75),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u121 Z2956 121),(R (R Z4836 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z5766 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2166,(R (R Z3315 u96 96) u127 127),Z5019⟩,⟨⟨Z1121,(R Z6200 u75 75),Z1121,Z1121⟩,(R u62 Z2362 62),Z3775,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5265,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,Z6359,Z1235,Z1235⟩,(R (R Z2449 u79 79) u109 109),Z3863⟩,⟨⟨(R u71 Z369 71),(R Z5481 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1666 1),Z6983,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2725,(R (R Z4448 u32 32) u96 96)⟩,⟨⟨Z653,(R (R (R Z5637 u32 32) u96 96) u127 127),Z653,Z653⟩,⟨Z1963,Z7323,Z1963,Z1963⟩,(R u57 Z3021 57),Z4896⟩,⟨⟨(R Z912 u84 84),(R Z5818 u109 109),(R Z912 u84 84),(R Z912 u84 84)⟩,(R Z2240 u75 75),Z3505,(R Z5081 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5343 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1336 u92 92),Z6632,(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2487,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨Z470,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z470,Z470⟩,⟨Z1746,Z7159,Z1746,Z1746⟩,(R u126 Z2812 126),(R (R (R Z4755 u32 32) u84 84) u96 96)⟩,⟨⟨Z703,(R Z5709 u109 109),Z703,Z703⟩,⟨(R u100 Z2057 100),Z7518,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3124,(R Z4958 u109 109)⟩,⟨⟨Z976,(R (R Z5871 u117 117) u127 127),Z976,Z976⟩,Z2272,Z3635,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5383,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1393 u75 75),Z6764,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u121 Z2541 121),(R Z4152 u84 84)⟩,⟨⟨Z491,(R (R Z5605 u32 32) u96 96),Z491,Z491⟩,⟨(R u100 Z1796 100),(R Z7218 u75 75),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u57 Z2942 57),(R (R (R Z4813 u32 32) u93 93) u96 96)⟩,⟨⟨Z797,Z5740,Z797,Z797⟩,⟨(R u121 Z2123 121),Z7697,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3202 126),(R Z5004 u109 109)⟩,⟨⟨Z1079,Z6080,Z1079,Z1079⟩,Z2291,Z3722,(R (R Z5174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5436 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1507 62),Z6887,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u116 Z2642 116),(R Z4284 u109 109)⟩,⟨⟨(R u28 Z566 28),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z7260 u75 75),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z2960 121),(R Z4858 u127 127)⟩,⟨⟨(R u65 Z856 65),Z5771,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2185,Z3351,Z5036⟩,⟨⟨Z1126,(R Z6220 u75 75),Z1126,Z1126⟩,(R u62 Z2368 62),Z3782,(R Z5218 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5299 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1270 121),Z6428,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3874⟩,⟨⟨(R u65 Z421 65),Z5488,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),(R Z7040 u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2744,(R (R Z4460 u32 32) u96 96)⟩,⟨⟨Z675,(R (R Z5641 u32 32) u96 96),Z675,Z675⟩,⟨Z1975,Z7392,Z1975,Z1975⟩,(R u57 Z3031 57),(R Z4910 u84 84)⟩,⟨⟨Z917,(R (R Z5833 u109 109) u117 117),Z917,Z917⟩,Z2245,Z3550,(R (R Z5094 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5347 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1340 u92 92),Z6716,(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2495,Z4024⟩,⟨⟨Z478,(R (R Z5560 u93 93) u109 109),Z478,Z478⟩,⟨(R u100 Z1752 100),(R Z7183 u75 75),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u126 Z2818 126),(R Z4763 u84 84)⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5715,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u100 Z2069 100),Z7579,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u28 Z984 28),Z5972,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u100 Z2276 100),Z3675,(R Z5145 u84 84)⟩⟩,⟨⟨⟨Z247,Z5397,Z247,Z247⟩,⟨(R u28 Z1402 28),Z6802,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R Z2556 u117 117),(R Z4168 u84 84)⟩,⟨⟨Z548,(R (R (R Z5609 u32 32) u96 96) u109 109),Z548,Z548⟩,⟨Z1817,(R Z7223 u75 75),Z1817,Z1817⟩,(R u57 Z2947 57),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5753 u109 109),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z2138,Z7778,Z2138,Z2138⟩,(R u126 Z3208 126),Z5009⟩,⟨⟨Z1102,Z6148,Z1102,Z1102⟩,Z2319,Z3739,(R Z5184 u84 84)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5440 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 Z1519 62),(R Z6906 u75 75),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2665 u119 119),Z4334⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R (R Z5625 u32 32) u96 96) u109 109),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z7267 u75 75),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u121 Z2964 121),(R Z4864 u117 117)⟩,⟨⟨Z877,Z5781,Z877,Z877⟩,Z2189,Z3412,(R Z5041 u127 127)⟩,⟨⟨(R u71 Z1161 71),Z6244,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2391 126),Z3823,(R (R Z5237 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18978 ok18978)
