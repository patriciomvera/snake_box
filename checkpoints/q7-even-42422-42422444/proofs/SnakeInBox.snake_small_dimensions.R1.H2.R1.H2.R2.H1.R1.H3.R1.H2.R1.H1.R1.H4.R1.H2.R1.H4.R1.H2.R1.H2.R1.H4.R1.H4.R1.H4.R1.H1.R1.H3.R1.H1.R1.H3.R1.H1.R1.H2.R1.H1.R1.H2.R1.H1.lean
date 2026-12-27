import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32627 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822194192156302082076) (lf 155653) (lf 155653)) (node (lf 126455045701766) (lf 9150539925943575281722) (lf 126455045701766) (lf 126455045701766)) (node (lf 40136939708425) (lf 138001460477984) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147495) (lf 7231817312605183361044) (lf 8121147495) (lf 8121147495))) (node (node (lf 614411) (lf 131951865233436) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1026930673317609544) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540220432) (lf 1103512763341062206) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3309867) (lf 6272631657866327261206) (lf 3309867) (lf 3309867))) (node (node (lf 14161240211) (lf 1026919677798301748) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 119861129461846) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794207) (lf 6272631650169745866760) (lf 1794207) (lf 1794207)) (node (lf 3457381) (lf 104460584468512) (lf 3457381) (lf 3457381))) (node (node (lf 15944730714125) (lf 1116994970222805046) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 137997836943368) (lf 1597507) (lf 1597507)) (node (lf 8121032777) (lf 6789077436038792790028) (lf 8121032777) (lf 8121032777)) (node (lf 1116991672695062580) (lf 1071953475720249392) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1204363) (lf 1116978477548355612) (lf 1204363) (lf 1204363)) (node (lf 7046897701) (lf 131953878499386) (lf 7046897701) (lf 7046897701)) (node (lf 1663051) (lf 134701181108260) (lf 1663051) (lf 1663051)) (node (lf 2056379) (lf 6272631656766815633428) (lf 2056379) (lf 2056379))) (node (node (lf 6346382602072256233604) (lf 7084387488397454164012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 8486457149184428113996) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 5682227753418909384712) (lf 14698569875) (lf 14698569875)) (node (lf 3359035) (lf 7231916392896497319958) (lf 3359035) (lf 3359035))) (node (node (lf 954862087519248530) (lf 9150449850652492824628) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120639541) (lf 9150621008329054142554) (lf 8120639541) (lf 8120639541)) (node (lf 57731139264581) (lf 6494019600652427411464) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391859) (lf 765702103586127908) (lf 3391859) (lf 3391859))) (node (node (lf 4228112411) (lf 13422362678) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1130485979774369812) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507192058063) (lf 765688905285763084) (lf 132507192058063) (lf 132507192058063)) (node (lf 981886982408585274) (lf 1071957873766563896) (lf 981886982408585274) (lf 981886982408585274)))) (node (node (node (lf 9463472261) (lf 7822320292945868685340) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 126456722931776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981897982089117834) (lf 1130504672948715562) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3178765) (lf 828743700665794580) (lf 3178765) (lf 3178765))) (node (node (lf 1695879) (lf 9150503889449974857772) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 9150611993433217990732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761491) (lf 6493920521460625080328) (lf 1761491) (lf 1761491)) (node (lf 3342663) (lf 909809593470238742) (lf 3342663) (lf 3342663))) (node (node (lf 3825475607) (lf 8486457135990288580660) (lf 3825475607) (lf 3825475607)) (node (lf 105015911276715) (lf 136354743648356) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029942616103) (lf 855758702970912776) (lf 61029942616103) (lf 61029942616103)) (node (lf 3383707) (lf 6789167522324991524902) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 14362001462) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 137998775877654) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507124990128) (lf 747674510937079820) (lf 132507124990128) (lf 132507124990128)) (node (lf 954873081225707592) (lf 1071965570348154950) (lf 954873081225707592) (lf 954873081225707592)))) (node (node (node (lf 1368199) (lf 116558702215196) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 8486457146985404858440) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1130534360165761072) (lf 1695823) (lf 1695823)) (node (lf 3277083) (lf 1071938082557460500) (lf 3277083) (lf 3277083))) (node (node (lf 11879456909) (lf 8855464070661142249516) (lf 11879456909) (lf 11879456909)) (node (lf 1387139475112869924) (lf 8855419056655101018196) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1745097) (lf 7305586267904576503816) (lf 1745097) (lf 1745097)) (node (lf 3490133) (lf 90166933094432) (lf 3490133) (lf 3490133))) (node (node (lf 87421711769747) (lf 9150611980239078457396) (lf 87421711769747) (lf 87421711769747)) (node (lf 105565935583406) (lf 137997836353544) (lf 105565935583406) (lf 105565935583406)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 837764098019508268) (lf 855775195645329446) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 125906229436579) (lf 868406) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 1130496975293464602) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056439) (lf 5682272796012252938260) (lf 2056439) (lf 2056439)) (lf 981902375839809622)))) (node (node (node (node (lf 548883) (lf 94568469331996) (lf 548883) (lf 548883)) (node (lf 3825524773) (lf 981886980462428218) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874309) (lf 138004682096672) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798647) (lf 738671705165398036) (lf 7986798647) (lf 7986798647))) (node (node (lf 1663115) (lf 7822230229749414133804) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 8855473093253559795784) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1130514570432561222) (lf 5839167571) (lf 5839167571)) (node (lf 3457325) (lf 7453223278585886048278) (lf 3457325) (lf 3457325))) (node (node (lf 5704491029) (lf 1116991671687888948) (lf 5704491029) (lf 5704491029)) (node (lf 1515577) (lf 125358687682646) (lf 1515577) (lf 1515577)) (node (lf 14698602655) (lf 7231862342004387381256) (lf 14698602655) (lf 14698602655)) (node (lf 3408231) (lf 107759119400992) (lf 3408231) (lf 3408231))) (node (node (lf 1279038238836817932) (lf 981890277923356726) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 1130485979237498892) (lf 13356277955) (lf 13356277955)) (node (lf 1630361895557480490) (lf 675616916899020812) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 102263909990454) (lf 855785091249979448) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 1597587) (lf 837755299711893532) (lf 1597587) (lf 1597587)) (node (lf 7046832137) (lf 8043681241621995257920) (lf 7046832137) (lf 7046832137)) (node (lf 58829979639883) (lf 1130500274633703462) (lf 58829979639883) (lf 58829979639883)) (node (lf 991345) (lf 7231862348601457147924) (lf 991345) (lf 991345))) (node (node (lf 7527046286980775231620) (lf 7527136367765052981292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 116561923440716) (lf 3288719405) (lf 3288719405)) (node (lf 186922681647124) (lf 6272523563778688778248) (lf 186922681647124) (lf 186922681647124)) (node (lf 3506491) (lf 7305739397988488773654) (lf 3506491) (lf 3506491))) (node (node (lf 1237015) (lf 8043681235024925491252) (lf 1237015) (lf 1237015)) (node (lf 991289) (lf 14630600794) (lf 991289) (lf 991289)) (node (lf 1603336999258325028) (lf 7010555456314998652936) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539315) (lf 8781442902787499622436) (lf 3539315) (lf 3539315))) (node (node (lf 1302683) (lf 112157300195382) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 1103472078591655956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957436039342) (lf 891789696731185164) (lf 131957436039342) (lf 131957436039342)) (node (lf 12483354682) (lf 882809987549134910) (lf 12483354682) (lf 12483354682)))) (node (node (node (lf 10000375941) (lf 8855337961075482624028) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 136352327729216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 1130514568553513002) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293453) (lf 7305766418486741418004) (lf 3293453) (lf 3293453))) (node (node (lf 7600842271574581133446) (lf 8412670155297269645356) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564863632) (lf 1117004865827848268) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2023639) (lf 7305577260705321746440) (lf 2023639) (lf 2023639)) (node (lf 3195211) (lf 747682203089240090) (lf 3195211) (lf 3195211))) (node (node (lf 3825377289) (lf 116560312827956) (lf 3825377289) (lf 3825377289)) (node (lf 1126004372998078634) (lf 9150666050922397696102) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108203214755541699262988326) (lf 882780300735184904) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 864776894657298439) (lf 7453277330577507614758) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 12013854883) (lf 1117012562409111606) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 1130500273559961622) (lf 125908377182341) (lf 125908377182341)) (node (lf 974947) (lf 7010555458514021908492) (lf 974947) (lf 974947)) (lf 109960491778120))) (node (node (node (lf 139273) (lf 8855419025868775440412) (lf 139273) (lf 139273)) (node (lf 97318390243469) (lf 116561655005256) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 1103490772705525816) (lf 5302214727) (lf 5302214727)) (node (lf 3178785) (lf 747680004065984534) (lf 3178785) (lf 3178785))) (node (node (lf 1543675923) (lf 126455380754476) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112755220) (lf 125358553464916) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136353804878024) (lf 8781325793804024987656) (lf 136353804878024) (lf 136353804878024)) (node (lf 3424599) (lf 91266444738592) (lf 3424599) (lf 3424599))) (node (node (lf 120407060603027) (lf 126455917625396) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844126878) (lf 1130494775062216712) (lf 105015844126878) (lf 105015844126878)) (node (lf 7047274597) (lf 7010429357724455305228) (lf 7047274597) (lf 7047274597)) (node (lf 94567328989228) (lf 7010555475006696325162) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 125906229436549) (lf 7379562422871689527354) (lf 125906229436549) (lf 125906229436549)) (node (lf 118211393151171) (lf 1130511268944838682) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056419) (lf 6272568606372032331796) (lf 2056419) (lf 2056419)) (lf 14630871130)))) (node (node (node (node (lf 1138821) (lf 8855247889082935050268) (lf 1138821) (lf 1138821)) (node (lf 3288653833) (lf 9150611983537613340730) (lf 3288653833) (lf 3288653833)) (node (lf 12101532530700077023300) (lf 1130500274499485732) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577781975) (lf 828743699054985236) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000833945388945089052676) (lf 9150395803058917769260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 1117002666804592712) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 138002265931850) (lf 14430150867) (lf 14430150867)) (node (lf 3375413) (lf 6789149499130388987926) (lf 3375413) (lf 3375413))) (node (node (lf 117108525670547) (lf 9150422829054728552500) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136309) (lf 1117010363385987158) (lf 66524279136309) (lf 66524279136309)) (node (lf 7181492323) (lf 6272640657369000624136) (lf 7181492323) (lf 7181492323)) (node (lf 3391851) (lf 130849266335776) (lf 3391851) (lf 3391851))) (node (node (lf 10537353356) (lf 12885426230) (lf 10537353356) (lf 10537353356)) (node (lf 13624729795) (lf 1130494775330652172) (lf 13624729795) (lf 13624729795)) (node (lf 15906676941) (lf 6789095450437302304780) (lf 15906676941) (lf 15906676941)) (node (lf 119856096297014) (lf 882806689014251576) (lf 119856096297014) (lf 119856096297014)))) (node (node (node (lf 872488965) (lf 7379562406379015110684) (lf 872488965) (lf 872488965)) (node (lf 10920940896786848186376) (lf 8412634137495366893632) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 99740291233317385855918090) (lf 1130511269750145062) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3195139) (lf 6789149498030877360148) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 8855301941074556616748) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491191824) (lf 9150548943038434689100) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916741) (lf 630578719991365640) (lf 14295916741) (lf 14295916741)) (node (lf 3547567) (lf 855766399552307222) (lf 3547567) (lf 3547567))) (node (node (lf 86871553228934) (lf 7822338320538517733428) (lf 86871553228934) (lf 86871553228934)) (node (lf 136352328261812) (lf 1035953265735155812) (lf 136352328261812) (lf 136352328261812)) (node (lf 130307497435301) (lf 7231952413996934955016) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424633) (lf 828752498369429540) (lf 3424633) (lf 3424633))) (node (node (lf 4362346525) (lf 963886874261880886) (lf 4362346525) (lf 4362346525)) (node (lf 117111747289283) (lf 1130500273425743892) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856913489) (lf 7010501415318493364236) (lf 62129856913489) (lf 62129856913489)) (node (lf 981890281211904064) (lf 104460584615998) (lf 981890281211904064) (lf 981890281211904064)))) (node (node (node (lf 13221666949) (lf 918820093004709916) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 8412634141893413404744) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1103483075587145776) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244303) (lf 7453367392674450538516) (lf 3244303) (lf 3244303))) (node (node (lf 5435957261) (lf 116559775957036) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 136353133035596) (lf 3959873587) (lf 3959873587)) (node (lf 16577650839) (lf 675614713043927048) (lf 16577650839) (lf 16577650839)) (node (lf 3178833) (lf 882790193923620890) (lf 3178833) (lf 3178833))) (node (node (lf 1269787) (lf 8855401024664405458996) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 16107044970) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 909801896888844296) (lf 135805726941351) (lf 135805726941351)) (node (lf 954848892238331932) (lf 7305739406784581795878) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 8338730055520019054755) (lf 1080989262411497526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 1130512368188047382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811059) (lf 7231952416195958210572) (lf 811059) (lf 811059)) (lf 981896878281670732))) (node (node (node (lf 900799099506311300) (lf 125354795368476) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 9150548940839411433544) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695947) (lf 138001057972280) (lf 1695947) (lf 1695947)) (node (lf 3359011) (lf 855766396733489174) (lf 3359011) (lf 3359011))) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1117009263874359380) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221619118106) (lf 792708304429383688) (lf 190221619118106) (lf 190221619118106)) (node (lf 3440987) (lf 96764002959392) (lf 3440987) (lf 3440987))) (node (node (lf 6862900449933387776138) (lf 131953475846196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592289) (lf 1103483072902791176) (lf 4362592289) (lf 4362592289)) (node (lf 7047274569) (lf 666609716033650700) (lf 7047274569) (lf 7047274569)) (node (lf 837768496066019380) (lf 828755796904312874) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 1026919682161262724) (lf 105565599039546) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7896134315035445444742) (lf 137999044902938) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859763) (lf 7305586274501646270484) (lf 1859763) (lf 1859763)) (lf 868363)))) (node (node (node (node (lf 1138823) (lf 918820090991263772) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 126456320278586) (lf 7046750217) (lf 7046750217)) (node (lf 110514274869385) (lf 1130511269615927332) (lf 110514274869385) (lf 110514274869385)) (node (lf 1693419988264484920) (lf 909808493555613716) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 112710479126669) (lf 1026915279751790636) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 136352864600136) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 138004682096720) (lf 14698602707) (lf 14698602707)) (node (lf 3506485) (lf 7231889371298733047830) (lf 3506485) (lf 3506485))) (node (node (lf 117110136348821) (lf 7822284277342989189172) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639543) (lf 136353804124246) (lf 8120639543) (lf 8120639543)) (node (lf 15504007363) (lf 7305658325498614562824) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 7010510435711887654948) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 1035937872303685686) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1130512367516958732) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999)) (node (lf 864793392365174842) (lf 8781541992974418231352) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 1409392645) (lf 8412580074508629049372) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 117660629778496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 134701315325990) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3350935) (lf 792714905257377812) (lf 3350935) (lf 3350935))) (node (node (lf 1433739) (lf 8486403088396713525292) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 119860458373196) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 5682263782215928414216) (lf 1761367) (lf 1761367)) (node (lf 3162439) (lf 882787997316579350) (lf 3162439) (lf 3162439))) (node (node (lf 2214780949) (lf 112162266251316) (lf 2214780949) (lf 2214780949)) (node (lf 1531963) (lf 1117018059967381604) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 8781478916191355863048) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539321) (lf 855774096133701668) (lf 3539321) (lf 3539321))) (node (node (lf 2885984291) (lf 1117009263874179126) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 1130512368053829652) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856716849) (lf 6494001588452941152268) (lf 62129856716849) (lf 62129856716849)) (node (lf 1080969473014235200) (lf 891820485338775620) (lf 1080969473014235200) (lf 1080969473014235200)))) (node (node (node (lf 319495) (lf 8412670146501176623132) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 9150503904843137646664) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713499443340) (lf 1130514568956166192) (lf 112713499443340) (lf 112713499443340)) (node (lf 3227927) (lf 891794097059708948) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 9150548925446248644652) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 9150548947436481200212) (lf 12550824099) (lf 12550824099)) (node (lf 16711868629) (lf 6493929528659879837704) (lf 16711868629) (lf 16711868629)) (node (lf 3375445) (lf 6789149501329412243482) (lf 3375445) (lf 3375445))) (node (node (lf 85231410240267290920763402) (lf 8855419039062914973748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 1103463281693196296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846502) (lf 5534689831825006821388) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85769020735495) (lf 8781478932684030279718) (lf 85769020735495) (lf 85769020735495))) (node (node (lf 6778429477) (lf 1117019159478976566) (lf 6778429477) (lf 6778429477)) (node (lf 56630687899719) (lf 1130534358420930582) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056437) (lf 8781478918390379118604) (lf 2056437) (lf 2056437)) (lf 963886877818667092))) (node (node (node (lf 1138699) (lf 1080949679992946716) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 8855419050058031251528) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1958095) (lf 1130512370872401982) (lf 1958095) (lf 1958095)) (node (lf 3457321) (lf 82468741054486) (lf 3457321) (lf 3457321))) (node (node (lf 10403111059) (lf 918833285130797108) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296204436) (lf 136353669906516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14698504347) (lf 891787497707929608) (lf 14698504347) (lf 14698504347)) (node (lf 3514795) (lf 101160438923296) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 981886979388424246) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953567416) (lf 1130512367248523272) (lf 12953567416) (lf 12953567416)) (node (lf 8121032805) (lf 6051207673089068548108) (lf 8121032805) (lf 8121032805)) (node (lf 963869285632622644) (lf 7453313364872084783152) (lf 963869285632622644) (lf 963869285632622644))) (node (node (lf 6912663591) (lf 8412634134196832010298) (lf 6912663591) (lf 6912663591)) (node (lf 8486466157489704943750) (lf 138000118136864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007269) (lf 6125012668180596998164) (lf 2007269) (lf 2007269)) (lf 16644104312))))) (node (node (node (node (node (lf 548869) (lf 8412490002516081475612) (lf 548869) (lf 548869)) (node (lf 126455515504774) (lf 116560715481146) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729796874311) (lf 138001997414432) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121147479) (lf 7305604288900155785236) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 136349911810076) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8855464086054305038408) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540187664) (lf 1130534361105285182) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3375405) (lf 6493992586751244533782) (lf 3375405) (lf 3375405))) (node (node (lf 7748434236364146507923) (lf 1035926877187260468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 1026938369899003990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761487) (lf 6493992579054663139336) (lf 1761487) (lf 1761487)) (node (lf 3506533) (lf 891820483057057824) (lf 3506533) (lf 3506533))) (node (node (lf 18143888187405) (lf 12482723894) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1130534357481406472) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 7231799293808627335180) (lf 61030076604459) (lf 61030076604459)) (node (lf 1116991672963498036) (lf 7231979461982978293816) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 1335435) (lf 10469425180) (lf 1335435) (lf 1335435)) (node (lf 7046733833) (lf 136351925076026) (lf 7046733833) (lf 7046733833)) (node (lf 50033081294923) (lf 1130534359360454692) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056429) (lf 6493992585651732906004) (lf 2056429) (lf 2056429))) (node (node (lf 7526974222789667537028) (lf 9150422824656682041388) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 954875278302806092) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 630578716770140168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3391803) (lf 792716004769005590) (lf 3391803) (lf 3391803))) (node (node (lf 954862087049461892) (lf 105565196386356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120639541) (lf 126458467762266) (lf 8120639541) (lf 8120639541)) (node (lf 57731139018789) (lf 765686710423339016) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424627) (lf 8781415881189735350308) (lf 3424627) (lf 3424627))) (node (node (lf 4228112407) (lf 954875276826345526) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1130488178797658132) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507192058031) (lf 828739301008474124) (lf 132507192058031) (lf 132507192058031)) (node (lf 981886982677020730) (lf 1071957873766760504) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 10000343173) (lf 7896107269240841109532) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 12885770304) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 1130507971483648042) (lf 1679437) (lf 1679437)) (node (lf 3195149) (lf 828743702276407316) (lf 3195149) (lf 3195149))) (node (node (lf 1433759) (lf 112161729380396) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 125358016593996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134471) (lf 6789068426640514777096) (lf 14430134471) (lf 14430134471)) (node (lf 3408201) (lf 82470352060438) (lf 3408201) (lf 3408201))) (node (node (lf 3825393673) (lf 954862084163272756) (lf 3825393673) (lf 3825393673)) (node (lf 105015911276699) (lf 1080990361923174502) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731273252903) (lf 7305793433487435923464) (lf 57731273252903) (lf 57731273252903)) (node (lf 774704907143184412) (lf 765703203097755686) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 12013838499) (lf 1035947767908483126) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 1130493676490096662) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507124990128) (lf 8781397853597086302220) (lf 132507124990128) (lf 132507124990128)) (node (lf 963880280480464968) (lf 130849266532432) (lf 963880280480464968) (lf 963880280480464968)))) (node (node (node (lf 1630343) (lf 8855401011470265925660) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 954873079279550536) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 1103486374658949176) (lf 5436465227) (lf 5436465227)) (node (lf 3293467) (lf 6051225692985136201750) (lf 3293467) (lf 3293467))) (node (node (lf 11879456905) (lf 9150611975841031946284) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112869908) (lf 9150566961834990714964) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 2040021) (lf 7453160220494521352200) (lf 2040021) (lf 2040021)) (node (lf 3539285) (lf 792724797103849504) (lf 3539285) (lf 3539285))) (node (node (lf 102815008792731) (lf 125356405981236) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935583390) (lf 1103472077786349576) (lf 105565935583390) (lf 105565935583390)) (node (lf 62129454243941) (lf 6272559594774731063308) (lf 62129454243941) (lf 62129454243941)) (node (lf 864785695783780396) (lf 8781505954281794551846) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 99517413499013) (lf 1117024657037197366) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520195) (lf 1130500273828397082) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023651) (lf 675621310113693716) (lf 2023651) (lf 2023651)) (lf 14362402902)))) (node (node (node (node (lf 548899) (lf 810733698457960476) (lf 548899) (lf 548899)) (node (lf 2617548809) (lf 8855419042361449857082) (lf 2617548809) (lf 2617548809)) (node (lf 44535120437257) (lf 1130494776941264932) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986667575) (lf 747678904554356756) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 7896017206044386557996) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 9150620998433449492552) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 138001997496390) (lf 6107603027) (lf 6107603027)) (node (lf 3522861) (lf 738672807629848598) (lf 3522861) (lf 3522861))) (node (node (lf 5704687637) (lf 12080037940) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558581) (lf 9150621006130030886998) (lf 35737953558581) (lf 35737953558581)) (node (lf 119861130412190) (lf 7305649318299359805448) (lf 119861130412190) (lf 119861130412190)) (node (lf 3424615) (lf 108857020432416) (lf 3424615) (lf 3424615))) (node (node (lf 86322065875085) (lf 105560230330422) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1130488178260787212) (lf 13624713411) (lf 13624713411)) (node (lf 16175177957) (lf 6051225687487578062860) (lf 16175177957) (lf 16175177957)) (node (lf 109960223064118) (lf 7305793459875714990136) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 1597603) (lf 8855274910680699322396) (lf 1597603) (lf 1597603)) (node (lf 7046897673) (lf 8412616123096857378880) (lf 7046897673) (lf 7046897673)) (node (lf 58829979607107) (lf 1103483074916057126) (lf 58829979607107) (lf 58829979607107)) (node (lf 991297) (lf 738671708118220820) (lf 991297) (lf 991297))) (node (node (lf 81605370723245044590002182) (lf 7822284272944942678060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 8043744298613848326220) (lf 4362477613) (lf 4362477613)) (node (lf 1531270608053633044) (lf 6493884492663606050824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244351) (lf 828744800177422358) (lf 3244351) (lf 3244351))) (node (node (lf 3691241495) (lf 8855337974269622157364) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184565) (lf 9150666044325327929434) (lf 136902151184565) (lf 136902151184565)) (node (lf 1603338648727093284) (lf 792708308187611144) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3252619) (lf 7010591500505180471332) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 1080976068271767606) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 1130493676355878932) (lf 112713432342723) (lf 112713432342723)) (node (lf 1080995317645164718) (lf 909804095509102604) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 12483387450) (lf 891817185193279550) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 11074117765) (lf 9150485866255372320796) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 7822338331533634011208) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 138000118448170) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326221) (lf 855765298430066708) (lf 3326221) (lf 3326221))) (node (node (lf 1187857) (lf 954857686116761644) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 13691076684) (lf 1466419) (lf 1466419)) (node (lf 1761431) (lf 666607517010395144) (lf 1761431) (lf 1761431)) (node (lf 3440973) (lf 765696601867157530) (lf 3440973) (lf 3440973))) (node (node (lf 3825475593) (lf 8043744285419708792884) (lf 3825475593) (lf 3825475593)) (node (lf 1126004372998078618) (lf 131956831289446) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407143526599) (lf 891787498379329544) (lf 131407143526599) (lf 131407143526599)) (node (lf 864776899690758172) (lf 792724800862027814) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 15235080355) (lf 14630469686) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 1103483073842315286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 974931) (lf 792710507210866700) (lf 974931) (lf 974931)) (lf 1080973871060746312))) (node (node (node (lf 598025) (lf 9150566931048665137180) (lf 598025) (lf 598025)) (node (lf 130304007577765) (lf 8412679177889687191624) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 1130512370469748792) (lf 7449731147) (lf 7449731147)) (node (lf 3211553) (lf 765694402843901974) (lf 3211553) (lf 3211553))) (node (node (lf 1812111379) (lf 1116987273641803820) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 9150621005030519259220) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 693629111553441800) (lf 1794139) (lf 1794139)) (node (lf 3539287) (lf 1071950177184858144) (lf 3539287) (lf 3539287))) (node (node (lf 120409073885339) (lf 1116991671688314932) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 1130496974085505032) (lf 1581121) (lf 1581121)) (node (lf 62129454243913) (lf 7231790286609372577804) (lf 62129454243913) (lf 62129454243913)) (node (lf 11543830572) (lf 792726999885283370) (lf 11543830572) (lf 11543830572))) (node (node (lf 810742502000967812) (lf 864793390150582330) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127007486173379) (lf 1130512368456482842) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056403) (lf 6493929535256949604372) (lf 2056403) (lf 2056403)) (lf 15301927012)))) (node (node (node (node (lf 1204357) (lf 9150395794262824747036) (lf 1204357) (lf 1204357)) (node (lf 7046832167) (lf 125356808634426) (lf 7046832167) (lf 7046832167)) (node (lf 12101532526851584983048) (lf 1103483074781839396) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136356019618006) (lf 855765297221861396) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 81000834017446539126980612) (lf 98967589650476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 13422641224) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 138002266128458) (lf 14698586323) (lf 14698586323)) (node (lf 3391797) (lf 7305658333195195957270) (lf 3391797) (lf 3391797))) (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543159) (lf 14362165334) (lf 4362543159) (lf 4362543159)) (node (lf 15504023779) (lf 6494001586253917896712) (lf 15504023779) (lf 15504023779)) (node (lf 3441003) (lf 130849266532384) (lf 3441003) (lf 3441003))) (node (node (lf 86321998758028) (lf 918844280247222326) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161600707) (lf 1130496974353940492) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 7010456379322219577356) (lf 15906676909) (lf 15906676909)) (node (lf 9060565046) (lf 8781532985775163473976) (lf 9060565046) (lf 9060565046)))) (node (node (node (lf 1409359877) (lf 7822284264148849655836) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 9150503900445091135552) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1130512369261789222) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3227907) (lf 7010510426915794632724) (lf 3227907) (lf 3227907))) (node (node (lf 1433745) (lf 9150449846254446313516) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 117661435084876) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 630578721601978376) (lf 14295916693) (lf 14295916693)) (node (lf 3178821) (lf 7305793441184017317910) (lf 3178821) (lf 3178821))) (node (node (lf 963857191810515078) (lf 7896125296833490157620) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16644513972) (lf 8855473108646722584676) (lf 16644513972) (lf 16644513972)) (node (lf 1099008066820260036) (lf 7305739390291907379208) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3449251) (lf 8781478931584518651940) (lf 3449251) (lf 3449251))) (node (node (lf 10625612834976808796176) (lf 981901273039798326) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840311491) (lf 1103483073708097556) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856913457) (lf 7231862344203410636812) (lf 62129856913457) (lf 62129856913457)) (node (lf 1026926277485690944) (lf 1071961172301643838) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 13221798021) (lf 8855355975473992138780) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 8486421118188385828936) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 1130504673351368752) (lf 130305886871693) (lf 130305886871693)) (node (lf 3260687) (lf 882786896194338836) (lf 3260687) (lf 3260687))) (node (node (lf 2214731785) (lf 8043744281021662281772) (lf 2214731785) (lf 2214731785)) (node (lf 12550840499) (lf 8043744303011894837332) (lf 12550840499) (lf 12550840499)) (node (lf 14430036119) (lf 6051207670890045292552) (lf 14430036119) (lf 14430036119)) (node (lf 3211601) (lf 891797393312579610) (lf 3211601) (lf 3211601))) (node (node (lf 50029725442067) (lf 9150548929844295155764) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 16643981418) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143297191) (lf 909801898499457032) (lf 131407143297191) (lf 131407143297191)) (node (lf 981870490002604060) (lf 7453313359374526644262) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 1351717) (lf 1117018059967332406) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1130514567211335702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 679987) (lf 7453313345080875483148) (lf 679987) (lf 679987)) (lf 1026932874555457612))) (node (node (node (lf 109960357789828) (lf 1035913683316555804) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907620) (lf 117661166649416) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 134702523285560) (lf 16040714443) (lf 16040714443)) (node (lf 3227943) (lf 882787994900365334) (lf 3227943) (lf 3227943))) (node (node (lf 10403094675) (lf 136350985551916) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319140) (lf 14227947604) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1558295504352788506) (lf 828737101985218568) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473755) (lf 1071953475719790624) (lf 3473755) (lf 3473755))) (node (node (lf 8043492070650799079562) (lf 136351522422836) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362477601) (lf 1130504670667014152) (lf 4362477601) (lf 4362477601)) (node (lf 62129454227529) (lf 666609717644263436) (lf 62129454227529) (lf 62129454227529)) (node (lf 900818890580885556) (lf 7231979454286396899370) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 8412526040113556504708) (lf 8486403096093294919738) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1130534358689366042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1728691) (lf 675621313334919188) (lf 1728691) (lf 1728691)) (lf 1138794)))) (node (node (node (node (lf 1204359) (lf 954848888547098652) (lf 1204359) (lf 1204359)) (node (lf 3288637449) (lf 1116994970223198266) (lf 3288637449) (lf 3288637449)) (node (lf 13490512009) (lf 1130512369127571492) (lf 13490512009) (lf 13490512009)) (node (lf 16712130745) (lf 81369229426708) (lf 16712130745) (lf 16712130745))) (node (node (lf 112710479093893) (lf 1080958476085542956) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 7896161338824648720460) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 134706147213416) (lf 14430134467) (lf 14430134467)) (node (lf 3522869) (lf 7453250300183650320406) (lf 3522869) (lf 3522869))) (node (node (lf 117110136283269) (lf 7896071253637961613364) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 125358956118106) (lf 4362543157) (lf 4362543157)) (node (lf 15504007331) (lf 7453232278088559411208) (lf 15504007331) (lf 15504007331)) (node (lf 3342703) (lf 747687705076613156) (lf 3342703) (lf 3342703))) (node (node (lf 2214846487) (lf 109958276907062) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1130514566540247052) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929895) (lf 693631313797922828) (lf 62129856929895) (lf 62129856929895)) (node (lf 918836587893719098) (lf 909828285167910968) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 2483134469) (lf 864776897476165660) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 119859653066816) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 137999850209318) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3449251) (lf 7010591491709087449108) (lf 3449251) (lf 3449251))) (node (node (lf 1695883) (lf 109962706092076) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 8486529206778466173004) (lf 132504104607917) (lf 132504104607917)) (node (lf 1540295949585891398) (lf 666607513789169672) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3211591) (lf 891795194960723990) (lf 3211591) (lf 3211591))) (node (node (lf 1543675913) (lf 7896161325630509187124) (lf 1543675913) (lf 1543675913)) (node (lf 34638576050203) (lf 15301689444) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820014244) (lf 7231979435594699227144) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3187075) (lf 8781505953182282924068) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 14227767350) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342661) (lf 1130514567077117972) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454063665) (lf 6789149493632830849036) (lf 62129454063665) (lf 62129454063665)) (node (lf 12886007872) (lf 909834882237677636) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 581639) (lf 954848890023739420) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 112163608428616) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129756131049612) (lf 138000521101360) (lf 129756131049612) (lf 129756131049612)) (node (lf 3490073) (lf 909808493958610964) (lf 3490073) (lf 3490073))) (node (node (lf 5436088337) (lf 117659287601196) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 117661971955796) (lf 12550824083) (lf 12550824083)) (node (lf 1761481) (lf 6789077433839769534472) (lf 1761481) (lf 1761481)) (node (lf 3391829) (lf 747687700647411744) (lf 3391829) (lf 3391829))) (node (node (lf 85232590831888008332066826) (lf 9150566944242804670516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 1130484879457419272) (lf 106115691405487) (lf 106115691405487)) (node (lf 1071983720075411622) (lf 5682263784414951669772) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 85771235967004) (lf 7231979452087373643814) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 55528894341157) (lf 15435874358) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 137999044313114) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007267) (lf 7231979437793722482700) (lf 2007267) (lf 2007267)) (lf 1035944471856726100))) (node (node (node (lf 106507) (lf 1116978477548781596) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 9150566955237920948296) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 1130514569895690302) (lf 62127843418185) (lf 62127843418185)) (node (lf 3522857) (lf 82470351667222) (lf 3522857) (lf 3522857))) (node (node (lf 12013723795) (lf 954862082686631988) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 981902373625217110) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020317460381850) (lf 74772159660040) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375461) (lf 101162049536032) (lf 3375461) (lf 3375461))) (node (node (lf 1286173) (lf 1035930175722176566) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 1130514566271811592) (lf 12953567408) (lf 12953567408)) (node (lf 7047258185) (lf 6124994649384040972300) (lf 7047258185) (lf 7047258185)) (node (lf 981883684142137396) (lf 828759095439196208) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 88859811120685952352403462) (lf 9150503897146556252218) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 138000520839200) (lf 1646665) (lf 1646665)) (node (lf 2007253) (lf 6272586620770541846548) (lf 2007253) (lf 2007253)) (lf 16644137080))))) (node (node (node (node (node (lf 548875) (lf 8855211860285916020764) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 117660227125306) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 138002265882656) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147447) (lf 7453178241490100633620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 810742494550982700) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 9150611991234194735176) (lf 3154468903) (lf 3154468903)) (node (lf 12396716465226405969936) (lf 1130512371275055172) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3391789) (lf 6789140491931134230550) (lf 3391789) (lf 3391789))) (node (node (lf 1220629) (lf 98963160481844) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8855464093750886432854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761439) (lf 6789140484234552836104) (lf 1761439) (lf 1761439)) (node (lf 3539301) (lf 909834881834975264) (lf 3539301) (lf 3539301))) (node (node (lf 1279039888305635348) (lf 900825483422728246) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 1103463281961631756) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 7453160222693544607756) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 12080701492) (lf 7305766438277950718008) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1597579) (lf 7527109337371195686940) (lf 1597579) (lf 1597579)) (node (lf 3825606665) (lf 7527172407557188288576) (lf 3825606665) (lf 3825606665)) (node (lf 50032947060803) (lf 1130496976098770982) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007277) (lf 6789140490831622602772) (lf 2007277) (lf 2007277))) (node (node (lf 7527046280383705464964) (lf 102266124582956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 8855392030659290234956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 6051162634893771505672) (lf 1744981) (lf 1744981)) (node (lf 3440955) (lf 7010591492808599076886) (lf 3440955) (lf 3440955))) (node (node (lf 7822230220957683957892) (lf 7527172400960118521908) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532537) (lf 1080983764853407834) (lf 532537) (lf 532537)) (node (lf 1603338648727339076) (lf 8781415865796572561416) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473779) (lf 7010555471708161441828) (lf 3473779) (lf 3473779))) (node (node (lf 10671579287) (lf 963882476215304246) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 134700106776596) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957436235982) (lf 855760899175350284) (lf 131957436235982) (lf 131957436235982)) (node (lf 102263641948218) (lf 7305793463174249873470) (lf 102263641948218) (lf 102263641948218)))) (node (node (node (lf 11074084997) (lf 8412616103305648078876) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654346) (lf 9150666030031676768320) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921925) (lf 1130511270018580522) (lf 44535388921925) (lf 44535388921925)) (node (lf 3244301) (lf 8781478922788425629716) (lf 3244301) (lf 3244301))) (node (node (lf 1695903) (lf 7896161321232462676012) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 8855473095452583051340) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134423) (lf 7010429355525432049672) (lf 14430134423) (lf 14430134423)) (node (lf 3457353) (lf 1071939182069088278) (lf 3457353) (lf 3457353))) (node (node (lf 2214764553) (lf 8855392017465150701620) (lf 2214764553) (lf 2214764553)) (node (lf 105015911211163) (lf 1117019159479009382) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808136231) (lf 7453367386077380771848) (lf 61029808136231) (lf 61029808136231)) (node (lf 810733704162213916) (lf 8781415882289246978086) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 15235063971) (lf 119853881704502) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 1130494776001740822) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175186096) (lf 7453250294686092181516) (lf 16175186096) (lf 16175186096)) (lf 981894679258415176))) (node (node (node (lf 1122313) (lf 9150548916650155622428) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 8855392028460266979400) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 1130507972423172152) (lf 5436465223) (lf 5436465223)) (node (lf 3440925) (lf 6789095455934860443670) (lf 3440925) (lf 3440925))) (node (node (lf 96766755176584) (lf 125355869110316) (lf 96766755176584) (lf 96766755176584)) (node (lf 11363446580124630417428) (lf 119860995244116) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16711852233) (lf 675614716265152520) (lf 16711852233) (lf 16711852233)) (node (lf 3359063) (lf 828753594659684384) (lf 3359063) (lf 3359063))) (node (node (lf 120407194837147) (lf 1035926877456089140) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299262110) (lf 1130493675550572552) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66527500755045) (lf 6493920523659648335884) (lf 66527500755045) (lf 66527500755045)) (node (lf 981879286095626284) (lf 909818391173873702) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 125906229502117) (lf 16107044918) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486189767) (lf 1130504671874973722) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023635) (lf 6051207677487115059220) (lf 2023635) (lf 2023635)) (lf 119856096428122)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084360458003596869660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 9150566947541339553850) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 1130496975964553252) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 765693303332274196) (lf 16712130791) (lf 16712130791))) (node (node (lf 42334217805837) (lf 8486313016404165951532) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 138001997692998) (lf 5704933395) (lf 5704933395)) (node (lf 3309873) (lf 738672809240461334) (lf 3309873) (lf 3309873))) (node (node (lf 46732801187861) (lf 8486340042399976734772) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 126458199326806) (lf 3825655861) (lf 3825655861)) (node (lf 6913040483) (lf 738665112659066888) (lf 6913040483) (lf 6913040483)) (node (lf 3457383) (lf 111057654333472) (lf 3457383) (lf 3457383))) (node (node (lf 86321998758028) (lf 1080969471201902646) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161584323) (lf 137998104789004) (lf 14161584323) (lf 14161584323)) (node (lf 16175177933) (lf 6125012663782550487052) (lf 16175177933) (lf 16175177933)) (node (lf 116557561364534) (lf 7453367412465659838520) (lf 116557561364534) (lf 116557561364534)))) (node (node (node (lf 7158066364012550996100) (lf 9150422815860589019164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786848202788) (lf 109964048269376) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 99739700883462732043010058) (lf 1130504672680280102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925761) (lf 738671709728833556) (lf 925761) (lf 925761))) (node (node (lf 1187979) (lf 8043645201829859950636) (lf 1187979) (lf 1187979)) (node (lf 7583703085) (lf 8412679180088710447180) (lf 7583703085) (lf 7583703085)) (node (lf 1531270608053633044) (lf 7231754255613330292744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277119) (lf 828744801788035094) (lf 3277119) (lf 3277119))) (node (node (lf 5838921751) (lf 9150485879449511854132) (lf 5838921751) (lf 5838921751)) (node (lf 12886417588) (lf 131956025983066) (lf 12886417588) (lf 12886417588)) (node (lf 130307497681061) (lf 8781442887394336833544) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375481) (lf 7453313358275015016484) (lf 3375481) (lf 3375481))) (node (node (lf 1302679) (lf 1117004865827602486) (lf 1302679) (lf 1302679)) (node (lf 117111478853827) (lf 1130494775867523092) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407076245678) (lf 76971182915596) (lf 131407076245678) (lf 131407076245678)) (node (lf 900825483422728203) (lf 891817186803892286) (lf 900825483422728203) (lf 900825483422728203)))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 7896125307828606435400) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 138000118644778) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3162383) (lf 855765300040679444) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 8855392013067104190508) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 9150666036628746534988) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 666607518621007880) (lf 16577650887) (lf 16577650887)) (node (lf 3457357) (lf 828746997589868570) (lf 3457357) (lf 3457357))) (node (node (lf 1261038684136980500) (lf 8412679166894570913844) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 1126004372998013082) (lf 136354877866086) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 127008828350631) (lf 891787499989942280) (lf 127008828350631) (lf 127008828350631)) (node (lf 900805696709787676) (lf 7010591501604692099110) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 12013887651) (lf 1035953265466703926) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 1130504671606538262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974899) (lf 8781442889593360089100) (lf 974899) (lf 974899)) (lf 1117002667811340360))) (node (node (node (lf 79174032212100) (lf 119857237147676) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577741) (lf 963880278534307912) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1130514569493037112) (lf 7449731143) (lf 7449731143)) (node (lf 3277089) (lf 792716001010778134) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 11543593004) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 126458065109076) (lf 101716973740181) (lf 101716973740181)) (node (lf 190221619183690) (lf 738665108095631368) (lf 190221619183690) (lf 190221619183690)) (node (lf 3359067) (lf 855780690384781344) (lf 3359067) (lf 3359067))) (node (node (lf 120407194820755) (lf 12080463924) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356162593) (lf 1103478674856214536) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584161895) (lf 7305577262904345001996) (lf 7584161895) (lf 7584161895)) (node (lf 11543863340) (lf 7453313361573549899818) (lf 11543863340) (lf 11543863340))) (node (node (lf 1026919682631049378) (lf 8855301948771138011194) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044291) (lf 1130514567479771162) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056371) (lf 6789077440436839301140) (lf 2056371) (lf 2056371)) (lf 15436177510)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (node (lf 3825524745) (lf 1035930175990972474) (lf 3825524745) (lf 3825524745)) (node (lf 12101532530700077006856) (lf 1130504672546062372) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2039929) (lf 882786895388737556) (lf 2039929) (lf 2039929))) (node (node (lf 86321394720901) (lf 864785690750533676) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819243183) (lf 9150666034429723279432) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1130534361910591562) (lf 14295916739) (lf 14295916739)) (node (lf 3424565) (lf 747680008495218710) (lf 3424565) (lf 3424565))) (node (node (lf 99516339626117) (lf 7379562419573154644020) (lf 99516339626117) (lf 99516339626117)) (node (lf 466999) (lf 9150666042126304673878) (lf 466999) (lf 466999)) (node (lf 15369789635) (lf 6789149491433807593480) (lf 15369789635) (lf 15369789635)) (node (lf 3457387) (lf 6494001601647080685604) (lf 3457387) (lf 3457387))) (node (node (lf 10537304204) (lf 954873077803057206) (lf 10537304204) (lf 10537304204)) (node (lf 15235342531) (lf 1130500272888872972) (lf 15235342531) (lf 15235342531)) (node (lf 15906480301) (lf 7231817308207136849932) (lf 15906480301) (lf 15906480301)) (node (lf 9329000502) (lf 891813886658396216) (lf 9329000502) (lf 9329000502)))) (node (node (node (lf 2483101701) (lf 7896071240443822080028) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 112163071557696) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1130514568285077542) (lf 120410416455883) (lf 120410416455883)) (node (lf 3252619) (lf 747678908983590932) (lf 3252619) (lf 3252619))) (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 8412697194487219961932) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295802005) (lf 8781280757807751200776) (lf 14295802005) (lf 14295802005)) (node (lf 3227973) (lf 7453367393773962166294) (lf 3227973) (lf 3227973))) (node (node (lf 117657878806662) (lf 8412634130898297126964) (lf 117657878806662) (lf 117657878806662)) (node (lf 16644571321) (lf 9150621013826612281444) (lf 16644571321) (lf 16644571321)) (node (lf 1099008066820260004) (lf 828737103596027912) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473785) (lf 7231979450987862016036) (lf 3473785) (lf 3473785))) (node (node (lf 1335331) (lf 116555346772022) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1130504671472320532) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584211025) (lf 738667311682322444) (lf 7584211025) (lf 7584211025)) (node (lf 1035933476740448320) (lf 7453376426261984362564) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 73735) (lf 9150503880653881835548) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 918844282260521032) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886822541) (lf 1130507971886301232) (lf 130305886822541) (lf 130305886822541)) (node (lf 3293455) (lf 882786897804951572) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 8412679162496524402732) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 963886875604074580) (lf 12148170915) (lf 12148170915)) (node (lf 1761493) (lf 6124994647185017716744) (lf 1761493) (lf 1761493)) (node (lf 3244369) (lf 909811792090497050) (lf 3244369) (lf 3244369))) (node (node (lf 50031738724379) (lf 117659824472116) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 136355548954736) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805189808295) (lf 74773770665992) (lf 135805189808295) (lf 135805189808295)) (node (lf 1026906486276390940) (lf 828753596270444582) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 3557138469) (lf 15301640246) (lf 3557138469) (lf 3557138469)) (node (lf 8412670172896167501956) (lf 137998776270870) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1666396739890462770) (lf 828739302619283468) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 112159515033676))) (node (node (node (lf 109960827576454) (lf 8855473069064303984668) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062946280693907596) (lf 8412697192288196706376) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695943) (lf 138001058168888) (lf 1695943) (lf 1695943)) (node (lf 3309863) (lf 891795194289324054) (lf 3309863) (lf 3309863))) (node (node (lf 12013707411) (lf 864790088797044788) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 9150666041026793046100) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698569931) (lf 855758700152094728) (lf 14698569931) (lf 14698569931)) (node (lf 3490139) (lf 855785088431357984) (lf 3490139) (lf 3490139))) (node (node (lf 8043618172539944263818) (lf 900822184887795766) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691389105) (lf 1130507969201946632) (lf 106115691389105) (lf 106115691389105)) (node (lf 7584161893) (lf 8781316788803793485836) (lf 7584161893) (lf 7584161893)) (node (lf 918833289358835764) (lf 855777394668585002) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 1026919682631049348) (lf 900822187169611834) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 137999715434528) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224480056518695862450) (lf 675621314945531924) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 16107233392)))) (node (node (node (node (lf 1335431) (lf 1035913683047727132) (lf 1335431) (lf 1335431)) (node (lf 7046832165) (lf 12483117114) (lf 7046832165) (lf 7046832165)) (node (lf 13490495625) (lf 1130514568150859812) (lf 13490495625) (lf 13490495625)) (node (lf 136905708437688) (lf 81370840039444) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 112711552835717) (lf 1116987273641377836) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 8043735291414593568844) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 138004682096744) (lf 14430134419) (lf 14430134419)) (node (lf 3359031) (lf 8781415873493153955862) (lf 3359031) (lf 3359031))) (node (node (lf 810733704834072708) (lf 8043645206227906461748) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 1035947768177016922) (lf 4362543157) (lf 4362543157)) (node (lf 1035953273856082082) (lf 747672311913824264) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3482023) (lf 8781397866791225835556) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 1080973869248479286) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1130534357749841932) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 738667307118886924) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 954865384912748602) (lf 909828286778523704) (lf 954865384912748602) (lf 954865384912748602)))) (node (node (node (lf 4630618117) (lf 105563585773596) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 8486529200181396406336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300426) (lf 1130534359494672422) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3514795) (lf 7231952420594004721684) (lf 3514795) (lf 3514795))) (node (node (lf 1302663) (lf 8412634126500250615852) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 1026932872340865100) (lf 132503030833297) (lf 132503030833297)) (node (lf 1540295949585891350) (lf 6051198663690790535176) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3227975) (lf 891795196571336726) (lf 3227975) (lf 3227975))) (node (node (lf 3825393685) (lf 8043735278220454035508) (lf 3825393685) (lf 3825393685)) (node (lf 1414164371814629402) (lf 9150666049822886068324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 7305766411889671651336) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 882795693897973796) (lf 3219847) (lf 3219847))) (node (node (lf 87650737709102135901454371) (lf 981902372551442486) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125908377215173) (lf 1130534358286712852) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507192107185) (lf 7010510422517748121612) (lf 132507192107185) (lf 132507192107185)) (node (lf 12886040640) (lf 107759119499332) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 1122439) (lf 8855392004271011168284) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 7896161336625625464904) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 134701986414640) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3522841) (lf 8781559987581718446100) (lf 3522841) (lf 3522841))) (node (node (lf 5436219409) (lf 9150566939844758159404) (lf 5436219409) (lf 5436219409)) (node (lf 837768498751226002) (lf 8486484175180238897236) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 2040023) (lf 7010438362724686807048) (lf 2040023) (lf 2040023)) (node (lf 3424597) (lf 828752495148040224) (lf 3424597) (lf 3424597))) (node (node (lf 85232590957989897477251082) (lf 119858847760436) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405471) (lf 1130485978969063432) (lf 106115691405471) (lf 106115691405471)) (node (lf 1108012517094375590) (lf 666609712812425228) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 10470088732) (lf 7305766428382346068006) (lf 10470088732) (lf 10470088732))) (node (node (lf 99517413499043) (lf 131948912394294) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 1130493676758532122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007251) (lf 855760901994168332) (lf 2007251) (lf 2007251)) (lf 1117009264881107028))) (node (node (node (lf 221195) (lf 10469851164) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 119860189937736) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 138001460625470) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195179) (lf 1071939182068498454) (lf 3195179) (lf 3195179))) (node (node (lf 14161207443) (lf 963869282075590708) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 8855419057754612645974) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794263) (lf 74773770272776) (lf 1794263) (lf 1794263)) (node (lf 3391845) (lf 1071957873766367264) (lf 3391845) (lf 3391845))) (node (node (lf 18143888236565) (lf 102261695397942) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 137997836746760) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121098345) (lf 6272568601973985820684) (lf 8121098345) (lf 8121098345)) (node (lf 98965375500340) (lf 855780693203468336) (lf 98965375500340) (lf 98965375500340))) (node (node (lf 95668720124038) (lf 112162668904506) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535120453701) (lf 134702522892320) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007221) (lf 6789095454835348815892) (lf 2007221) (lf 2007221)) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 286739) (lf 9150359765465805717532) (lf 286739) (lf 286739)) (node (lf 3288653861) (lf 8486484160886587736122) (lf 3288653861) (lf 3288653861)) (node (lf 57729259986953) (lf 16844980256) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798679) (lf 693635711844433940) (lf 7986798679) (lf 7986798679))) (node (node (lf 1400971) (lf 7084360466799689891884) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 125357748158536) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 138001863278660) (lf 1728595) (lf 1728595)) (node (lf 3440941) (lf 7231862349700968775702) (lf 3440941) (lf 3440941))) (node (node (lf 3557007381) (lf 1080962874132054068) (lf 3557007381) (lf 3557007381)) (node (lf 93696104703966975552176150) (lf 9150611998930776129622) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14698602703) (lf 7010501413119470108680) (lf 14698602703) (lf 14698602703)) (node (lf 3359079) (lf 107757508788256) (lf 3359079) (lf 3359079))) (node (node (lf 1279039888305635340) (lf 918839882200645686) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 1130484879725854732) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 675616915288408076) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 12080734260) (lf 855785089639366712) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1335443) (lf 8043618171436002656284) (lf 1335443) (lf 1335443)) (node (lf 7046897713) (lf 7822320312737077985344) (lf 7046897713) (lf 7046897713)) (node (lf 58829979623499) (lf 1103478676869480486) (lf 58829979623499) (lf 58829979623499)) (node (lf 16779215084) (lf 7010501419716539875348) (lf 16779215084) (lf 16779215084))) (node (node (lf 7527046286980976582794) (lf 7379562415175108132908) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 9150539935839179931724) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 6124949611188743929864) (lf 186922681647172) (lf 186922681647172)) (node (lf 3473723) (lf 7231952421693516349462) (lf 3473723) (lf 3473723))) (node (node (lf 954862087519248516) (lf 7822320306140008218676) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120705081) (lf 1117012562409242714) (lf 8120705081) (lf 8120705081)) (node (lf 1603338648727339044) (lf 6789194527430081380360) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506547) (lf 792723701350400036) (lf 3506547) (lf 3506547))) (node (node (lf 12819095707) (lf 1026932871938015286) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 137998641659924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131957436235950) (lf 882782497342226444) (lf 131957436235950) (lf 131957436235950)) (node (lf 102263910383674) (lf 882809985938522174) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 13221568645) (lf 8486403079600620503068) (lf 13221568645) (lf 13221568645)) (node (lf 837764100167843978) (lf 131954281152576) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921869) (lf 1130512369530224682) (lf 44535388921869) (lf 44535388921869)) (node (lf 3260685) (lf 7231979442191768993812) (lf 3260685) (lf 3260685))) (node (node (lf 1695919) (lf 8043735273822407524396) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880016) (lf 9150621000632472748108) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761479) (lf 7231790284410349322248) (lf 1761479) (lf 1761479)) (node (lf 3490121) (lf 738675003700281370) (lf 3490121) (lf 3490121))) (node (node (lf 3825475605) (lf 9150539922645040398388) (lf 3825475605) (lf 3825475605)) (node (lf 102816351084699) (lf 15435907174) (lf 102816351084699) (lf 102816351084699)) (node (lf 108203214782563847118798886) (lf 882780299124572168) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 837755301926486044) (lf 6789194543922755797030) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 11476983971) (lf 1080983764853276726) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 1130496975025029142) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175169712) (lf 765688909446594572) (lf 16175169712) (lf 16175169712)) (lf 1026930675532202056))) (node (node (node (lf 73733) (lf 117658213859356) (lf 73733) (lf 73733)) (node (lf 130303739125901) (lf 9150539933640156676168) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 1103489673193881656) (lf 7449747535) (lf 7449747535)) (node (lf 3490077) (lf 738672804677025814) (lf 3490077) (lf 3490077))) (node (node (lf 1204243) (lf 9150620983040286703660) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 9150611997831264501844) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040009) (lf 675614717875765256) (lf 2040009) (lf 2040009)) (node (lf 3408215) (lf 855775192826560544) (lf 3408215) (lf 3408215))) (node (node (lf 102814874558611) (lf 8855473082258443518004) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565935485086) (lf 1103473177297993736) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731273498697) (lf 6789068428839538032652) (lf 57731273498697) (lf 57731273498697)) (node (lf 1026915282369413164) (lf 1071947978162110502) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 125905692565637) (lf 16643981366) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 1130507970409906202) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023603) (lf 6124994653782087483412) (lf 2023603) (lf 2023603)) (lf 1080983766665396314)))) (node (node (node (node (lf 1106053) (lf 8412526031313100505116) (lf 1106053) (lf 1106053)) (node (lf 3825606695) (lf 119859250413626) (lf 3825606695) (lf 3825606695)) (node (lf 57729796874249) (lf 1103478676735262756) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130775) (lf 792714901499150356) (lf 16712130775) (lf 16712130775))) (node (node (lf 80999653353768227677749252) (lf 8855247897879028072492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 1080973869248757832) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1130534361642156102) (lf 6107619411) (lf 6107619411)) (node (lf 3326257) (lf 6272640665065582018582) (lf 3326257) (lf 3326257))) (node (node (lf 99516339626131) (lf 837768493851426868) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 1080981565830152278) (lf 3825655861) (lf 3825655861)) (node (lf 7181475939) (lf 8781388844198808289288) (lf 7181475939) (lf 7181475939)) (node (lf 3359083) (lf 6979977248) (lf 3359083) (lf 3359083))) (node (node (lf 10537353364) (lf 1116998268757737526) (lf 10537353364) (lf 10537353364)) (node (lf 15235326147) (lf 1130493675819008012) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 6272586616372495335436) (lf 16175177901) (lf 16175177901)) (node (lf 117657073008694) (lf 882806687403638840) (lf 117657073008694) (lf 117657073008694)))) (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (node (lf 10920940896786177097736) (lf 8043699256020504772672) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 99740291179273090748661770) (lf 1130507971215212582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3187075) (lf 6494001592850987663380) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 8412580083304722071596) (lf 1187975) (lf 1187975)) (node (lf 7583834161) (lf 8855401037858544992332) (lf 7583834161) (lf 7583834161)) (node (lf 186922681532436) (lf 7453115184498247565320) (lf 186922681532436) (lf 186922681532436)) (node (lf 3350935) (lf 8781478923887937257494) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 109963242962996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261812) (lf 136354072559706) (lf 136352328261812) (lf 136352328261812)) (node (lf 125909316706469) (lf 7010591485112017682440) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408249) (lf 828752496758816804) (lf 3408249) (lf 3408249))) (node (node (lf 1564831) (lf 13690830902) (lf 1564831) (lf 1564831)) (node (lf 125907571876035) (lf 1130496974890811412) (lf 125907571876035) (lf 125907571876035)) (node (lf 1974385) (lf 76972793528332) (lf 1974385) (lf 1974385)) (node (lf 918839886428602432) (lf 909831585313407038) (lf 918839886428602432) (lf 918839886428602432)))) (node (node (node (lf 11074183301) (lf 8412634117704157593628) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 8043699260418551283784) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 1130534359763107882) (lf 130305886871749) (lf 130305886871749)) (node (lf 3211535) (lf 7305793440084505690132) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 9150539918246993887276) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 131955086458956) (lf 3959857203) (lf 3959857203)) (node (lf 14430036119) (lf 5682272789415183171592) (lf 14430036119) (lf 14430036119)) (node (lf 3490125) (lf 855768595756744730) (lf 3490125) (lf 3490125))) (node (node (lf 1261038683465875464) (lf 963869283418030132) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1126002723126591642) (lf 1117024657037197418) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 135805726941383) (lf 8781541966586139164680) (lf 135805726941383) (lf 135805726941383)) (node (lf 918820095219302428) (lf 7231952430489609371686) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 15235113123) (lf 125351439925302) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 1130507970141470742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811091) (lf 7010591487311040937996) (lf 811091) (lf 811091)) (lf 13422878792))) (node (node (node (lf 900799099506311300) (lf 8855464061865049227292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 8855401035659521736776) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 134702523088952) (lf 13893198023) (lf 13893198023)) (node (lf 3326241) (lf 828744798566613014) (lf 3326241) (lf 3326241))) (node (node (lf 5570224147) (lf 9150666019036560490540) (lf 5570224147) (lf 5570224147)) (node (lf 99517816152213) (lf 1080980466318524500) (lf 99517816152213) (lf 99517816152213)) (node (lf 190221619183642) (lf 747672307484590088) (lf 190221619183642) (lf 190221619183642)) (node (lf 3391835) (lf 96762392346656) (lf 3391835) (lf 3391835))) (node (node (lf 120409073868947) (lf 9150666023434607001652) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592305) (lf 1130500272620437512) (lf 4362592305) (lf 4362592305)) (node (lf 8121032807) (lf 7453151215494289850380) (lf 8121032807) (lf 8121032807)) (node (lf 98965375074356) (lf 828755795293700138) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 1026915284114751620) (lf 9150449853951027707962) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023109831) (lf 137999044706330) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859795) (lf 7010438369321756573716) (lf 1859795) (lf 1859795)) (lf 1106026)))) (node (node (node (node (lf 1597573) (lf 900805692213346332) (lf 1597573) (lf 1597573)) (node (lf 7046897703) (lf 9150620990736868098106) (lf 7046897703) (lf 7046897703)) (node (lf 13490512069) (lf 1130507971080994852) (lf 13490512069) (lf 13490512069)) (node (lf 8121032761) (lf 891794094777696276) (lf 8121032761) (lf 8121032761))) (node (node (lf 95118293082253) (lf 954857684640120876) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 131954818023496) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 16845176912) (lf 14295916691) (lf 14295916691)) (node (lf 3473717) (lf 6494019608349008805910) (lf 3473717) (lf 3473717))) (node (node (lf 117108525670533) (lf 7527136372163099492404) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639543) (lf 131955757547606) (lf 8120639543) (lf 8120639543)) (node (lf 15369789603) (lf 7010510420318724866056) (lf 15369789603) (lf 15369789603)) (node (lf 3211631) (lf 6789149506826970382372) (lf 3211631) (lf 3211631))) (node (node (lf 1302559) (lf 1026930672914726966) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1130507969470382092) (lf 14161633475) (lf 14161633475)) (node (lf 1080994217999302828) (lf 7305604284502109274124) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1105974) (lf 891813888269008952) (lf 1105974) (lf 1105974)))) (node (node (node (lf 4630585349) (lf 8043645193033766928412) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 116561118134336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982156300482) (lf 137999850012710) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 3318163) (lf 6494019607249497178132) (lf 3318163) (lf 3318163))) (node (node (lf 1302667) (lf 8412616112101741101100) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 9150566957436944203852) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098995421161226388) (lf 5534689829625983565832) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3342661) (lf 882787995705966614) (lf 3342661) (lf 3342661))) (node (node (lf 117658348609670) (lf 9150503893848021368884) (lf 117658348609670) (lf 117658348609670)) (node (lf 136352328261812) (lf 126459138850916) (lf 136352328261812) (lf 136352328261812)) (node (lf 1099004218327990436) (lf 828737105206640648) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506553) (lf 7305766427282834440228) (lf 3506553) (lf 3506553))) (node (node (lf 2617548835) (lf 1080980466318344246) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 1130507970007253012) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584210993) (lf 6272640659568023879692) (lf 7584210993) (lf 7584210993)) (node (lf 105562445267008) (lf 891820483728162884) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 188423) (lf 112160655638556) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 8855355999663247949896) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129756131049668) (lf 1130512369932877872) (lf 129756131049668) (lf 129756131049668)) (node (lf 3326223) (lf 891794095449096212) (lf 3326223) (lf 3326223))) (node (node (lf 5435957257) (lf 8855401020266358947884) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 8855401042256591503444) (lf 12148170899) (lf 12148170899)) (node (lf 14430150857) (lf 6272568599774962565128) (lf 14430150857) (lf 14430150857)) (node (lf 3342673) (lf 84667764310042) (lf 3342673) (lf 3342673))) (node (node (lf 50031738740763) (lf 981883681927544884) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 1130480481410842632) (lf 34638576148511) (lf 34638576148511)) (node (lf 1108016365720846534) (lf 1071931485487693832) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1035913685531148316) (lf 828753597881057318) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 6778363941) (lf 1080990361923141686) (lf 6778363941) (lf 6778363941)) (node (lf 1630279) (lf 137998776467478) (lf 1630279) (lf 1630279)) (node (lf 2023669) (lf 828739304229896204) (lf 2023669) (lf 2023669)) (lf 13691314252))) (node (node (node (lf 109960827576452) (lf 9150620974244193681436) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062944631225090188) (lf 981894677043822664) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 1130511271360757822) (lf 16040714439) (lf 16040714439)) (node (lf 3408169) (lf 909809593067241494) (lf 3408169) (lf 3408169))) (node (node (lf 14161191059) (lf 900818886352879668) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 131955623329876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14698569883) (lf 882780298318970888) (lf 14698569883) (lf 14698569883)) (node (lf 3318163) (lf 882806686598234144) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 918836583665713206) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115624272048) (lf 1130511267736879112) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500738633) (lf 5682272791614206427148) (lf 66527500738633) (lf 66527500738633)) (node (lf 954862086377865268) (lf 7010591507102250238000) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 1368103) (lf 109963645616186) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 137999849668640) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2040053) (lf 6051225691885624573972) (lf 2040053) (lf 2040053)) (lf 16107266160)))) (node (node (node (node (lf 1597575) (lf 1080949679992520732) (lf 1597575) (lf 1597575)) (node (lf 3825508361) (lf 9150666026733141884986) (lf 3825508361) (lf 3825508361)) (node (lf 110514207752328) (lf 137999715794980) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056411) (lf 6125057704176870785044) (lf 2056411) (lf 2056411))) (node (node (lf 112711552966797) (lf 11543167020) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8412670172889455689804) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (node (lf 3522871) (lf 7010555464011580047382) (lf 3522871) (lf 3522871))) (node (node (lf 954848892909928580) (lf 8412580087702768582708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466997) (lf 8855473103149164445786) (lf 466997) (lf 466997)) (node (lf 1876069) (lf 8781397851398063046664) (lf 1876069) (lf 1876069)) (node (lf 3359091) (lf 6789167521225479897124) (lf 3359091) (lf 3359091))) (node (node (lf 2080595991) (lf 1117002666804314166) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1103464382010146836) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503516619794991923246) (lf 747674506507845644) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 963872584167505978) (lf 101162049732664) (lf 963872584167505978) (lf 963872584167505978)))) (node (node (node (lf 4630814725) (lf 7527172387765978988572) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649251) (lf 125357211287616) (lf 102816082649251) (lf 102816082649251)) (node (lf 981896882577490058) (lf 1130500274902138922) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3547567) (lf 7305739396888977145876) (lf 3547567) (lf 3547567))) (node (node (lf 1433735) (lf 8855355984270085161004) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 8855464088253328293964) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104419007622332438) (lf 6124985639985762959368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293511) (lf 8781541974282720559126) (lf 3293511) (lf 3293511))) (node (node (lf 2214780937) (lf 8412670159695316156468) (lf 2214780937) (lf 2214780937)) (node (lf 1414162721943142426) (lf 131956697071716) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029942616135) (lf 855758701360300040) (lf 61029942616135) (lf 61029942616135)) (node (lf 3416479) (lf 1071946878650482724) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1117010363385823286) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 1130488178931875862) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175186156) (lf 7453232280287582666764) (lf 16175186156) (lf 16175186156)) (node (lf 918844284475113544) (lf 108858631127110) (lf 918844284475113544) (lf 918844284475113544)))) (node (node (node (lf 1237127) (lf 9150539909450900865052) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 8043735289215570313288) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756131000460) (lf 138000521297968) (lf 129756131000460) (lf 129756131000460)) (node (lf 3195163) (lf 81370840432660) (lf 3195163) (lf 3195163))) (node (node (lf 9731940489) (lf 119858310889516) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 981901274113589332) (lf 1482805) (lf 1482805)) (node (lf 16711868617) (lf 7231799291609604079624) (lf 16711868617) (lf 16711868617)) (node (lf 3473749) (lf 882795691481792544) (lf 3473749) (lf 3473749))) (node (node (lf 85232590957989897410068490) (lf 8855464075059188760628) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 1130488177992351752) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108016365720617126) (lf 6051198665889813790732) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 10470121500) (lf 855775194034716710) (lf 10470121500) (lf 10470121500))) (node (node (lf 125905692565667) (lf 136347495776310) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 1130494776270176282) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007219) (lf 909804097522712588) (lf 2007219) (lf 2007219)) (lf 14228185172))) (node (node (node (lf 352267) (lf 9150666010240467468316) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8486529204579442917448) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 138001460822078) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260715) (lf 6125057705276382412822) (lf 3260715) (lf 3260715))) (node (node (lf 12013756563) (lf 981883680853508148) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 9150566962934502342742) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794255) (lf 6125057697579801018376) (lf 1794255) (lf 1794255)) (node (lf 3424613) (lf 882809985133166624) (lf 3424613) (lf 3424613))) (node (node (lf 18143888236557) (lf 1080966172666970166) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953518256) (lf 134699302060040) (lf 12953518256) (lf 12953518256)) (node (lf 7584161865) (lf 6493929530858903093260) (lf 7584161865) (lf 7584161865)) (node (lf 1080962875944468532) (lf 8781505959779352690736) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 1035923583015338118) (lf 8855392020763685584954) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 138001057775648) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023543) (lf 7010456383720266088468) (lf 2023543) (lf 2023543)) (lf 7379472334386467536924))))))
set_option maxRecDepth 524288 in
private def p32627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e45e150ef8b8e16a2873c13916b540fe02f903ea1bb43bc5fc50a7835e429a86bc2f103d5429e85390d5854641aa853c1f521ee23a40cb903501e6004c042861f0c4205d402e90a691d301740cb9085002604c447450a7a0d20652474d0d7177e06645e0462f832e2fe40cc819b17c2414c5e341f5854e00be832807900b20a0c85380d921f243f4474808101561934317864121ba00bc0208045008e42040fa90d5040e2e3c60c84490125435687390d51725437687c908580ba4212474d0f900ba419403c80590506188430f88e91fea43ec20d807500e602c405980df008a0d945cd90dd06d601ec34648e980ba01e484790650c46187c2f485e10ac223a487f8089088210f400b838b20d2117a87fc213192523a602e86230c3e02d405d806d002e010402280472102117c21f90df21ba23a287ec46708d611b464590fb8c3e3fd464850f980f243de1088213170143d609f8bd2a1e704fc5e850f18c3e31247fa8c46a1df04fc5e350a780f24194853821116c143b60dd854503f5437686e8c1ca1d3081c1088b64a1cf094c1278c0ca14f017402c82830c42429c03680b10166037c1b29081171a301c1b581f500f61a341278bf8a14f01143acc20717e919a60d5805f099604da31ac61f16f63fd45bc4079a0ca0a0c847862121ce01e431a805f03560d841b4836b0172031c14d8c250262414c5ef8bf70332196430f802901e211045d6818f186a05f42c18759015619343178669036518d6847807921ce2f1431a819b17ed01e6310807900fa01fc5ef8c25034e429a873c0cb01aa2da402e90e88c6b423c5e2805720ca196414180ab0ca218d435e8bf700ae196409f813916d22eb402e804300e6106c20e8fdb186630c405880b518760e0c873853f07c143ae2c18c348cb3187c235846d186a3fd4619412f80ae02ac32c812ea1d303540678b6920ba2e42873c61f21cb12e428550e381ba02aa870c7410d41437e2a0854519194376125824d03ea312286dc0c506d1436630f8ff51915435e0cd819f17b543561268b8ea1a730d42a28c88a1a31cf432150cf8c3e2f7c5f685451fea2faa866d0a91915432e8548b98a193149c830c5d520c21bea863c04b0141431639e867ca15311d485450c3833205fc05580912183193439d8640a17f020c02080a0a17b188450c50bb80be01bc85cc0410086064a360c46b08da322231cc6c1015618e432b50b78ca202aa85ac0ab07ba1944859c72b0d7942c602c805b186542be238850aa15b315c855c545070e0f82854c61f09a5429e81a829b214b009c12444d389a6142a851c61f08d611b4850cc591fea315a829c08520a51a3606e84670d1918de31b80aaa13342642338b7ca13f010c03646598cb21cac3285099850642645be868d815616e431bc655056218dc346509d8b062f4a84dc07d00fe2f8284cc0dd01aa2df284bc29f212b01840fe46618e321982849c29f20d5424631081c70491423e14f90898c424222846c62106ea0d82845c295211306bc1b45087818602f48205085a09201b2841c73d0cbd4206311862104ea09e4043829b20f941fe13c907d8382092283dc5bb193941e639d86b8a0ef1cf432750758c42187c839c08502e94146828817f01062e72838c62106c241be1b4829506fd41b605882c0a0d718841b4506981be01b2833c1a72069419631081af20960da4059829f052a30f46308211040e2e0c6119063808a01b2830c7410e3d07d6310808703e9417e0448fe8a0bb010403647118e7e1c4282dc0f1026141663109057852a0da2829c6210c3e414a0fac29b048907b60f6801503e9415620e903ca0a703e40bc505182f605f40bf8bbd173a413e02480a0a09b323c7fa8c94a097188405e80bf06d141263109047816202cc1b4504580c2410e14f9041837e07f281fc1ab026140f602e8072a077188c2f485d9008a011c29c5039802e00ac0f5503781c60b1281ac6210c3e40ce042817886c718a4478436186c6030c1b0469f8c420a8c2d680c506c918fe31f869ea04b409435050318392072c2fa463d8c7a1cda817c09908bd06160aa8184a05b1cbc349c73f0d2540ae30383d9097540a67f6802ca04f012c0f7469d8e821a72812c7410d21408e24584a8a04304b418247238e46175280fc6650dbb1ccc36e461d8bee187232dc63d0cb51bd62fb860d0c3a0dd42e246a98dea1be4354501d8db21bb63a086eca0371bc427750198976109c31dc6e909da18ec37850178976405636c86e58e821b92809c10705c54046310834b069a0b6412146958e661a52807c37b201b0afc15b80c8a017123c2775009839e0a74121500781320642802c12d0979400e14c8242a00316441e184569fff12242534ffd802600a41e64ffb838607041a74ff986960d3c04381c10536090a7fbc05d01c601b27fac08908de0e442204ff3823a009c0f8434f8c420d3a7f8c2d305e53fbe05d80c100593fb60e181c50be93fae031846f07e13fa623884409fcf0bc408e4fe58b7e171c7f1c2971fc311e40644fdf81ee128a7eec46309013f6e02e806c9fb318845114fd78c4228727eac05d01c601c27e9c73b0da116ae14b85aa9fa307a40f0802c9f9f1cbc37ec73f0df93f362ca86269f97109c2794fc9820205ca7e3c5ef0bca15742ab82a103f93f1624a8497005908160e382990409) (ReplayFast.packedGroup 6 0x11b48934bf5835208645f8820b04220bfc3108bfb17ea452e19d8982a29304fc8a3c1af18011c8639f87210ba945160dd833b2287092c11b51298c3e18848948353141d450630f8a3aa27f084410c8c5e9fcf013c7f3435986760d6288ec0c3016e18840da81bb223944f629e85aca277313c6298c22a27316b46305137850e09f462a51358aa616b2899c13f17ed44c61478c4ea25f41048438c0ca25b04fc602512b8a7a07fa894c61f1395449e6028ff518052fd65fc8c5317e9448e09f8c00a23f315417f8bc8a2171884883c29521f941f688c89eaa0ef003405590770c6130463108c11187e021c83e5103852e16a287fc2970b59431e8638bf298a7070462950f9888230723c9c05f0f25431e19d8c4ea183110462c46b58e561ad284fc1c104e94246041862104be0912816d02d2221421686080aaa0c7193c0554fd38156120c7e9864ca0970a5c2df5043987e0cec62a5041810e08e281dc0e10581314e310808704ba091a5e6c0f1207d2e9e19d81589747018435049cf80fe08da487c90f0155216e2d087f18c4616fa3d2d03501e606523cac291049108e631082388d471cfc3514717a06a03cc8299107174205145e0468180ba447a324c6810dee19221aac08301c209a48634239838e0a641244175820e042c42d402f8bb217b401783512232446c3f787a504720dec0ba8ba3031e21f45c580e1020e05144b68b5f20c60bda0bac02f2232446c1a8823906f61e947eb861f0c4202141aa8717035205d40ca80e10f2a273c8838b5a8f2b00bc3d2823902721c5e0d490530e2d0d560d4905306aa1c5e5d080852232446c1a8837b0fde187c3108175206a065400980e100da44da33cc29303f90d5682982ff21fe446488d835106f60de418487ef0bb217b435082f712da0d5447681d521f10d563f786a105fe0b44153911922360aec5a88355167607642ba82e1045a167e34b84238e3a19e21aac5d90bd2188c29a42398f4a00bc7eb87ef2232446c1a885d90c3e17b4310879506aa2ca43f987f106f62f6c8298bc105fe2fdc149820321221a840fe853d17f20bdc5fa8027005606d44b681d502ee05e44768239032a031415d809f0cfa11042d48acb0e7a301460484230e2e167a4e7c7ef0bb217b42f5806d008a011c81d82f7096e273c48289b503b2042c5d547958f2a1e9401787ef2232446c1a8861f0c420dec5ed8ba720a62f0409d8b6101c601b45dac013008206540bb47a586261e92487c7190ca51e96017911922360d443d28bbf121e2d7c02e804300da262e071837a921f04fc5ed48e9816202f484f47a580be03c43c9c1ad026118f631e86e08d430a4c820402f805e44a2189c0f3025706a481a402f805e1884189890f12fa0c541b086a10f26069c1b4829f052a04ac825913b18a6081c60a412b8c4200bc4be8313062a243c1b087a50d4204ac3c9c6211746063c08388288d4343ec5f2908d11d10c4e310802f12fa17642f686a105e60bd4898879306262f9c82589ea8f2718843d287a722651a86310802f0f4a1e9c89a91390bb217b417b8621005e25f43d2836102564212017c621225644b43c9898b0d4241245da8375179a414c87d81a720ce0da400982a300da448c8838b61033604e40178cc0979b262c1ba88e9a1120a7c15188e900f12ed6350912d0f2617642f68bb5120a0bcc17a9131009e43ec821910317be2f8c10a8ff716bd2ed6350831f179a2ed45ff46a1a25a44ac8859125225a1a844829127225d1a86184912d0bb217a431182cf067a1a843a0869105c2074c0ec8535139d449e1789126a2770c54616504ba0960dfc8388295034e06ac5f28bbf05f641045ef48e997c608445af88e9005d01e603c8c28a25f17b42ec82f70c3e18845f38c17010a03cc0bb9035022a02f4058806d16ea088c63f46ef8e7e1bba896c2d1225617642f48623148644bc5a98317227625b419e86a10e821a44896513b8fde1fcc2ec85ed226244d417b9085025644e689391248257414c3108375034e419c824836900260a8c03691230256441c0178b6ea2472f048919137828a2d72842cbe717462f6c0a28b5f008a421289ac10522662f9c824912317b604fc84f8b5ea267187c31080f321f605dc81a9125022a02c4600806d027e2dd2898c5d90bda44c2897c2d1062a44ba898cc6517ca43ec17a512fa256290c2ec85ed0c420cf435087410d2244bc6328be5034e43ec1b482f5053e0a544b68c2d18a6081c170512f8bb217a4311832b12da44b617081d303b214d459d512b8c420dac1b09129a24a2f9c042861f0c4206a40bc80f3224f2edc09c8c008e631ccc398512597ce414c5e75123a24606ac829813101e22e8a891cbbf21f62e825e6cbcd20a62f9236dc73f0db52ed60a0813917ca43ec5da5121859e0b8a88fc0e3213d44761248c42a2330dac88c8fd6a23718844f5911993c20d4c52151178c5a2d4288ac6230b85444e3148b50a2230b3c170510f98f611ac641510d810a18841238245004e030c81a510b86f2262a884c62b16a5414e0d29052a20f04fc09d8ba6a20b2f842c18beca2072f7c1078be4a20304fc5b550a7a14e01e41519088a1ff04e45d650fd834e0da285fc0df217d43ee0799066a09f02c405b904e971743ec87e8b8702fa2e2a87ec18302fe2e8a87dcba717b606045c650f99756)) (q (ReplayFast.packedGroup 6 0x15148b18c4aa2df31346278087047230f489d916e825f142c07682ff097204ba8c7c405193144ee6278087047230f4105913a989b11e48ca9041054244d42d48c47233616bc8c78c4d0d72101c39d86d10906312a8cac61f037211e4285918d232e4654263919ba33232242318c8aa33311a42328c90a32f0a041458c28a32b06e48c681a100fa015405586510e561af48c791930c3e11e428584b9034201f48549195184a46245e351958c460a748775193986646461088c56a31f187c0dc84790a1612e402a909d070e0f841ed853d080a16b414e8c4aa31b187c23c918b8a1617a42f082970b5a131c2ae518981da0bfc09751878c4618848c2c5b90b8628828c1d15d22c9460629f8a14a2ff15848bec545142942461489090a2db06e482c4425a2da023c212815382a600322dac0ab0c9a1cec36884050b6a120a8bdc0b5058d45e6619853f187545de0dc8621185e0d941ba8bf7029630b28bac38b22e7038422f4c83a0ca320a8b8cc3d22df0844630420380c2080a8b6c031012545ae1b48c7aa2d314fc6495167992a17a42f086210ac2434c50c516388c601541c39162a2cb01548b1c40507b945865cd82751143093c450512b897204ca005c055036a002c0dd83dd225630d28a7c0e10b8d44e61518368a2471884043829d049200ac30f84730881443e2ae85aca13b1884624808704720a741248c350382413e1058c1c97eb44d464541b983721a8606980d7180d06e65fa81a9018a030c30f86a103722fac7fa913522712e8619d815e83732e8435081a917ea410484d8197018a030c02a861f0c4206bc0d68ba7229e06e484e8ff5209e448c32f873d0c9e443c055512382b60574076833b179d06e68a781af17421a8430f8621209e06e48918ff5221f443c8a9c33b141d448e64786c103fb119c86c41b9a09e453c06180c517ea1a840d78ba7035a2e840fe81a92082426c0cb80b100aa187c055864f0e7a197c33e86c9228606e47fa915301da057c19d9122a2a72f3c5e9842b086506e663c833b0371453e06180c517ea44d484e51439812320c828833b0496057c0038236a203195c05550f58676437631090c097431a845fa80c50186187c0d781ad174e2e8484e8ff5226a43cc09f90dca1e72f642358bd2a13b06b48794ba7974e0a1c1448c79226a320a5d3d0411886311c89a8bfe97432e840d681af0d4206a45fa90412136065c06280c300aa187c055864f0e7a197c33e8ba71fea44d482790f502b2001c076823d213a2f6287ad04f035e0cec8a98c00a09f2fd4820910117f12e9e5e88c4718f203b45d34ba1835a2e848a7904f21bb449c604504f8d42413c233846b21b243d2827d04d08c63262319c72b0c652e860d681af17ea41048a78ba117732ffc8b04ba1835a453c0aa817b0d4207f40d48bf52082426c0cb80b1016e015430f80ab0c9e1cf432f867d0d9243740dc8ff5174230248a38c050856160c217823b0886023412580a717192e860aa817b035a07f40d48bf52082426c0be817f027e2e845c48355228506e60bd8c0302fa05fc5dc8b9906aa413c0dc8c1aa1bb2fd482090dca1e71a84879514f97ea1a8406280c3226a43ce8798c02a09b187c8264c8d8b5244d42d78c8d229e322a8b0cc430512320a8afc4430879450e5e38b891786413c0dcc1b922851a863508bf507ae030c05e85e90bc2155c101515d8a7a080a8adc01503fd44e65fa9041035244c6017910517e510ce2c1843297ff0a1c89846a18d4211940d6915b180d1a8606280c30b5216bc2d6853d17ea06a4820909b032e02dc02a861f17fe1a846268c97050e101405591390ca211fc39584430d7a10f41ee83871925456e09f8bd48d43015405b80c5032e2fd482081a92136030c2d6853d17fe101c89c81fd0b5216bc05e848304461a8460f51398c3e1b5436b872b0d5e1af432b83dd01560e041c38287088231225ffd13917fe300262fcc5f07bd2ffe0fe908d03562ffc0a18bc0a27306bc8a9512f87ba317e35c873b0da2120a0fec1fd18be31540d58bfb027e2f2262fc1fd018a030c3118c5f214643bc6304c5f97ea41040fe8c3f03522f8c19d80c50186187c3108c5f18ae3fd462c913518c243062c18a1c88570a1c19d80090016057c215823c98bf06a45fa9041213607f461f8287032e015405586510e561af406280b70c3e317c203912f07ba0e041c390c0a25f0314061853d0a7e44e287cd1550b510dbe31c83de83fb07f45fa908f18020dbc5fa9041211e07f40d4862117b62fe41bd9087867627c21b7cbf503fa423c1b78c0083fb2fd406280c322aa16a4847915b03fa0db464185b318fd07f68aa8bf5018a030c2d4908f06f6456c15690410352188c310908721f22fcc62788a104e606fc5fa80c3017a07f287ccbf5018a030c05e80b70c3e086c0fe912f223600ac0df858321f1456e5fa9155211e0dec523836d210f2fd410d90868d831b046478469192945660d68bcea2af1934055510197ea410403281ad22022f1a8aac6230b8d454e0d6813f179d22861b6833b1141421e8438c16a2a344dc1408c42a29f103c241514d880a120a8a4d149051a0a3c6175149987a0a2c6414bf597ea06b45e2821917ad44ce5ec861f0bd21784310823d142a19f42b0873d1fea193c5e9846b01552fd609f913317ea4522893c61f08d6) (ReplayFast.packedGroup 6 0x2c23a803118f20d941ba8c03029631aa018c00b006231f48c88c5b211e084461b51918372031c310800b006231f41b28375180e31c60a58c70a1bb194439586bd0c9a1cec368840522c6151461485b58b72120a018c00b08e2031c0dc862122d616d400584791906437401845b588c201f40058479190600c4144805502ae16d2018c00b006241048478c42806311e4018800b190611c423a84610bd217842b0862f22fe055c8c4d0bd0a8a461c614517fa342190e141828d185118be61f803584223092018c0c7001606e4310803120820da46214031801611e4641847108ea118403e80550bd217842b080311882190c01a9091184a0a348ca862f0c7100d601a81991719190e311808b088e116c3214c41a1a642f2321c62113f900c60058461018e01f40dc862102ae05543218031006a4244621836506ea2fe40a58c40806b002c23c8c8308e211845c980351721190e0058479190611c42308c49186a00d61468034806300c422380910c861cf4369828ea2e70bfc86cc58312f93f7623a8c8a80171a84005423980c20a4c0644153992232642c1815283fb17a42f091a682a70f5c2f485e10c4245fc61b400b8372002c21084710472054c0fe913521b227ae311846722de41320fec61f08e23fd40dc8c3303fa3f748c841fd884207f20a9c2390372002c238862308da119464c8153054244d4877415388e206e47ee81528473187c0dc800b08e2142c25c808908820e2c1c0843d08863fd411c8287034201f402a80ab0c9a194439d872b0da21af44f58c8521b2102c23e51358112187c220838b003e10f4311829322e60322643d18509962f424f5c055051e0f6c2008c86801706e430f800b08c2142c8cc89eb098e322288cc2a1226927ae11c800b2332118419d846b08c610a44f5916905422fd24f5c621037211844f58fdd231230f417f897c93d70d44310911906f627aa8c7c36d13d53f762f485e1052e16b48cf855c801708e40dc861f00163f7487a919d19113f760058239050e01f40d080550156193439d86d10372187c11d850b097245a464691a91fba461464490a917a532361508c8ca2d3187c0dc823b22d2142a7eec61f037208ec28584b904720a1c03e81a100aa02ac327873d0cfa0cec8d481bb047a109c8c291891fba44fa866d0cd17a93f7614b8fdca313323c8548bd8a30b068403e91889fbb0154055864d0e761b447ee8219192d3f7630f81b90476142c7ee85af0b5245a62638c8e847711d423c8c8e801708e4143807d0342015405586510e561af40dc861f047643d4005850b097245348b483dea29b1014648400b84720a1c03e81a100aa02ac327873d0cfa08ec87a914d00c21664328872b0d7a0cec3118621018e3244202800b046e092c8c7918518b1463e202807d03420154055864d0e761b4405a80c7058a456e2d78482a29b08ec11c90f5186a0864649423b8c4645348ad823b192a11e48b7c2a121dd08ee11c828700fa068402a80ab0ca21cac35e864f0e7a19f432f81b90c3e10ac11d80c70542142c25c918f07b5456e8a691a304720a1c03e81a100aa02ac328872b0d7a193c39e867d0cbe193439d86d1067610ac8b7815382a630da8a6c239050e01f40d080550156193439d86d1234a0a4c11d8c9508f216a42d7914d192108ee0308239050e01f40d080550156194439586bd0c9e1cf433e865f0c9a1cec368833b0372187c310842b225a10148b1828f07b614f42218427088e12e48ad87a70476142c12580b508f202945ce51a587ae17a42f091a5192a11e48d3c297221d469611c828700fa068402a80ab0ca21cac35e864f0e7a19f432f864d0e761b4419d842b22de44b414b8c98a2df06e402a861f080a0a3c1ed8427097208f428581bb08f230f2896c1b900aa187c618850b09720f8429e85ad193130c623c8c98851f101423e4239834201f41478421047230c4891912d03fb07f4826512d88da119464c4c31884243c42328c4a8473187c0dc84710a1612e4044844107160e040158ff506a20154310912d0472448c1249149052202ac328872b0d7a45c48c9805507b60f842008545186144b630f8471011211041c58381087a110c21090f1188a469c20086b90e761b4423e8c4a851f06e4626916f051e1b0423590a9225a43ca147d16f051e068403e81b900aa187c055864d0ca21cec39586d10d7a46948208c4922ba4674623515da08245746258c3f0b7245328d3c1b900aa187c28584b907b61014625515d852641040308c4b22ba458a8d2d16f051e06840978035234a469c8d4c1b90c3e467461951a78372187c8ce9190a34b0a3c0d091a1a342468e61a821118b1468603e80550156194439586bd0372187c1c391a11852468c063850b09720f6c2028c36a347021c31082490382086c60551a180aa02ac328872b0d7a15148b181538422316a01ac08700fa015405581b90c420a446299091048a092412581b502a6467c01a8c88a33f187c8cec475084b131c28540358c9e1cf4318864d0e76190403e805518362e6401a842482a701f402a80ab0c9e1cf4318864d0e7619048ce8035041630d45c8838702a54676327873d0c62193439d864100fa015460e8b8f070e00c40a9c153011d04be147807d0342015405586510e561af40dc861f189230948ca8c47215211d40978bc6a32b))) (q (q (ReplayFast.packedGroup 6 0xc14981b90c420da432b8b9900060a4c7ee8bf5193231f232bc003052606e431083691732000c1499041001601f40dc805513ea195c5dc80ab0c9e194439e872b0d921af463e8ba1226a19648a68387086644b232bc0550b5a312c29e8c7d0cae325c1438407216927d6001904100fa015423c8bb90156193c39e86c9173211e4001800b00fa27d42388c31086632425ccc003052606e460d8003052606e431083691732000c149807d037201546428ba70156193439d86d1191a32648cf8c789933410400581b90c3e18842859169226a321c19d8a090b06467c6444c87898e311a642cb9900064104005807d037201542028c85177202ac327873d0d922e846218c83086644d463d4ba18ca21cac35e864f0e7a197c001800b00fa06e402a861f0a1612e489a83db0cb200245d04c858006317e20281b900aa187c28584b918bd2e660018293037218841b48b9888670e1c2194b999732321423a8c78990b000c8208b990016187c310915318d711d46234b9980060a4c0dc8b99183706846354b998006410423c8bb9001601f402a80ab0c9e1cf43648b99190611c463d838719092e66001904108f22ee403e80550156194439586bd0c9e1cf432f829300c2002c4fa833b02be00248c149f588e21966328872b0d7a193439d86d1208244ec8ae8c4885131934018873b0a7a1b4414440318ca21cac35e864f0e7a197c8b19165006231ea001c1b90c42415c0018c7d0006002c0dc861f13ea46345cc8c8b1fea42a487991690cb20bfc4e54b9988da32624fac1a1000601f40dc805513ea46348a480ab0ca21cac35e8c99217a46a400189f5034201f402a81b9231a452405586510e561af464c90bd0c3e142c25c9185219927d6005861f0bd2178423a847918623f745cc8c3688631514591400380061184232846708c627d48264003800630bc00581b90c3e10c428589f51906443c30f85e90bc20f5c5ccc5450ac22c8a218c00b00fa11d423c847118f2320c63d8545070e458c64286bb07bf1cf436440038372000c232846708c6463482640038372187c001850b231a452426383de8857021c14880c887bf187c0dc850b0972463403e81a100aa02ac328872b0d7a04bc6438c32851f022421e412f80aa10141ef40038342002c03e805508ea11e4238914901561934327873b0e7a1b443648003186630d461e838723120a3a001c07d03420154055864f0e7a1b2433e864d0e7619042388475018e02ec0058621025e101411d8c89183610c4216858300062e62097c07d03420154055864f0e7a1b2433e865f0bc211e42f484750ac211c4060800b025e322460d842b085904be03e81a100aa02ac328872b0d7a193c39e865f001606e430f8621025e0cec0af8a0701ce0024076854507b644ac5ec412f80fa068402a80ab0ca21cac35e913b025e15146299163209d464e07080c8a31718840438245228b0af40644c85886610b4621844721222e5a5cccc47212209145cc824b0125306e14580b5017601f42218445088e32145cc9091009a311c8a280a48857068403e842b188e082c6298c1aa31310cc2239187984a42445c8515b8a8632721efc3d707b60f7c1c083872332434c64a509d972e424462150598a7a0a268ad85a680630684005807d00120e1c0af833b2139002e3508031211e002a018c2890c3e06e4018850b001641642639192a2df188c8b5c2a321dd002e144861f037200c4285800b221f131c63c49f58c3e06e48c5428980160a244fa908f18f931c6311916e93eb0a244fa8031001601f402a8c71190611b485e86430d7a1cac32880ab03322fec1088bf6886f0f5c21b4c7185120f5c018800b0bd2178463e82a3221d195e1c083872332324221bc5e90bc2443a144c9f50c3e06e4018850b0972002c03e805508ca101421b904118be320c8478c4318aa0a242dc84830dae1abc32b80ab02ae461a62fc2a118bd10de202846513ea187c0dc80310a1612e4005807d00aa301c641864318e2055c05590dd086d31c62f083d70bd215848c44c07880a015462f82a3185e084462a49f5801627d46034c6b8c4206641b48c00980f31f4603908d18e127d66358293037200c489a800b0c4245ac00580550062187c0dc850b097231ac149840518be320c232807d0c420e1c1ed86b90d7a1cec39586d10ca211f42238427234202ac0ab84db13e94686820828917261fcc8bbc0e10471317e23285a90b5a16bc29e8c5e98d70f5c018800b00fa01540fe8c8308da31ac8bb90bd0d7a1cac32880ab0332301a85ec46d07ae187c0dc850b0972015485e8381070e4664869914d07bd466630f9195811211028bbc28d186d42f6236861f0372142c25c805507c2151461b4c6b80160f5c01881fd190611b430f81b90a1612e403e8055080a45dc21b8c6b0a8a465414480ab03322fda635c0550062187c0dc850b0972002c1eb81fd190610148bb843708da17842f4856100fa31ac85e519587ae187c31090d30a8a02242208c2500561e5221bc46d07ae187c32686510e761cac36886bd08fa0f6c1ef8443070210dc8695177880a002c1eb803103fa320c236861f0372142c25c807d00aa0e1c1ed86b90d7a1cec39586d10ca211f42138fd718d7055c055827b051a45da018c00b08ea00c463c8c6b18ae423c8c8c211186531ae0dc80c70c42) (ReplayFast.packedGroup 6 0x2f1409d8bac8067187c3108085037205e407980e700aa06ec006803304222ec2144c03500062f8c1148bf0806f44dc8a88c3e806b000c0dc861f0c4200d45f39125010a190a01ac4330372187c3118035006e410414982890476022421e844122ea08e201bc035000606e430f8621006e0bf40448ff508822fac014817885fb00dc219803503720bf414482910c3e188404281b902f203cc82983010c72187c3108085037205e40799053000600bc2c186a08603187c3108085037205e4079905313d50bf600181b9233e2faa01bc433229200d400181b900aa187c310850b097210c42108089087a1104221802b00520e041c5903517d22fcc5ef90cf006e100423683e10d721aec35f873b0e7a1bdc35986310cea0ea41d38795000600bc287805521362f840dd90ed001a0864105830105fa12348644431837210cc38b800317be1b2411d42898c3e1884317423b800644c201ac035018e02ec001802f0372187c3108c3108e22fbc64881790b06009c1248c4a806b00d406380bb000600bc0dc823b233e11c42188583191100d606380c1017610cc001802f0372187c31087a120a605e401380f304922ffc14481ff0a7a11c450380348513188406380bb0c3e06e40bc8027049203cc8298003005e11c41448a0783462f645e989f58b062f1a144cbff000600bc01a87e7051215144f5cbd901af04ec5de403581ae118401a86398c722f4a3f3cc4f0a8a30923d0c003005e2fcc3d090410fcd1e860018bf3005e2f7c3d087e788e244123d0c0030d93314c1058bdc8d43134c5e346598516309232bd12517ce187c31080850372190e0bc80f302762eda219c297000606e430f862108f210cc5f7862f810a41d40bc801b01e618bc064443388f2000c0dc861f0c42190c219911917d6021483a8179047203cc31746438d4211e41eb8c5f03f918e609d8bba8c5f03840ca45b5a0a62f1c30f8621010a06e40bc80f309a704ec5d7443383724632218c0030372187c3108beb188e42940bc40799892314c60e403580aa020431c9162801730bc641861f0bd217842b08c790a8a2c72001c069000500268949140800f428c6304003800601e4003800b211e0022005c035000f001c63e8003001644a41bd9140851343ac61e4079800e000c62d403583724352003c003001606e430f8621000e1184232846708c641344f5916f006201e47fa90a918f630d401a8c4c80f311948c8403597a60cec17f89788063187c8504007800600d4003908f051200261088078800f000c31180350b86002400581b90c3e188414480310866410421880070b72282c19d8c870a15001e01a843320822ee403e80550016002400186230b860a2421881a10156193c39e867d0cbe054400344338512002410891a88863187c6418c79188616e47fa89f4800f313c863800680630a240018623006a170c004800b08ea00c464742898006002462b84750372187c21240358372188489c8003006a04be23c8c70806b00240dc861f08f200d40d0819f18f2134c5e74035801204bc32b80030c46171c03e8055001204bc14080ab0c9e1cf433e865f0b6a002409784790b520a7401a412f8006315c23b9119227e30a2004c0030016187c2f485e10c460f5c00485c3025e423c8328561006210c4614412f8006188c00485c3001604bc8208659051206840188c828513002409790411772002c00186230b861964317840500fa015430f80ab0c9a193c39d873d0da21b241448c83188616e421987e708fe457c63d4289801204bc8208bb900fa0154055864f0e7a19f432f864d0e761b4400580030c46170c32c8405051216d619d8006851316d4627412f8006188c00485c30c5e002c03e8055229204bc05581a1190600c462a412f8372187c328872b0d7a439409740318b72190a004c62f0006188c8b580030c5e31c40dc861f0012068428584b9180d0026202800300fa015401891370156193c39e865f0cfa0024144833b0caf084461742898006188c2e38006801301f402a8003226e02ac328872b0d7a193c39e865f0466002c0dc861f0c42410c3d0815f01ce002407683db22562f22018c003051200c48cb827f185d00c6144862f00fa0154055803522460a7489e80308513000c62a8c3f22460a74144462f8006002c30f86230c5e410423c908f0b86196432b81a11906310c23885b913eb31ec2c18b248caf002c001862f208211e484786230b8619645dc840500fa0154055864d0c9e1cec39e86d10cbe19f432b8007067616d46414007801601f430f862102be282c00382ad046d196630f86212086283a32bc6230b86187c61f8c4f0b722cb2317c0030016188c23c85c30c5e068464186430b72195c62a46438c3e2cb2317c0c7037218841b4800308f2190c317823300fa015405583d70bc217a42b0800b0cb208446178c3d08e20cec86e8c408cb30f5c2f085e90ac2187c3108c29208631842a28a068c87452432190648c5f000c06380bb0c4211e43178249005601f402a80ab0c9a1cec368865913ea45fc1088c3c93eb101430f843f088611fc2dc91708cb330a41058c108caf06e4063906a85131014001807d00aa465c14480aa800706e400186570cb227d40dc919f191527d632c846108d244d4648465988c211942338463209a446489a8c888caf000c14981b91836)) (q (ReplayFast.packedGroup 6 0x2ac327873d0cbe05640bd8179014506d605880bd000606d417f905d16b906d60dd8059018603142d6853d032e187c3118621001a25f44bc81fb08ae10a433a804d0dee1954055807708323f52094c0b1017a000c82e8b6a806f188c310845b032204a419d800d036a0bfc61b8bf7006e2e420dac62117822f5401b8b888253312c5fc8c2517262f1c223817f05fe206201bc17f088e2092006c61f0c4225f44bc842712ed002e03e8001032e031485881fd0d82452401b8c7b185e320c63c911d070e04a45e780ed0016160c621909d18a6305c01d800d0c621cf432780ab019a451a005c5e1185e03140fe8c8318f215140018b750bd21584310800b142a055443988e9031d04a60949158806f178400080c503fa17a42b08037186a325486981ad086500de00080c503fa17842f48561216201f406180b70c42035c21e80370466314c84882450492064412581b505fa11046198bc517ee461c605838701da05fc01d80cd001a0a24047444185fe2f0c1068bd685fb0bf48bc90df05fb187c310897b1386055440e40378bc217a42b08621006e0bf46198c2518760cec2c19180887b17842f485610c3e188461e8bd9191e0bfc64e854312f6270c86381552122064440e443397a60bfc4ed42fd85fe0bf419d8bc6806f188401b823b867643620cfc00316d60cec11d40d7835a00060008003033e2d7a000c0010006067c5ba400180fa035c3108001010e0a44122824b2122314c0d0819f0006055c5bd419f8002021c3108291033e09220abc003170611ac5b4805902ad06e63148b2c833f038c0cf40d78c42000404382910492000c0dc80b501ae067c5af40d7800206e423b80b50c42021c14882490006035c0cf8b74837318840438291049200748c585a881af01f406b8001010e0a4431082450496424462990b1233606e40fe80b50c42021c148819f04910a2631986448373000c0ab8b7a833f00740aec01500d9055e0018b6916fa2d945ab828b0076111c0689085012500062f485e10c42000406b91310342067c63d8c2f1886320c5e790a90b06158463c800b0a8a055c50a40d782ba2f9c0d180d7177d05760d0819f01ae2f3a000c61f233a06e48c691310bc2000c2f486210ac200045ba8c7b185e31e4641805d01c615142c1815d001500062f0918d0bd215840dc91310002188419d8289186a2f4c64a90d305fe25ea144c1b9231a44c4000803121360a2217ec62105fe2f445ec843122f90a2619d828905fa0c0687a8c3c85fb42c40dd82ff17a22f045ea8bd90862151406d9132851317842f485610c4225f44bd8583187a456c647423b800618845b48b5d22e62e0a0dcd18d0002310c6128bc705fe467c01b417988ae106403840378bd2178462385610fce276a000c0d72262000401b415d942a055443990b900d900de30f84cb0a15000601b80d72152000463d833b22cd00062f080d70bd2426c01b8179215215848588461016a00c43108001185e31e40698c83070e151405585830ca2002c50a872b02aa1af443983dd07f642ea000d0b108c202d4094861f0c420cec0dc80011412160c60480db0156193c39e865f0cfa450c0ae41b982a64332000c33b216243d423080b500be30f460481bb01b602ac327873d0cbe19f411b823d0496109c8288159000203ac8618bbd173a01248344179800617a42f0862116d22dd45bd8b830676160c854856122fa2de206bc479215207f206acc9101b63012069cc7d01b6300203bc00316c2036c5be4037989200dc627846b184a01640018b6b01c6017c018909b17f201dc06980ab019a41745c940d3989e11ac61280590c3e194439586bd2152142c62384b9070e1f9c1f0407797f23124627846b184a016401880770156036c6254077989e11ac612805900062dac07186510e561af463583870fce312c1ee83fb07fa311402ac04700ed00de0018b6b01c6017c14b847903fa16b40648011004201bc1f38132806b0104834403180620a1c1428c2e806319646214003800600c40dc90928063034c219916d0007000c018865680671184234911918f100c601a8003006608ec8208037051200c40ce830120a62f6a018c61f1fea022421080030372015431080d7209a00c45f590f101aa05e403f8029088210fc23084430156322c32685b90e761b4424040d78c3e02240dc862101ae0bf221bc5b908fd0bf600181b900aa187c5f1909b17e6035423680ab0ca21cac35e847123320e041c58be9080243941ed428988e631c211dc0350066187c04481b90c4210cc06bc17900523fa2019c0330512410411d861f0c4202140dc817901e6414c31c80330512410411d861f0c4202140dc817901e6414c001802f2082035a144c0350866187c3108085037205e407990530512084417e443380062f8c1088bde81af10c4269858301ad10c64fa8bd8874f316461f858318c1034e0dc8716806700d423c8c7108f200cc069808520a606e430f862102f203cc17e84790c3e06e401980d3010a414c310817901e6084401a8289979204ec5d840d3800606e430f842517d500ce23c803518e211e41449053060200d4069861f0c4202140dc817901e610dc14e80330c710c060d1819d1781034e06980d517f500ce1c384690102465c30f8621010a06e40bc80f320a60154055864f0e7a18c42da803305fb) (q (ReplayFast.packedGroup 6 0x2c4006407381e623a481a403580520f4a019c6210f2900c602180850c3e18845da400d832a41d2003c027025500060038bed00024104898803117d60e1c23482a117ce2f84143909b17de2fc42018bdb00b6067406d80ab0c9a194439d872b0da21af482c83dc800f00cc63d80012082310c003812f1906160c600800316ea018401a800c8067001c1bd8001208218840198c59180a31241b6908680df06fc0f740338002001c1bd8033208201bc06a833b01a60184036861f016202d428584db00e5035631185c302f230fa069c61f0c46188402180412172011c5c5845d104e20a4213882480df0004003812e806741040018b6f025e0bf2003c06f000200cc001800716e901be037800316f60004019800680df0004019806f000f188c2df800680df41040018b8321ea2daa019c001052611e401885a90b5a16bc29e806f18f600cc63e80d318f231fc02d8387080644ba037c001052611e42d485af0062410484d81a100de312464880d51912324c143805b08ca100c7e9406f800200c4820909b052611e42d6853d034201bc06bc0e300c2057433c406f80062dac03b8b7d16f22e04143846300b60e1c20190b4806311dc88c40078016038c149904100c2188c162905d04ed0006003800117c62f7c1098bf0800f001c000837b180200c46418c550c46170463f85b306e6291a018cc55185e00c41078c64806f01740228070806311e41bd86230062030c87740318c3e142c26e8334800f00041bd8007006230d462c8c0506da06b40cf8bd28063001c06180b700020dec0188621035a00dc122812904c601bc5fb875917f501be1258009232e068403e806f06da036488d842901ae054c5e280570b6e18da0a9c20713220bfc5e140d782b230f2037cc29223e0dc44c8403786f6465c310803700de2fdc5fc8c0917820bfc11d406f8012068403e836d01b2446c214843100ae02ac32987190d5a01bc2c1819f184901be0d08c3d189e0bfc1ac40378c420e9c821907c800f00041bd8031232e068403e80030c3e001c5bd8c3518b23254602836d006e01bc6028b9b032205fc41e403798b230141b6837b0c42421c624400780020dec0188037000e054c06b800300f22d820cfc2ff1321035e8cb836d033e30f431185c301ae30da0cfc36d034201f430f819f036a01be02080df00de01640438621018e091412582630d1a081c60f41b5834201f406c805908d602ac328872b0d7a0db4001861f036a142c25c918516ba42a48558b78836b021c0018621018e09141259098833f000c30f8b830082037c03780870c42031c122826302b3081c6114153a32e068403e861f032204a4063850b0972054c5fb8c09224e2e3402c80cf015646143288bc10e5642a435e90ab1805054e0d0807d06da03640ac8b9102fe1d240a94159834201f402c815302fe2e74235918501562e2432890cb0e560e1c2a286bd07c1054e30f8158800f465c6148bfb000e31840cf8059034201f430f8b95019a02ac328872b0d7a04a4063850b097246145e490a9215904a604386230c4241fc122403780020dec0189197034201f431182a505120bf402e80370106037c06484750b8642c40bc833b02a604a4327873d0cfa06d40dd8300836b188411e858318120db483d89ec82f3313c5fc8c4b06da035e2dc8a46806f0004018837b0512188c3108275032205e40da800100620dec144819102f2187c01b81bb00b20cec8cb81a100fa11d411b873d0c9e035c0a9c153191508de19d807d0cfa43d411b824f173905e68cb8c2500b205e217ec0030c422e0c5b58b610b060cec8c74289987e43d46304031800200c414e8289018a43e2144c623010e0a7431082450492070413c801d000611e406480df16de07ee00190e916d100c601880c5018616a40009154836b2fdc4508b9080630004018800316f6187c1bd8c05036a037c020847900df142c02e806e836b312462c86230c4245820cfc00300f22dba0bcc1a100fa187c61f8b9317f205fc067836d02b306cc41d88370cda10a448741578ca602aa094c46321c501e6020805d20d100c6000803100ba187c03c80df008211e4285806f89b601ba06bc4630156037406d8bfa80f3187c23c80378a16132c01b4031a32e068403e800316d22df45b58b6f00b2037423180ab0ca61c6435681a10006187c5b0836d08f2142c1ac82ff09962d72000c00117e22f7c0018b5f041a002c5ee400d98fa31ec3118b9708b60644223817f10a100060008c7f185e000c5ba820d182e002e0228ff68003000461a80d717a60bfc00580791925002e310914a8003188400080c3016e0034124802b048a092c8488c530bc200c4005807d032e031405e85e902ae156420d83f2801b000406b80310016067c310803702520cec86085e90bc2156431185bf0c4230f45ec8c9d05fe25ec006897f08ae15ac20c8974806301f40008197018a030c2d6853d006230d46498059051606b45e980ed05fe01e419d81bb03f619d433986f70e56301433186ab02b206c41ac4079841a01e2018c001018a030c2d480b1017a02dc00186230c42035c0188c5321220914124845b057600540c88179088201b45b44179801200340aa88228063035c000800b00fa065c05880bd016e000c3118031006e04a419d81b5178a2da461b8bf700ae03b4020846301b6) (ReplayFast.packedGroup 6 0x2f043b882cd05c61a643318083010a1f84096879f09fa408c3d14bc180420044195811d17821de23f0cde11ab205fc6f147798e3a0c2419580b90046425426e82d1010e02143bc82e30d222fd45fb812d05fe1f840aa8df897ef37a419d8de08ef302143bd877902aa04b46f04bf585a21a74870833d02aa1f845f9c60b20412f061958309011202145e084fb090e0b445f78bdf0ef12fc624484a897df182c096810917d712f45f3d01509512f8e0108011023d2f7e2548bdb85c619c43714bd9892613ea5ebc2f106652f56041808503212f4e2ba85268e3b02dc38e4bd18b1e09d25e7c64d0a492f260eb8b64978f020c04380851b1e3b2c0c18dfa977702e405682c497732eec5dc8e13030236925ddcbbb1d9d2f1631f8738978717f43134bc18112021424c84fa977f18f42544bbd830605f46cd4bbb9bfe060c6c94bb982fa05fc6b44bb7809a02920e6c1cd039e17d25dac5f5039e0d3a5d8c1bf03fd2ebe070825f0149113e2278626844b0a44121420f841e34ac10a8f4a841f089c10782251a392eb63158a40974f18a45a54ba18c522a5a5ceca4716aa18b45244a478c5218ac5234b998a1e14a25cbc0530ded2e5607680c9010a0d3a5c8c447088a35aa5c6c6dd0e252e2675e8ebf0a823a4a324c24f0c91273e02781228c93023c32489ce81db021c14d80c881d303a40768d5a970703fc8194b8199d2160c6714b7d80a600b25bdc46d0a7e0f725bcc0c7016a07fc00a8070834b069407c813296ef131c5bac47507ed2dce13682c981c20292161c2c901660b0a5b7c09f03292dae5b5857d0aea25825b5c96f0af2257a5b4c4790b552d96286852696c318e437d412781e605c2090c127002604825afc29b06cd2d7627f843a96b719e43894b578c3e189a592c58b0b8d0f5628b81df0a690f2e1e5801707a92c76026845107160f3250ac67105c1282e2f884b694130b4c1a74a078db61bf429285cf094d27d6249848c93db079417b49eb8c861a0a4e1c3c3096d1a9636e86a492ff145c016497d8de21b74254497b8a2e14540164979856a45124bbc11905ed1a9e09786a6921f0aec1bd48a18576170a439c2cf067d20ee0e08242906f143c2c44829891613ca413c29b068a43f240ec01303d520661c4841707e11f9e14791950716117a3d0d0d10d751e5602080a28eb3165422e4749816a02cc2d44741852a1c1c162473f81fe0b4c0b8473d834a04c239dc1ed03de0b5417a409381a200f422580928e67133c09a454b8a96153c2fa472b89d6142a394c51d0be91c9e1ca83930be91c961c683cc89db1bc42764723852a0b0238fc15304a91c7601081308e37017c0d580c88e3318d4241471780263f6a38ac58f04ed1c3e1ae80c88e1b06bc374470b823e049c07a82f287b70e0c1ed47078b1a189a380c0f102651bfe02983cc8df304cc01483f08def0e341e846e985463f82370c47507e11b5e22580908da302cc05883648d9f0e241e646cd80560f3a364cfed03dd1b1e2fb86268d8b009c0f946c19ff607aa35fc0b106d11af62da86908d73150c35bc38307b91ac615183668bab18fc2ea46af87120f421c6c38f071a17d2356c26f0c4d1aae0218fda8d4301147ed469b85164612346c04f1fe51a2e3108ff88d13013c86b409380f6024a0adc07d02b5057e03e815e87bb016c1ee408f80f6023a217c081085d0f6e02d83da885b0204216409180f6024211ec07f04791a1639987228cfb1ccc385467b8e661ba233cc7330dfd19d639f86848ce71cec8ab46718d621a6a336c6b10d15199e358867a8cbb1ac432e46638df21b8232fc6f90d9d196637c86c68caf1be433346558e3a1c52329c71d0e19194638e86cc8c9f1c74362464d8e3a1c022dac7410b6906f63a081bc8c871d0438746398e821c1a31bc6af0e3518d635786d68c671abc35b46318e3219b22eac7290ba918be39385d48b6f1c942ea45b58e3e17520dec6710379158603086788a77021c8044539810e400a21cc089087102a604180a8814b020c05245358bf214d217bc5fd05ed10ee044843a887f022421f420180c208020ffc06103fd092604382488483021c1204243810e090a122c0870489091e0438246869718841a544fb8c3e13ea1f9c06307e504c602f8130826f017c09b407580ba01d2051c0830145028604180a0814f020c053413580be04d2099c05f026514ce2fc85328a6f17e429d44d38bf214da25bc5f90a7112362fd84b680e3017403842f58bfa0bd217cc5fd05f10bce2fe82f2869b18841a643498c420d22230c0851f9105ce042817282e302140b84177810a05da1fac06307e90fde03183f687e3018c1f8406d884201b2019c087006511060018634887b17f47f8443387223faa218c0451fa9081603082048853000c5c143f980062df21f0c00316f50e9e0018b7886e3000c5bb435980062dca189c00316dd0c060018b6a85fb000c5b442a580062d92144c00316c108ee0018b5c846f000c5ad41b580062d5a0cfc00316bd05e60018b7482bb000c5c0415980be416a0a9c697025f1c74344412b8b22189a06ac0d502fe05f46b740d59b56060470c40d3803600a41f940ab80c60fe2039c00316ba2dcc17d8b6880db000414a9088801b187c5948fd702aa21f2000c001001a414c0018b5d16c20c4c873400d80e600c402e806d20d2))))) (q (q (q (ReplayFast.packedGroup 6 0x802804c5f10ab92f9e169834a897f12245f384be9f3b3e747d185831ee1400e1d28b98897f122425f4ff98c0e180c5a64ff3880a37ca7f8ca8d0b362a4a7f5c57d0ada2a2a7f4c34f04ba1a2a7f0c57f0afa2a127eecaeb074a2b1a27bc10109ed1ba602e80df0dd11e5606f87949fab06a40934fd38a3600b27e4c34f06d114e60e38538807f00fc20485230751200e7e487fd03b2200a7e4c1d503ae203a2d3c2c10b1e0b1a2d2c5a5018e169a6d9c28101ba16ec7e94cf9809a0282643c075207a157e05a801707e1017e02f805d0abe321c6d98ce4990f33e42af805f080a321a6d5c48b094d157e6d5855f1f9204ec02e8cfa9f9304e42af4dab8abe04e467c84051b553ede27c81729f2707ac25b4e9388023ef26f9ce93081610347df4cf98abe3e4c0828df319f13e4e2af814519f13c2e0c180cd012133e602e806300be33842af813919f13c1e2f7848c9bff100c6ff4e939d263eda781c58b185d3bde09f8eb89dc71b6c2554ed38806333275fc6e30ce20ba2737c15d0c4d37ee5e3852a9b93163c3134d518c9e10522afcdc91bf63afc2af83fb1aa20ff402e8ed31a9212d47374ed380ba05747694ecf8036003c2fe8ece9da701745bf86269d9f17ec0914ecb80da0f826a8cdc91bf63afc2af805d1aa932c66a884491961157e1fd805d003e003c20183ff1a8e0fe42af4ebf9bf637241fd806300ba007c00783a71a963afc204855f1a853afe6fd805d00c635326fdcdfb0802102c031805f1d7604fc7854dfb9bf63722749c40f1f7139be00f800f07a216441e6455f896a157a6fdc00307f6007c0078dfb096a0f441e68e398bf204aa6fdc06300be38642028dfb1d65386675b813f1e0d157e1e883cd0b22157a6e4cdc900c6395c031805d1992103c72c4dc99b9210142038e5e9b9301746e48cca9c1b18642da872c8c7b18f430c4dff87fe351a6fec5130a69323e6478d1c8abf006c0078bc30245156e2af85e30ab536a6753813f1ded365e6cb8ed3030236a26cbc18302fa365a6fdc13f1e0537ce031805f1cea04ec70b4ded8b2a027c22f4de98182007c6ee442d870e10b26f1c1d9222133ae6508ca39976327c0bf8cb899433284651818119d532860c1817d194137860ed852a9bbb163421d4d939b2634ca6e4c06300ba33342018cc89813182c2448c09095536ce031805f00ba339c2018ce09b57018c02e8cfd080633e26d2c58b0a653686244902a9b370aec1bf4d93880a102c7c54c9780be017464b4d878b26189a695c6bd05c1325e64a8c971a56360e6618141196d34ae02f805d028e326609c8cda992f017c64a805d19a232ec09e8cf2992b32540a5813f028a37b264acc951c22050c6f14c95827605247374c9199ca04e46654c8f840e34aa646c16b031d322e17f8f00991304fc0a28df2990f101c7614c858426340a641ccef042633c263ec21904523b8a63dc25d058131e608591210d32198c5f84c719c72330410c8e2e98d7164c0f28a0b05e531862c9853698bf144c2ae4c5b9fb6005484a4c59899e04ca623c041188d315e023905498ab11dc1f94c539de208447744439816a02cc2d6415b871610e2075c0eb0302056a27bc4f720651926818909484fb09f43244c4f873217d2626c0f5002a0b5408e4c4b815e02b41c580510059311e06f8070988b06440ca80f320651bce32a86f298871a4433885b50e72148430c48599886041c08588589887203c084893e80c301840ff8023019131063108626987f010c81e4c3d874612bc36f86e30c9a19c429485d105c930ee1d18c378a1e14922e6c5cb0b9a2f7a61ac3a10aee1492619d0650546169a618c191031e01240524c2f8a2614ca32fc65f0e0530a616b811305ed30961d783c1005900d60098034984701340544c1f9f2634e42008f9898373d047a985831eb1305e18b81f91ead30462878527142b285438246398df618240fc86390a8d302e04180870b26079413b4c098db21b9425e4c0782122fc2602c1d70a55300e08284a8980330046c384451b05300622384491d6d2ffe306861c97f70e1c83b4bf9874a075c6d94bf7854e096a5fac305017202dc1b4837897c70e94317c62f17b3198c253476d8b16189a3afce111bfa05fc6b34305860a1fec3af8bd90ed91e462c6879097b318a45e087f697a3149c5e3c64d0d2d2f06041808705762f423f9c2cd20251eae16682e28ebf1d7c3d547e19c1205fc6af47d99bba094479c479f84a209346e4479d9b62093c79247918112020c22d47778a1e149a3afcbd50eee1d7c3c682350fe51e3e1b4837a8f1b021c5e3878d02fe0604706478d978e020c0438d6302fa36823c4c0b9016e02243bcc36900011dde5f1876f017602dc26a850a860b2f5418247718a1e08d42c3476f811202145ec430589c60cac184871d060a1e243b7878d059e0b8c34c866309522fc43c7848b09fa1e4238ec71d0212041c3bb471d8e8a042c3a843058ee20084008832b023a0c2438e8087010a1e743a8877705a20b8c348869d0ef213f43ec860b025a2fdc182477180420044195811d0172008c84a80ad1fb60c2438e80b7010e02143b887470e8a0b4417186910d321a74331879f0fc232fc65b82ff06d233123f0c2d1027e2fdc18285cb09511e7e7058cbb1bc60bfc1088e1306ea383a3b8c02100220cac08e83090e3a) (ReplayFast.packedGroup 6 0x15ec3bb52398912143c317523795ca48d6166830f0cbd48ce85c900297bf042c5ef52318cc636aa917cbc7173146068c084eea45b42e45cc522b85a6046419582f4a45315cc8a944ed8d0a13b28d2c0272349489e2da86fb0eed489623a855aa4470e8c3175221825a3022342c2cd0c161a1290fc32b0c3948760d28135004e486e16d916e8d8b013c362521983b2224a90bc42108b148560ed83a11731484e1d18aa8a42304140e982f6971b2e34905520f873a14a2906c58d0d8d482e2878586a413054c1744bb58c422ed48b752078cda1c128c4c16b05a646cc8c48b5e88a7114c0c85205a18e1c82901cbc70eed48060ed8c10a3ff0c5447b51fd83f240aa8fdc5110c12166c2a3c1f90a8d46068c084bc905320a43798584a3f312b485c8c36a3ef159c5b251f583b644c28f8c3a302160c3c8f851e98e06196420a513583ae47a2850c427074a36ac85086df02a2195489a834ea3e70e341e751f183b641ca8f7c12d029d47b62e3800b083d47ae39380aaa3d30e946d590b90a55479e1d28bd8a3a7005401391d2a3b30b4c19591d8a3cb063c0c880490245478e1508648a3c3042c5ed453b8c4214ea8efc2af114d4776238828ea3b710841ce8456a3b31a2c1794f798dda3de28ebc11503d20bda8eac43b002e474e091818e937b26f446991d1859a07548a351cf96be02c46184b5f869e2d7c1a551cd8782134a32fc10b0cbd472e0df855ca39311c421d51c7873e3ffa8e2c499231946f630891bca387144c26951c18b1637f28dfc58b0a6d46f61f3855ca377109c85051b991da230c46f8f7989163f2a7b6c01500560f32067c2ad04a900ee7bc8dd31eda00ec06751b7816e46223b9c05f0ee508fe00e81d1047e03228dac3f10ab546ce042802322dd4676191831d233946c6302860113b546be288859b0b0d46b6302860311f946ae14891a981c20b12193c3271245469e1a5834d010e468a8d2c16722dd468e16c82db0059468604280830325467e06380b505894676186898e8a770d2429d85f4a33717e43b6519787860e2c21d50c7890e174c863848ca323162c363518f83aa0b828c6c55d0ab2462e23b83f0a313030c0d79010a163164485851878bf21644620518596760e945655183871610fa8c0c67b0de145fe30289e0a2fb012405051798b1e31028bacbc716c945ce024917181c202828b7c34f06960a6c121516d8bf645ae2c68c40a2d30e7424651679f9e18628b2ca35011a22d28b1c6110be945868978b98a2bf2f44174515d88e617128adc053009e12327c9c58b1f254086810822ca2b3162c2df48a18b1e22828abc599054e170a5eccbd9186d454e1d18c3b17b32f6438151518916122457f514d8bce18728a5c3a5074629528a4c10b0951451e18682e0a28b0e9450351438056090a8a0c89f025a236a89fc0b5018e0b0289ec5d70bb6155a872d04b21c944ee097865504b6161415391378b32171289ac233106d2f6e5ed84aea1e343c438151338af63cf24bfc1d3073a41ca1e3c5370a6a0f1c4bf47c180be1f02898c2cd05c144be5e382e8a097412c2e350ffa1fe171a896c08b04b5197e5ed9042889b113432f8528a25716642c25129889a197c61b51278d2a0b84184861ca24b012c0544a15862228548015123859a0c441704c4f872e313a88fc30d20e544766fe855b174617127c9c02b002e3e4a887c0c7016a443a88dc08d0899446633882e6a22f121c254510f8582426a7c9c39907163e4a884c04b014544165e382e6a1fb220c87cc62b107943ce38187050ce2198c87982e6a1eb005c05150f38ba612b2878c663095d43be0ec8b64a1db0e947ff50eb8c22155a874c39108de10ea873c5f91881439623985aca1c70a8c2e150e1a16a092286fc0c506cd43763898679186d1f3602f87cca1b328ec86bc62b165d1aa6354833ea1ab2bdc3148af8a1a728dc3158af8a19f442452150cd92e618ac49150cb85220922864c029002e048a863c10505c5430e1dc8deca183126c01650bd866e304a85dc4ad2173198c38150b5839e070429a50b1877230ba856c72f0d261b6c17185d3095142ae23985a8971b2e3425450a98a2642963068556a1473f7c2fa449d893a17d2850c48b203a20a284ecebf0959407680e84a6a13711cc2e150258c56288a439c873204a444284cca370c5a2bda849c59b15d9424634287130b11423e1d18ffea113445c52150878776117a83fc06300ba1f3c83f87eaa10b0f1c0f384b6a0ff0ee420f507da2262d4a3fac7f50c521fe283dc62912e141de4b890758c5225ca839cebf095d41ae2b98c3a9bff071c14c824898fb03cc0924c53853a16a225fc605121509f630184be819f033c13e479f98fa314a3cec79f0f39305e2b78c168dd3020c37446d7880e37fa068c0d10dad2fbe2448beea0d316342e3506583920802785c0391e151ac60d786b08e7b03e439e47798c3e18840bb802920e603148ca81a7000102fe31080bf017a007c30f80c1232a1de282ec2d3069113de0d484f68f1318843c4505b88a6099c82cd05520b202920f9c04b03e5416600a80170486031c21d5055816602d4121802b0875414623a84c71031413e0df9094a09b143c5e9504382162fc25e9c1d917a52f262b48bc8a0830a4c101502b8ad2075c1178b6520431bf433b5015804e004c0f85013837e)) (q (ReplayFast.packedGroup 6 0x20a44a8892b120e182c91148298c5a48a448a47dd8a1e252c4ac88ff12521224305906120d51a1624785b48a13177c8b5909881db03b426e88290a12433c45887dd0bfa25aa284c0ed0a12137441484fd0d09229e2cb8626905303b428484dd234a2a9c57884fd15c6109c263850309b61e4c14783cb14ce0e847da8f051d6a3eec20281391a8a30fc728450981da137428447dd91d6076c26d8a910216271c4ef4509914e142441487dc918f2cbc2458a99074648a42ee88ef03b625ba414c1cf234a136c8f28151105223744ad89c923e229ea414c48b10511f763ee81cf2366140c8db90d50b1a403493085c306f6026438648b1839e2c9c24584c10992136c5da8a9102a249d2453c5090bfa45ac0e790d5165e17f424584c10992136c5da8151105313bc37886dd105236aa284d0cf11e614248698b9d0b1a18845e190d9219a076c26d85dd10530e8c54c45dda45a36aa25dc8ad1162229c245922881db03b425d88c70bba20a45888b271752277a414c8d321420e9446e882915fd234e55b8ab1175226b2342c8d3165d177646380ed097618840b5916f069e064400a905909f6121c2ee862723a6165c3428b529263075c92348c781da12ec4638ad9126205440b58ae324be4852498caa7119e2b64345834b22de0d3c0c7819106ba005401589b90e0241641e9812d03ae3a1c74584451d11231e86988c721b2433c469d0a115a1231e0b5850116bd1bd60b591d322dd1a160b58b8d0b3206445d785c489773f2c8ec815102d612ec0f684e7079619ec278848b0d0a452c80e46858916139c85086851266269418682cd17bd1a16245926689e3487c3428a9b118a24ec4d884f114b91a1624786f509de1bc433c86851732075c44446f5891e13bc378868512620e84493467b8cf6293c37a895714ee076489946f58dea234c555894b03b6400c5e389bc8deb293c24484a717b21b7c3268b9903b215ec494467b953a2b7c463893d1366297c278c1db059a0c3493144bb9f961884363859723b206940b5815106560dfc17a82f306f216f45d1810503a61bd430e84e716ea17fc4e284bb091625f427744bba43e12ec54d8a5d074213c225dc48f203619e433d8b990eee12ec1ff856914c127165698a4f15ba2bec91089c495bb43c45cc4ad395a626cc56e8a5f025a0f645c451d9a2de47648e94fcb9f96473c0b5815109ce2ca490f914b1b561b64376900b16253f2e8e7816b24fe3f2c56d90a115653f2e8e78151091e3f2c85089af091e49e27e5c8d11552075c7e586f10cf22e641d084e714d149fe55c8b0111be2b9493dc3a51053122425386df0c9a075c80140ed905203b2939d1b701323f928dbc163236d03b6076926f18072c6457c8b2f13ce2ea6244860b025a460425e81510dce063c36d8c0281db188447987f9173a16345e1897303b603b493080990ff216343108bc322d646cc5d481631fc949862c6922788b611c43f34ba992e62be48d2868b22de0054091810b175103b60b5834b069e401c27f850101d92c7e1958378938f0c3c61e4829a34a271c58f84e7242e0544414921f14db122c93a8a6d2302266a90fcad524ee26d2414c9c710522c7a90bd1d923c920a628784e70c42483493d848b243e17fc30692612452268445d8a8d1fe2158c5ec9227073a24bc19591d905ea05440c592171051487e9399229243e2684539927da46a24ba93dc4e70c42483453488d115b62bdc4dd8573091e182c913894923b249e60a89180a44f143c0ed82cd244d49de2479180963f18849069089163e271a930ca9724c22d2a58fcb1f0916188490684e7231249ca93ac3a3203b40742775273952e0e8c2bd8bd8a31318b49148a2c963f18849069098938f1884906918924de271c30684e716522b9458f8b01164649cc53e4b1f95fa2c7c53c848924c149ce244856322a5271e4e38b28a4e302d428549c795ca49c44e38afd243e48d44ac52719602122491484e714f949be0b5834b06b60d7493451898c424624906926d947649ae3168b2ca4d346cc0b5916f200e007427f80c8a31346940b5918923c948568c089b893470e8c52c46858a1e19e43428897134648544ca526789de1bc436e8dab074646044c95265859a498e1d0922e949f0e9452752618746159c5ec4a4f8746293a92fc48b091e2b62379c6f31f95497619083191201409e0e09026a4b7411492cc53920b9495e0458194a45f48bc170510583b644145cc5255925e30d449c5253a01a0dfa928c6110bea3f4e28c8fd28c5f1814317524f82d60d2a926c3b10919492e02983cf241f00ac0f7466f8c6a19ba284c16b0a111a5633c869505d20b8408285d1241e12320e7d1b302d61a2c8b7834f0a72073a490d19d064a2482284c50916bd141e0ec895a89e32e6421386fb09331bb4278423f86ce0a8c14f855a839f05ac1a781cf00560d2c1ae84990a0e13ec11f9007087549262c6845ea48f0e948789002a48b0e9480190b91b5544b625484a7020a148c8968194971b0b4c345834f05ee08cc0828b8ca1bb4374905462f859a0c442da862f18861cb417085230c3134ae16683111a55490e305862e9f9f3f3c3bb52418e5e484637e86db0eee484425451818c16460291fc33508791af635e82e6a30304b48c0523d83b6486291dcaef119a26dc53281db059a0c3c17086970c9a) (ReplayFast.packedGroup 6 0x123c213863b0975141e2fd916b09c641da01dc68701da17ec283916b0076185427084d50c56433c51c8a35145a143c19187cd8c061bd62bb916718691a561d08de08d0f00ec30a801d219919ee2878c348c5f18144f24589918630d445d44f1846616221a6c16b09f50ce6249816b22de00ac198cb5d09f500ee07685fb0a0e45ac271801d09aa1384490803b0be60b2c1988339091a0e746468973069a0544278922f219d13c60ed88d911ba49dc44e434d869a1a1c0c94339866200ec07684e309aa13843e685fb0a0e45ac08b833917aa13c40b1850b08e211d437a433982d61dbc2784331807603b42fd850722d619ec1a18c308077007407684e312420cc426a921d0bf6141c8b584e10076063c0b1816b12e6232c0ca862f188e026201dc01d01da138c49084d5096600ec1a5834902c605ac4b988cb0d2a1c4c8678539046603b42fd86212416142c2cc80c708ea156c1218613039900ee076801d09c6248419885fb0a0e45ac19c91cf02c605ac1a28367018e0a54151829f051e00ec86744f1832213c480845898842162233dc0b301620d9a283c0ed09c62e7201dc17b031607b433d850700751bd62f885f3022e12d41cd91a28d0f01345db83cf0166450a283c507084e075c460467b9e3e3ccc2c18f2c836f0e241fa403b9ea606dc01d44ed8a1e161204ccd051d0a04fc76e401d81da188426a82d3023246cc17a82f70612074c345816302d613b49158bc3032a496c02581ef003a07041a4835b0d0e165c04c8b950cf61c3423a85790ab646c430c872f0dfa1ddc5b28b468d0f45b4317467b89c2065402581ef003a0c242cb80990a161c3423a855b11e6279c54c8b4d00d647f2317c1950096065493880a48a13109c55844ed81da0b4c08c82f5039f138c19a40ed839e142427680ed15e645fc4b688ed13c22ca40ed82cd0622122c47f45098dea0b6c33d41cf8c5e13b407685fd22d6073c5798b2911da2b2c2bc9134839f13b4284862f0bfa45ac169816b039e063c0828af313c246149108b128c5f13b488980ec89db03b444a84ed0596177c16d82d322d619ec47a862f113e272c485891d135d18be482848b0c5e1a1a276c89501da142427686f511ea24a444f89cb121642840ed89af0bba16341ce83a308ae24ac4d0492997aa2414850848b0c5e1e1449c858d24e64982482c8df12ba18bc0ed8311059a48bc24483a31602136c53e48f58a1e25244dd88d115ca076c18882cd240218146958577091e29a426d8ada89db17f48b588f5120a13b44e590a1135d13b6302892909160c642bc84ec9253181455c83a5063215e450389158e5e1862482c5fd22d605ac345834b069e0644179837520b213ec2439137171923d64dd88d10af2181418c88d383ae22b67e78618912b03b431489e501da185486a86290c4222542f985df05a6189c4b885970c5e114c2458b2c912b03b430a90d50c52225437a897111a62cb244ac0ed0c2a435431485090c422f0c2cb926f165a122c44a84db122a2a5a44acba9162d1a1e245850f121624a449c450981da1854867868705a6177c16580ed0a1e24143158a4722d6142447a88ad091618bc44a8987123b076c92248ad915a262451781db142923d648e88f5122e122c494c60517c514262ef916b0a111a1e0768615219e03b43158687116924561d1857717b11a1e34380ed120a245437a861521b2433449481db0b1a17741ce83a308ae28b4495c4db236e42ba48ac62b0bfa45ac48a89298c2a43648508a34922b13f451c8a35091215e48f3490581da185486948ff85c21a64621923091a7122c317c50f0c5d231e16692008d0f291c07644ef89124012276d2410c3112ee247900481db03b416585df05b60b4c25d84ef22d613b433d89730d0e23ac5648b2713be076c1d28dab0dc619c48a346878d0e231c26d88d311af0e944d148c7918e234e2ee88cb83b623ca463c3a511a51a1e46e8ab71392076c1d2830d245d13b64678af1154e251c4dc81db0a1e19ec571842709da136c53383a1220a1134082925689db2b6492f84ec8cf705ac8f244ef81da12ec2ef862109de229a278c0b3014913be16984ef21aa41f427e84db118d13be2ef85f30c42189c2298c028977137425d84e707960b4c16d868723ca07b40a8816b0cf613c424584ef0de21b748a447dd865a1872343c4bb09ce0f2c16982db059647940f6815102d619ec27887dd0916143c49c895512160e94921450985a60b6c2f9816b09f613fc8ea44bb89ba177c8b582d305b612ec284921709ce05441a1816b034a0de418481ed0d0e1f745368a7711630764414c10b18791f764a789051752255a343cad515de232c4a189b50aea076c0968e8c8a1312ec2ef916b211112ee2ef916b05a60b6c16584bb242e139c0a8834302d60de41bd8309054e14243ee882909161a1c45888d72302226a458c48b245222ea343c5e70596076c89382e10d0e1a5c34c864d0cc644b43bb482983b2143c170922f0d2e0e8c3268bd314f11f763ee848b105248a4497482992a22ea44834509929223440ed923b05c215d490144bb8bbe45ac16982cb0a1222c425d848b09ce20a447f918911e123fe24581db0bba0e8c8c48a96897723fc273891524d612ea48aca7d0746042c88248ff89ce1f72458c6210d8e17cc229c16b08a613ea414c48b0a1e))) (q (q (ReplayFast.packedGroup 6 0x3ff408f418583620612661c04300e1326637e852a989701441e6418589160424254901f0309310e87f85be987b030c06285a888bb020c044845c945f0a842e049c781be0292496c515076a14ca42dc145027233623dec62b0f79180624584ac82230444300892d03ca216c4e34933879224ca496ca2f067228bc19b86010222162c2fc885b138e079c81e892c986b06540c880f3139d2f660288122940f281c52449c78b1609dc85a82b4938b00b40b391a68b133fe42c442b584ee09e415a82488da307a44e34601822228bc300830917b2162c2fc8c410c4e17b430f80bf23ae0bd4179903d021e07843688001138a29dc22f4bd9945e0ce430048cb832a06440878bd88da31b44601469f846a0952300c58b0c023c0c2fc81110d3d1c7e64a8cf31932330a34fcc4114f2189a300c5f90b16310451781110d3e117c22d83b3221e46645e18601149223cc4b98a23131e0aac0ea871f1349180631588cb0c011a7e34f858b0bf22d5a601d0a706251a7e2c58a2f138a17e4620862700021b4434f49c5851e44fc49e46019482271430087398ce21ce430c4bdf876a1254246449d8c2212725ecc08500592ebe0428087069d2e5621c85c494ef022453b4b8d835e0d2a5c4c313214e0002160c0ad01720b025aec10f02d2064a5a3c5e523892c9e2ad80ed0865271649188b503aa2712122c29104891e9631387a503212c767c9843a95ff0a441204afb808e40f256fcf771b9e094c7954add855608c2391c0c320d91b46368872295a7162c29a4a2f8222162c2fc86270322065451790fb121d034601e80d0945f17e431385e9188229e451784b6956f07041234a2f8322065451790fb0d120de2555c315153b0c7c4844a9b85a60bd253dc1a720652076013881c8a132bfc2848b1094f302fc0c88195010a28bc07990fb00a2000453bc38b0059141e1918506949f10fc28a838b096d241615d82788223162c2fc80830222241442d8a4f0c4e02fc27485050a0640341bd91390b85293e2c585f90232189c2f585ed091a475c17b83c303ca453c05249058b16293c4824a6d8bd214d2527c04b149e0c240888c470b1617e4313861f1b360dfc0f5802b20be3b2a4a7c0e1129d297e15d827306f6297614d8248949f311c2c585f90c4e28d61998358945f00ac013861f2066419c06288ffa3320002088c85b0222311c2c585f911fe189c2f484b7145e043c178828906b21e4c0a0823a945f08dc144818f20a604e411d4989816249c247fc1110b1617e44c488ff096d26264c481110b16012c0f585170a65285615185ac931f263c4794a0794460d4c4f349c9835a040a4c4c58b0bf2027c4c486270c3e10fc1b08000866312840b4833093130444623858b0bf2145425b81e50c4e0cdc19c8358927b426c147485b8b16439a088c04d0106162c2fc893d1bfa262404b81df04d21ab44e485c1017e216c1da85a3005a0324088816093932c742fc809f03ca1ab47fe800120ce47924e3cfd112ae271a4c4c9890b8d271e08782f4938b248c88889f0937b15bc54649b38712255a4d8c9f1046a290a116c1d5045926960ea9110934703f42fa498f96a608d4511493d8b1624f4592898981c2412c16049878806103c699497d898213247f6496f8a6a17c4179496b8a6a17c428a851705ee256e087802c92b30cd4179495785aa0b5c0164933876a24ca4a7c4390b85134626884c50be924f648e8269127a2c748ae9196929716b42e24943854207fa49ec5f90b162474134869f8c4e17042e5c69f0001129e2e584a692670464494492d86b2189a495c33505f105860b0818e925330a417b82d50059248608c82f8923b162c482c5f90a6a23fe2f4862691eb34dc7bd82111ead232e520857114591f3604f845a8f0334bc71d81451de91c3e30985f48d2b0c9418a898e8d0f017c3e7420f841e08ac11382171a2503d607a80f70be9114e2298f470432349a31dcfeb151215bc54a45898c022c32229c2130452345219cc921064f0c8c19341f386b61c3a076c6110ab100ee41d905c803b188407685fb003a00ec31381f308a6165c26a83390c7613841918589159627844768a9307420b340ed85770d0b37ec17045898a1e16244d789c10f9a26822c4c50f0c0a0b3434388df0b12236c34286fa8d0f0b34302850f03b64804695857714e6123c53e463b89c2135428391ad12da24bc287857722ce495219cc6210bf6189c5ea849302d613f419c84ff069a063c6188191236e0b2c16c82db084237a48748c4b020a037c045813324a6138418486870c760b8c3c0869715962a4c32685770d2918ee46191410c7622ea3c0c50f03b60b8c89d86968d0f2554485892f127204b431dc3a10d0d114e07686210bf6189c22984d522d607cc00e863b0c2a41f428781b906c61e0444ac62913c91e060ed86051a5618a42478b168c7745ac83d45078632242a229c49308a507ce07681f30a0e138c18f84e10c751a1e75b8cdf080a3aca31dcb5311e6279c54c8ad103b64992283c4e316a6138c283830d13cd141e27184e10bf645ac54c88f316aa279c2b988c683e700ec31080ed0bf6189c00e85070b2e2f5427084d509c648744b588910f02254c484892d126e04b41d084bb12b6124c0b58c8d067213fc1a68c31032246dc25a82d9201a41540f98e871d42093474c44bb8c16) (ReplayFast.packedGroup 6 0x354702475185be020c04280110042048c0c6871d0f8a1f2c05683211fb61d443e582df0022008c3ab87db238207ac5e087bc8eaf1f2c19082df0106004401180850fee1d5c31587b5199e2f04106821903d632f23abc0b900461fdc0ff47518eae1d443fbcf0312fe47023e2c7cb0c521fda3b7c76f09c21f1222ec3c308b91dfe2be877e8fa71f2c2bc87d28e2b020c043871497eb004401181f08f7318ac31487b8919728245fa40198ede0064041802500420044011811f1196048a6f9c58d0b7d367e10c82291c5d2fee3c480b9015a2fea3fdc251049e388a3e5c7cb017600943fd84dd09ce0fc26cec58b1885365e2f385f10aad353e77a813f1d4934862038df28f971f2c3fd4bfb8b4e1b1a3f0c7e11bed1fb66ce8ec7030238223e5c0190112008c0428d210f961fb47e384fa8f9714f42b485710ada02ec05c85ad09ce1f1c8ac87ca934b086411482231e291f962348bfa82a726940a9869e8f471e8c11a87e49a07150c6a74d018302367a670cd9719c132966808d03194a09346554d03849e09446814d178bce402266bcd17041a341a642cc8519fd2e065c08cd69a2334442c18d1ea30b12d41e85181a1660f72690c0bb016e13742854a09810e02145044d01995234041298d20878f16441e3517f8b2214ca783c58f0d8d270e1e18f07138542d685a84faa2cf09dc07080a283bf145c0ef89c299e717e467951438bf217f48a1515d84b6481c294514f80160dfa8a6c947074a24da8a4c5df175e2fd28a3c2390ab1450e13481eca27717441705139866e31ca830d0610a4941e628180c88d6741e435946af808e1aba89bc85f0216204a899c1050bf617f489951358b461702899d1a10e390cfe11a833e8a8f18242a3512da00a41042e0422d8b3e08b2893c5fb0c4d44460ec830d059a304227ac29f208a42540e482f2872f0e5c27a919481eb03d40164fd59faa13ea366c0150d99443e02480a8a20b0a7c32450ff8056425280bc2d505e53d2e2c981e51bf93b462c98534971b06a45c6430383f20b441814c8f9da2323c6864ed19da208441058f269da33c6c10d8f4a92cb0f4c27083ce921b17f419b488d911a243411a8964898b13143244ecd8bf62d5a4e3c041138d380e47f838b000137e624490169b4f11e42404b499b4e2d240c08ecc9b83164429b4da783062d226d1c18302fa36326cacf850a863d3214ec29d049136461d0852499d333a40c0817d1b4d33a66ca81831da133866708d6c999f333c6b04ce5802e01c2671ce0102fe3852670ce1702fe380a667cdf902fe382a5a4cda302fa3642476cb4911d922660ea81d712c12216442890103aa2262442c1d903ae22125a4c56f0af215f459948ed91da2cf42b68b3491db15a42ba8b4890b715ec59e46f584223702335c2f106fd007e25a801e89030a8c2d4444f85e21a32120c3b50b2d066601283ce82b718a444040eb839a090200fc6f52142007c09c88ed09aa17ec82890a7028e0334045836b19ca08ec670871f08ca03ac0ce819919ba333c1ba808501ca216c0ad8ce3088e3c2c325863508fa120402f85b90e1a33a20adc44f08e213e40ad40eb807203340d9866b210643440488443088e338c238815b09d613e40758cce9da7009c09a48ed828a1bd626a801f09c23b4c4769051214e1bd2476d0a1003e1384769905111d93b4e0458195109937c609f8df49b0713ac0b94cb98ef2067a00fc4e109c6007c54c90a120a212d426a817f030632e40d286f511db33247698cca8deb04fc64484051be1007e8508183096a08dc2fd8627096a13540c1817f2142360c25a84d509c2007c3018a730b0201ac666401f896a1384828839d0c521bd454b88ed003e32e2476c39d07862cfc87f8b50803f06a40bd808b11da164c00f81712133004c84c46f58b1e163437a48ed91e2023456746f58b16441404688bb11ca23b428786f4a20b2b2c52d8ac321ff143c2bb91670a4932e67018e07080a32e26c1c18302fe360a19ec2d10679360e184814b1b06069465c50e788564174199401f835202142c9859521fe0f3c00f802921cd43fe0d48085001e004c873c17309fe34ac07281f306f542d60d48170a14f06b409b4deb828e360a660cdeb10b633026c1cc951b05428602384e12079426e8a0808d135e04b4559509980520f3a719c047083a01c2319c44b1e1600fc319864a9c4f38cc713820d1c99421602281f103d6164c29941c7838e0a6484a506da09e01140598fda81fb3b7410180fd018604c2835c0430245416609b81350162004c038505588de0e440555053844632fa818c29722f616aa80fc39909f6134c80ec38b2391406e2c78272a02303c409a50058542080a7fcc1ab026d3f3e0f9905d08560dda7e5c2cd0622197a7ddc46308fd3b8e373839d1dc53ed68a682f29f2714641f6855c873317bc27d839923913a66287864d0caa3a642934f7b8c3e2f0a799c5450a823e5a796c58d0b2a0b0a21bc0dd086d3c7e0c581729e0b16f43134edda06208026f5c145027e37aa750c6db0d852d8609d813919f915265b0854896cb1bf43888b651d33482c0e9823304e53a2e2fd85f509660bda744c58b077a30ba6fdc28f0b1a1f9a4a1c55312851d6604f87589bd3165484249c38b22270a374c1af0dd10f562c983d49a570ae415980c899e7164c6204cd980a2)) (q (ReplayFast.packedGroup 6 0x6c0108027032e3584146827f050a35d46b28d63050e090c4bc85a8850f358414684791ae9081e2338d6f0f1a081c2c18385085d02266b58d6d0706119402d808907f6036c0cb8471090635d46ae841f00ba038c3e5823908560a546b08d631ad215140ce9181050d120e2388197052e1f2c20f4463890635ca103c0db1ade1e340e5c46308f9065e2a88c9f032e35b40e58d610162106c01b871d1abe081c6b240db81b635721edc1c104ba090a145c2191ae506b61fe83da832f065c0d68d58832f35c423281cb1ac201640cb8d5d01b606bc0d48d691ab60a2c03e90b7216604fc64f87d507f610746b986b91ad51f5605880748c6f07341244551835a13163fb8d5c8397072c31b8c9e83971f540618b87170a072c6ba820301ba154426247d58186425405880151fb635743fb8c9e8c6f02c40618c5a839735cc2cc80c3043235843ea8d59212a080c06e81cb099e43aa2cec4671ae102ae23b80aa81d306ac09940dd9da6425202bc53d1ae20a646b1807f052635941508d7500ae09ec06380c301ba119c2dc910120c618dc841859d0b0635bc28584eb09f2356c074833b02bd0dbe25c853d07f60f9c6b6805b06dd1fde09f8d588fb704cc07d89a28fab04fc6ae47d3827e04c46ac47d1883603923e5c05d01c60322140c19d050219ca143c07f050e42da3e4c38d16f91c661fe8d6b008e1c620e4cb85170e005401581cb0392106c26183f1016a01c2241c0dd0b76120a1cbc471072d1f1e1098d728e330fec81e468f81b235722e0c58d0b810ac627c8ff4800b119402d8403042608746b08d5f208a35746b4819d05622dec0028db285631a3c38c821d1abe35741098d61208a35a40ce85b901ba0a0c158824b08ca016c85990b700fe14e46b14719842608746b08d5f208a35741b68d688d1f100c2dc80dd08ca1c6434747c588ca35c23dfcd73041a002c6af47bd809e047a0c2c84f156a2a7c518818513f11d7e5a4875e8f73290450c835313b51ede4ea8a3f06a6284a261c4cd098617d23dac8b5113e0d4c45247b381623f6a3d8c7b104a209346bf47b19af2093c74147af8f5e200408587fc8f5f041c08488888f4f36a40a581431ce51e7e5c88e528f1b1e3472d84491ae11e3622584451add1da601581cb15a60f4a3b2c5f70bfa0aec19b87650f1a2ff23b2c76905761d9c3b285fb0bfa41ac15d879f0f4e17dc2fe8339179604e45d947a78eca1e4a3d1cfdd16691e7e2fb890c8f37005c1f94799802a028a3c6c5f70bfa0aec19c47698ed217dc2fe82bb066e0ce41118c728f0f014c1e9477f8bee17f419b833918251dee222877d0b0610be36983df085d1da615d877b0ed11df62228fba8ef71d9415d85f70bfa1dec0a590bc8ef717ec2fe8145139e1dba3b4c5f70bfa0cdc19c8bfc8ecb17dc2fe82bb066e17f42fb82bb06721da43b280f117961dd609f8bfc8ecb1da415d85fd0bee1d923b7c5f70bfa0cdc19c8bb28ed3004c15e82bb1fb61d9e2fb85fd066e0ce45b84765866e0ce45fe8145176508861108f311eae1d8e1058d368443088410c820d1a09088678b82231a29087e10f8f1b045633fa10fc21f0442347237ac34f034e0d22229c4530dea32ac1098ca68deb08641148db888a7372c37a8cb2841f083c22988f48ec31e7c6418cfc8eb7042c08488148eaf083410c8d0e8eab1d543a9c7531db6086467647559cf6322c774475384460834677474f98e21d3c66682111c691d4607f81708e9f367c1098cbe8e8f323c3a389a519091d364dd8a0306a628da3a5ca0513820d4c51c4747991e0874111820d1a251d1664a871f1bd632ec09e8cd08e8710141fe8d4880ab038c02a471d81c601d22bbc01500560f4206ac119234100663e5857700321dfc00c80d488bb164422e40d58f96232c3dc408789160424254401997aa00642bb878680331f2c04380190c56232c3a5878d14121e6406a8c0b0f6e08d43b140d594121e643a28743046a1eda043c7cb0f22021c06a8a090c561d143a188cb0e961edc3d887af0e3a1e623a2c7cb178215e43d947438f9615e43b3471d846a1d1206ac7910aee008400880d4810f1e442bb80210022021c06ac11d01a9021e2c5879118161c743a6874f0eb6109c043808918161d0c3ad8a090e8e08d4624858b17851d365048089010a1d3446187690ec2109c0aa8bed17851d36504808901061d343a8808d0ea61e9c2138b9b17851d4e0aa8235005e2f0a3a8c79b046a1f523a6ca09010e02143a2879b02aa2f845e147458112020c0438085011a37146c7842702aa1e9a38eca090106021c3a987d10eca02343d18b93178503563bd87450eea1df421380d48aef1f1438e801100420b7c3a6817b023a035405d80ad0106009404281070f22135427083f100e233842bb8751080e328a3a8c76f084e1efa2bbc71d09c21f2c3a885770f911d46008871d010a1f1401082df0e9a05ec08e808309c21f2c5c585fb0b02189c2c587c681ab0224041808501aa1d5c76a81831b311d3638e87cb010602143a8818d09c216043a6475185be020c0108011010a064408e471d85be1f2c041802100220214091818d0ea21c742bc87548e3b1d443e282df002200840918083010a063438e8757004a1e444b287b517221f4a3dac083010a386c703817f1ae11d463e5856f0ea11d5e0448083010a) (q (ReplayFast.packedGroup 6 0x10de233843694f317bc5a344698c4229e200ec51f003910b6234842c835b11940d6425f84be46aa131c263204d020e041917697db163422b4be18576406a5e9c6111f25162630a8588920b163c48244818bc217a42d2855d08ee187c7fa8481000107f630f847903fa3fd4000806d052e324c00c83d7088206bc3e54085a06a03cc3bc80bf010a00a447f8195052a464a52fc58f14bd0ad62c782b4968f127c5a34bcf85be48f25e2c389072612325e0c04f20512ece27c905e9737162c2d083e522392e4e6c98f94972316441dc845697170a7c1014b878b1e449a181c60906052e1615f8b24843f163c15d821f12092df66c883a123d12dee30690a918be37f4150904e96f304bc12d4097812e03925a4c51318be155c1508832956b0b2c3904a9f852e20ca51cc595224d28de2ca8c4094330e9450c90ec946318645e28bf294332f3c36f4a158b7e11e46214a0b8ada211a502cb2d02aa22024fccb4d16aa166c5a949b39a9e34ba4d2cefd1d5e04fc69c49a383aa075c4af497f8a3609224b2c1e512551efe25a87be8f6301448c2479b8f361ec46be494583f204b4183490d84060a7c1a448f58ada47ea444c051096a3ff4091485d83b244bc5e9484f83b215a48ba82e8900315a47b046f39dca3a4409f8d148cef0cac7da4585884e1bcc2c2422f8cee08ba3f2c2d10e411d26232847e8a4f076c37e86932276149a10fc1ed03e2163c84f4209843e0822358c479035e064404286b1032a03cc40087e50e9217f42fd8da7201a41ac072483388f216a23a4c8010fca0a8c0d78191032a03cc87d808508f20da40b583430a161fdc62086110e9213042fa480190020642408c16b0a1520060d782a308f21a1c26d87fd8a1605ac1b447f788f228523a4cfd30e92010c2de80e48fcb2f5438647d58996429a3e9c107021620ca342c2cf0d091f361dc8dc0850f11c4143406380c626ca3e3cd47088e35123e2cc011d691efe02890c907a11e6e04587b11d02094c74b477b864a0c544c247578e4e0fc238fc015004e047a38cc02700563db41e383d08def03cc0c846b9822a043c7e946b780a21bda347c2f1139d19fe08690728cd30d4c5164193809e012c0c9408181021f92330c0f7218118f62c78ecc8b3b25ec0f281fe8aab03cc0b945519b5e1124784454d8092028a292c72707e913160ec857922bd120e2bc8a8688fb282c17b446f8bfa187417585f48443128424f8fd0843f088410b821e8413088410f821504123432236c5d70bc23f32235c027002607ba231c97b09a50a2e1458618885f10bc7b38f3f0416355a217c7571a3e088c78e4285822a0a12215c58f0576171a1e2c60b0af22fc418b863c8723255c17b438789a617c417b4385874a14921c0c3c509190dbe28991cc85330764608428d87ce317a145c60513950a1e1c59194850b078c03e427b8b1e171a11ec23d0212042c408423d90ba041c4a2407f80fe372c6da824d1b8d08e60d49032844f17e46c3420785760dda0ffc593096d0726166865e8377043c0c741a383c6046c17b41978c42449a07cc5950f99039e090871e81b703cc78f40899cca05fc6c0407f80fe3dac1288f2680ff094c1278f2080fb0b4c17b4059852231ea02bc1c7174609da002c00500b2327a002c0570a7a01f400280891ac900166b8807d00ae14f407c8d6d000a35d46b9801900ba065c232840300fe0a84064847301ce35bc36a8387230101f66b980b301c6359403e8d61043a413c6af407d9ae602d4059801900f9015e6b9801900ae358406d80b3016a01f206dcd7300ae00146ba801900ba065c03f8fe31ac9022607c8d6d000a35d46b98019032e068c6b88d6f01b61194201838707ba42cc36a847d1c662e4202bc005200a35d2002cd730032017402b80050a7a150429f8d611ada08146b18d7101b6119c2d881bb1abe01140df8bb1005a02cc1c08389072202246b58d6f07f61dea0ddcd73000a14fc6b685411ac214f40dd80b3039207fa0ddcd73000a14f429f8d6d1ae215046b082051ac600640cb808907f610646b5820708de08e410e8d64811301c45bc879a800b35c407c8d6d1ae600146b2871d01f235b46b980051aca100c2d880db083a35ac0ab90b30daa02243be8d6e81f311d46b9801900ba015c5c38b8503763594109821d044e35846af8d67008a06fc016838907260e5484282eb01f106ee6b98019032e038c11c87bf1ac1068e23982970f950686022903c82af11941fe86b681cf119438c846280b3015c0cb87d31ab9015e0738d6d0f8a01646ac801300ae35946ae813f1fee327a02bc05700ff1f1c6b040579aba0a140ab82991ac601fc13d82931aca1a3c02c8d59053e35a40d18013027e015c64f836f2079057e275898882af009c10040e78026039c64f841b2079039e262805980b2039c6b282931ac21efc1458c9e81f309fc10040e781ce327c1148d7281cf0164059871680b301643348d6880b3016423c82851ac200846b9807d832e084c10c8d650f96327a02cc05901b635c202ccd7501f2356c0d08351050a358402c807d01f609ec0738029004e0a1c6b181bb06760a3411e85831ade16740ab866102be13ac82f428d80fa09ec073867f218a1984831815f08da11ac2758d6d1fea35ba143c34b049109fe2a685550be909ee13f827b050b009c84a427f84f6) (ReplayFast.packedGroup 6 0x24c489a80c89dd315e44384edb8e1a171276acecb18053b4e836841e9d9f15e45744ec7802a078c17b8ec180920ad275fc57911c93ad631285c69bf7187c7018001083e01e46fd4eaf834a2f9a752c62b0af228fa750c6031d2f15e45844e938bfa45e492c4e6582363992741ceab027e34d26eac2731baa09d2241c58109053a063b287229ce716841f2855a9ccb044c0164a7994f242d272dc629167d198633091628937126c6c24e2f81e6047a191c319064538765188a989c1316347bd4a31865228c2702c37f21160de2518cdf71bc638144d089f7150e2a4c7048351146138261bd890f054e22ec0eb85790cd928c6168860509aa29cc2bc8a309c0b378c4d0860513ee2a1c53482d10af2381449781d901e9381654985790a1e18643eb872f14b61c842c6848b1ef629f26fbc62b145937ae04f81909bc72e8454c46699bc626146f1866913d1378e4fb835313411aa616882350d51375602581f09ba717ec8bc4dd183f2294a6e5c2bf0b85371e11a909091ef15bc53f46a9884e123c0aa86a909e50c8e19188f69b8b1bec321920a892312446c24db9846a20da6dac2eb0f91125e2468687092e12540f181dd005936ce84c87c89b5f0654658c04d16e532be1679200888f1f143cb81431b5e11166578447088a3742657cf8d0896374a3cbc797196211142258cae9b5f37547cd84491f1d36b618f91fe9b530a5c1bd4d9f86660dfa6ccc0e1058d364e62381949b23069c0c74d8f83f238d26c5c71f05ed351607080a692b7163c4ad85c68a8f16642a3400f801e351224fc00f093d2f060078bc083cf003c0f34cd1801e3342231c00f08c50e4600783908443003c110459d801e167238cc00f0e31198600786609b0f003c7e94d85801e494235cc00f0d7135d6007900e8f93003c3e44d2b801e41e24bdc00f12f532b600790e6992f003c6954c8d801e3f3a4e2c00f138925ae007896a94ef003c53b46d1801e1b420f9c00f03e5255e00789569267003c4994929801e24a2612c00f24a525e600791a2878f003c1e3496f801e30924adc00f12f11c36007870c9263003c8064915801e3f9246bc00f1fa1032600780c8805b003c01647f9801e3f123fac00f1f8d1c2638485468fdf372400e431da0860c7475f47eb8b2a2f0a3f2ca3700391f8e1d2883e8fbf143c3f247d7a28a24523e7c5950d8d1a9615f85c6867b055404386a5067919b633687768f8f165404f82768f872f240eb82ab0cdb19b438242db94ce235c542411d85b60b4c08e47c1874a289a3ddc59108bd1ea6007811512b51e5e3e38cac8f17339c0a58e7a8f0b050c0a08cfc8ee707942c9896e8ed7079413c475d8b222f0a39bc58d224d1a1e6ba82f6839304646ba8976818316345e140bf8212328a05ec11f05ed02be0848de6801f1e5c18a800e80bf0a9c00dc08d04b5003e02f87cf03921fd434381c90ff21f8c301805f0f7602bc00d800f09c21f7c05e811f0eba301c08486630e6e1864215876b014200142bc808d20fe1f5a05ec7df0d0e1f8c05f80c1017a02bc007850b0ee632340ca87a918f21e142fe8d690e0e02923b9c0bf23361fac3ef81051d9e3724383876b0fae24c43f7468789b61a1a0e4c4dd09ce138c3e0805f0f8612240e4878b025a182c64b810517d50726271805f0f760cac26e84e70f861f043c581c90ee535fe3a98ee119fa082c77444538ec2060c22945d58baa0c1a6bac5f3091935ce052818c9ae3164c3634d6f85a6493a6b6c119190b12342f982f48f4f1e9c69847bb9ada32143dd4d6d89ce1a1a6b5c7a719be050467b4d698b1e2f0a6b3c49308c10d1e2fa834701d52a2e6b38b350af62a2a6b3c5710ad22a123a1c7431aaa3a4c7df4d659e8608546914d638be2179c2f685f30aba478c6cb4d6180a61cea14dc29b01f5357e215885a8e873fcc3a18d4c9abb178c2694d5b816a029254acfb31f5e160c7ba47ed8402145c0df85348fc31fb43f0417d82fa06040bf8e1a82fb00140be8dac950718942df47ed8fda060c0be8d8a8cdb19b434f485b90b615e47f085811505216e6ad885b1529356e2ba8fe09ab30f441e685911bf91ace225803d07fa0e0c0ab86b30751353e0e3905c8aa3154478642af85560abc4774c5b8c06316a6a2cfc50919344e1509094894318a4567449f8c3e17d4250849f00591f1660087c51b0a112c7604cff8942040a55dc1ad0f42024a1a1c1a706861d42550ca5315420e8c55d483d907a20ba07ad02d0c31017602e804301e933e60eb92188ff71fec0024cd186c2468c5af4cbb83560de43914cab85d2167e2cf8230994f171c22d80e11925079e2c981e707aa3092651c3a521e20e1264fc1a908e240d40149198992b179c2f885589927116c67c84568637076418d856922e9161624781550b0910467ff8ea10821323e2b3850d1b210c6e18d8de299171ce4890419980220662642c62b0ff10d961b2829521c5079e0f385328eb71d6c43081071291079e4bd81e70a6d20f6642883c928f44dc0848107128d32161a98822990738745b08e7a98f731ec77785b31e2131ee2dd85b11de50a66167829898e338ec77a81391d4903ee2f385df0bda17cc31b40e981f603a214ec5f10bce17b42f981cd1bfe0a742ac40ff81fe05da62dc6051381312630589e697f7123c80c4b4786562fea3a1c4030e85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac19783270646006439085f903ce2e6c014843b04f631b46e4472180be09ec3b2861508560cbc19387211fa60d846328dc88e43017c2c7827b0eca310213dc27b00bd1b9e02f86e7016202d44ad46e78dce1c8402f46e78dce017c191842b21623a92375c615066a1dca373c32300be1b9c375872188562eb2375c0c70b1e168473985c5212a1e6402b46e780be1b9c30a842b066a1dcc3908f0323820e740e983270dd51c8602f86ff8b1e310a375c6150fcd1b9e752842b00bd18fe5c68b5e8acb177c6b14553999e368c6808ec8877f24c42e243438c560d0a02fc05f077e162c50a45398fee17121dfc05f1df90d0e2b28a3c82df05bc90d40bd805600a400b81ef0179049e1a181a7024e0bd202fc32309c2017a1d6c1191ada0bd41df83ad12ad14864d888b4829b06bc1bc405f80be17e42c591c1164a16fc5d181fd0c4d017e752814d00be0c8c26d85530a4200748db863f05a63b3c74b887317522c6c6b7816b06b60dd40c88fc90d16271c29c87468c7f10f47e7837e8a430c8c26d8e0506123a8475f8ecf1d2e3f142448873025a0b4425e86e70dd619d436d87210c7e3ffc183852116760834109869e8aa716346f9906917863bd42d081fd035e154c6fd414d8646185419981ed0ed23a9400c837f0dfe0f94739856101ae00540a647698c2a0ccc00c8df320d2168475286ff86f2381415f81f28ddb0bcc17c811512ad09563d482f682db1ea44ab82f4829b1da420f4089816602c405a83691ae9017e00c8ee900be02241918f0307820ebc4ab858b2382078478e8615029a1a2c0798335153505361918ee92162006402f8089238207847818c231736162c55b85c70dfe412c39187cb0c2a18ac8678ca113e222d411a8ca9043236da044c05f1dd20c8c74490b100324704781839d07820ebc5cd843b0b162e1477781e10dfe0a3430b8fd112ae3c740e98c2301120bc40b685c7054e0534404887d10c220bc433869f11fe3ffa0a6cfdd1fc2042400284af21361b7c36c86e3025e1bb432e814d02fe46e4046825513fa08d4565416d844205b44e440898c2e07847e8858b01864384191801912ae3c740e982f5020a03cc07b80f10b8e13ec15380891012208c43e8857105e219c4368235025a109c74d40899fba02242578fe194062aa44688af315b61aa457240898dbe1b8c097865d0112450484d825a811302240a64fdd930627844d789bb139605548dd47bd85e60bd423587bc9fa715e43db4fc58af2284a774cee9064613847e24fd18186090c6e34fcf856e00645d1883b1ce6371c4984d8b85aa362a7e2c3231d9e21cc26d8bef1d2d09f6096827c9ba7472c3fa4dc786ba41725edc017014126f62e785288fcf1f9c86941eb8c56264202fc323137a3a248588f0323820e741e081d303d606fc146805f113e0c5c44988d11012242e16683ee80bf162c485831700be205449c894912aa171c0468fff054e2de436f405fa3a21a5c34c812f0cc6017c4308fff10cd017e33f8aa900be171a485c6171376208c33f890a851b184414649bd9d7e07b419186150c2e15e44b181d50666138442c81211c4921ce2bc89d489070b446e343ef821a2f6a191c9bd064621cc1f785810c2a3d2c5188dd317410c8e1f7858110e6120c2c985131da217ec30a83230c4e0ccc0d083589f1b031c84a4b1d83c21fe253cc3c9076a00b2439c58117420fbc2418fc50b02120c1f78f8d1e0647040e989a10b16185408885fb188216fc2d08b1d07920c5c0f5881d037e29e44fb884d11762a4c4978a7d046a05544394a05940a28827c6c5131f1934861da82d51cc912462fd84908daf348436b8d430812352a4c3c9871a6a101c7ca4fc781e62d7a7e2c58b23823c0c0f08bc30dfe178426a8c5e9ef7300c1bd4f1b8b223dea61ecc3d06d1329e1cf867e87df0fbc2c08ba087df0fbc2c08df68fcf433433f90fc87df0fbc24186151e9611461998d9a8077030c1ae803a87df0fbc24191c11e06162c22881e10dfe317c2f08bc28dff2e8c89a909488a3120c2c5861502223c0c8e0851320721bfc6538df31dea11442d085010fcd0fbe21584830a2618441f791c11e06014c30a8019022217e47e281e11e36127c7e38725079a380c8228bd29f8f162c1d99195194d3f162c590390dfe329c27e91949f77361c2ac4f1b8bfa00646b183ed12ad14be2fc852f1e353ebe1d9917e9f27012c027819498bf144c62f838923193e361e1917e9ed725bc2694b4b9692470a3b5c5930ed515be2b78b4a9e87006426983870a2a145c7324f2781863c7e05882c49513160430a8feb0ade2a22769ced309a52d268288b48975b15bc5d64ca18c56459487c48ff825e1b7a2e5cce1080e100c6508cca86cb162c2fc8df320d20d9487282bb0b961c1a1b2d069057637cc2fc8f03238216841d9870706ca23fa76aced500013c7600c896f12f614ca636c06d18d9106620c906d18bd02ae05585be8dff162c6d286ff0a693c6e25885f49483068457d8536937b16044de43658b1618848cc8365164a116c13487228acb159452047ef8c421fba78bc62b147d3c5631080c092b700644ad4a3d8ade28f2788c02b002e07ba77ec5791df93c362388ef29dfb15bc59b416582ca30c247bc5790b0223da77ac0191be641a42d089309de7124c7ea43ef8b420fbc2ab4eef8032) (ReplayFast.packedGroup 6 0x1a1c1e48928922f07946058c6b05e60ebc1e0895691ef07741c848af8a1e4182454c3c313e9223660581e5034627b45ef83c912ad0f1e1a088d7078d20364b781fe87030e0417a47d383ca0ef40d140fb8c5603ea290c3190a4103ee07d8a4283d7076489840fb81f607aa278c12d19b50c666b680d5076a1b4207dc0fb148d09de13b90cb04f10c3e6238c3f032903ee30a833501f603e418783190b16290469b806b1bed0eee1dd82d3087a2a6c406916e861f185419a831901f203ec18784f10fa6162c2e384db20961c8c160913f12b61f2c77d813f1a6d20360f48e2e8fa7302c0f2896518d610f41798d2110191d8e1da895689e30c3c07d80f90632185419a862b0c0a186439786931246162c27887d2861f1d8c07d858b0632185419a80f9061d1d8e07d86050c2a0cd407c83270c321cbc34988a90ec6074c40e9131111a273c088858b0b8e136c00581350e8922362fc858b18820c9c30a8335111a04423b1c0fb0c2a03e419a83270ec522ae16889448ec747042c5912d0ec522a62fc8c751b91223655b80f91d123dc48098c1711191d8e8df8f311eae315c3b1488782ce3644668480d9256362c760870a8cf741146a7459d8c3e35a2278d12709e225e207dc62b01f628fa290c921023235846b6430f98ea2f0a07dc62b01f60c3c3028615066a03e418c86190e5e1bf43888777186e074c1ce843d0b3a1484443459d8c0a0c6430c872f0dfa1ddc30a833503a610f461b839d09aa138447b859d24922fb403c843317260ff42008d348b3b23dc33d81d7115103ee187859d0c0a185419a80f90632186439786fd0eee074c49582f3087a17b416a82b5009203ec3f580a281f7163c05982bd01f609ca2cec62b061e181430a833501f20c6430c859d0e5e1bf4388877703a62484406888783ae22ac3eb88a8901b03e461b839d003a14822cec0f90c2a18142c786190e5e1bf43bb81d312b217b45e1430f8c560c3a278cc5706b10c3e07c8605064e186439786930c2a0cd4278830f0b3a135409087d3101a24640848e428b3b03e430283270c321cbc34984f10b3a1b6c44388af0fa71f4c3d548af901a301c48c488781f2181419386190e5e1bf461b839d0a1e18548668693059a4812278c0f90c0a0c9c30c872f0dfa1a4c44384f1064e3c5c30286190e5e1bf43bb84d509b607646fb8c3b1231221e44388af23a2247a443c77703b2075c44344f181f2181419386190e5e1c4436d86fd0c2a0cd478b858f0a1e1ddc61b81d3073a13c44bc81d91236245c876891892f3449c2f58359091a25c62708c3e92d7042443c4839809238ba290c58d08ae10842908836861f247c187883892672cc41ec8a808a6b302c2c985350be224ca4adc8671d5924ce8eb896a906b04dc0d29011016235ca2cec91b061e20d20b0c13502c204da0d1cc290b3a07fc2f881a2870317cc1c048ff8b1a372a47bc615146122d647b8a8a8fef180c624429d8bbe0a72140c02305010f1e1a083c68fe71fdc191c0d506450eb606a83ac861f0c3c3f943418a2a3eba14dc341053521ce3118279006609da020c041008606523acc1f31959020602d8080898b0c84262471994123232140c0150e31036606c82808b3b302c2ce46d18da21bb2278c7c709e21d62436c0510e15219e808813505ae0bd23fbc0d51265027604e805108bd1fd67d68d4108023ea237bc5f305da1bda3f3cef31e1a10ea1e9c05107a51e662fe81a323e51da624491e68e430bc400746ff83a60bc48b4852a8def49341c0c2d51cca0e044ab4661825a2b5231fc6f70329185e88b85f481f318a407c456f8a260a3c76984730ab50eee0f08d8a82cb02c40b243b785a20cfa1d5c29523510c8e08c81c9091a07a458e42c982d62d7a07cc32309c203e41db42b19f26040613482c881f30eac2b780f90646185408083bb12e1040600c86e70c7e2e7486a89e50202470c17b8b4b073a04143089221162d04060808bc3185e17845a4410183c21b9c7a590b10a62185c0c7810109b60ac2080c1010726235a30bc2f10cd61ea41bc8295058a038c1f1841e856306540c780a500f22dcc05980b1016a107c1bd850b05620d341b4439380560e4c3fa456f81f215ba1d5c32309c203e444080f913ca03e42b783b70c2e0eac07c83230c2a42c43738f4b015218fc33090d5159e23c4084808d000a047c17880f11b02136c0968b168cc342c43738f4b0152144c2fe8019238637f46c582f712de188c3309011162e2b3c47880f301ee04b4046901f22de28146bb46eb9ff20de231fc5fd003218fa373c1e906dd18fe6b183d587c6255a1d5c0f920f60eac1ea43e7962e123c59643d58c520c8c07c83bb93ca136c57b8fcb162d061e0a88186876f03e42bc8b3e851b0f9c1ea8513051a344c87540f981f20eae270832286630edc22f41e78be6179c3248c9481f3079c19186e700be37b41dd83ab218603e4215861500320cc431f895712b2077419a816c8c7f10ac1b08fd30c2a0c9c197834398ca318c6e4433192f22ecc31f41e780be079c198842b0dd60d0a198c05f03ce3d2c2fe861508560cc41b08fd30652372419a8c648663017c2c781e704f717f462041e78dce017c191801908561c842fc81e700520cc421f827b018e03141b380011b9109ee02f827b0dfd1c8602f827b08560d0a13dc61500be)) (q (ReplayFast.packedGroup 6 0x3c1410a861289e313c41bb8c0323363c4436b918b0b8913c62788f1123360dc41fc806d07fa1102278cb7d147e3b2c78286d715220fd2151d19b076a057400c88d68483081c11582a300a612d417a88cb0bda255c1c0824117850a8e1158c850966138c103899905de17f451f89db03c20a8c222863b02ba2f0c296870e888f0ca418a899e888b2dd436b42a3840e1c6411589db0f76219c642811b0bfa144c29986230bea197410a854f088a42ac14b82a306ed11161cd84f11776083a10acb27088e0854545896b088a03e452c465d8bfa081c4ed85130a66188c3dd886708da1b5c219854b14c603e410a865c8e33090c12380b30186031c38c4a6388da2a2c18a8a6293b7216c0ae8bc30b2e116421989da93af169436b89c50c76355c4eb8fa294ab188c29949f1852a0b124ccc35506fd24ce5868a6e90671b5c223821518362c0c4998998888f111c52a473b96fa20ca33bc053096a1cea103c22b16920bcc21e82f90bda081c11386771c3a12d45bb86d6840f2d2417982d5040e0dfc2f885e7056615844f8918c969308ac5a481e50bfa138c45a815d0c4e09ac1bf4b7d88661b5a278c95709e12d261bf81e50bfa0aec1358bff10b639ba2a0ce7f1d1e09446bd453f8a7e15042a18f988a7f3d4429f8f58963b3e7c7c8844b1bad2c3e7618eb908963622537ca6f1a3214fc68f4b0d8f16052c0a18e750a8639a2581c9a51e661bca56ac0b301620afc3c74abd9ea210147aa4ab79ff23aba55ac6d71c3908ae115867709d12a8e15b837504860d221ddc561212e0dea05ec2ed00a202f41e8429b80a20f42103cbe1040e0a6c179422b834208ac19584e8845708ac4338744845708ac17882ef1b360de43de83bb0b1613a45ff886d18852a462ad85bf0b1611d40f7802b07e12a3e2198eca951708547ce4a6f8a82340a532c04f1fda17d45e0851503dd24ce22c896b088a37423c5c7850f1508ae274832b1f6a13a4195822b0c3a179c49987bc8457078c274832b0bfa18742f085e704560bd2531c4471351290e22f828e947f2e8c8228376947b0f443f5920e946300a400b811e942b0b4c03e916f00a238ba30bc5fd020a0bb430b49f1992a345c1f585a893bb14642ad90ab07351d0e3a1855c93b71b5c6f147438e4e3fbc3ab422b823e03cc3a14215842a08aa3a1c62706fe3fa4135856a8457261c10b8742842b08ac10a8d651ece160c7b249d7842a3d9a4e4c2a3187927167f88a968e87344468d46d78dae1d0a17dcb8102820bec677499d80a2014c17c49879aa6348c2c18d56860b282418247218bde17946e9412793f210ba06ec12709c626744da85fd01ba1c840ae874317861e24343811b05da2dd48e1874308660574259854b04fe10bc3a3883304c201ac6a985831a4520ce2cb917108b11e26178848d178a17942f783f507e24634063904e8e43006442d8f4303c207a439040dd936a20cc2f585e10bd217b43bc815d07f21e2425a885b08060bdc1da83a711ae0fd41f8918d0206031c06e4833930e2f0c25a8833076a0f242988928906726d425a84b1178617f442d883305ee01f42f38565060a3b7437b8597138a09b43a349c5803e27e42d28fc1080a3f0a419c9b51786271441987eb04de09ac0cc80e506f61c34822855a9067014c037855b1b4e36a441949c585d627143f586130f31271602984b10bfa07bc3098fec803f33f400f8cb2936b30fc0d08afb0d0d26c61fc837107fa0e9a4cec9650ee6261c236c46d133a103c2048d30933b34dc2058f90930f0e243704381896a0ec41c04929925201f4182496b9f423e6c2c18f6e92cb30fc0d082f892b7164489347b1974615841798c4d05f11dce4c38d371f3e10147cb44f19cca0bd2093c12709d1108e09689d2824f0cac093842317fe18742d28ff10bce3e8c17981a1202634e410c8f588847049c195886717fe18742d285e10bce0bcc17a81a1009e047c01483f508460f343ae87b08847307c211859b161a04b44ed44239d5a3a9c1ff8ea8882311ec5be4127824e21244ce8a6f17de2992093caf7024e218c0848423160a15ec208442386561dca208c3a321e230ea093c88115ee0cac4338c070dbe108c58f837f024e0a5438f8c3f212a1bcc2088bff0b4a26942a0806b09e2275a208c32b06fe0a9c244886722a601ac66d8231025a074c4e8843d082215aa491c489162d21b606390da824f2c7c093837e801b00343afc4e720f90ef61de86e723860bc4491412795360be409383550ebd0036844800d20f919868088c3f19cd1976548857f169d11b67cf8d35081a3e3a208cc6b03ca21b417c400d89ba138c00689dd15de2c3c547896b091204b425486e30cba01ac0a7400d865613742718867001a104455189b514c6198423d8eaa88230cac26e8945001a138c23684110ee71dcc499c3bb0ad70dfc1bc9057052a3c7a208cb31157a2c0c54089330ad611ec1cf841088db147c8a583cb0aea3e42006c4e308da16445e1800d005d11b6195861d0bce11b43de494586562ffa495c50d19451c4630f822683bf270c22e83c30b222f7c22f804b001e077c05080b5232a4002276c6fd0e2230dc8ed84ec92470784007491f87860c8a2e7c5cf095911f68118dab020a0e7423e491b8c321cbc2878ab524211f061d087c08a8f14442a34887938a221c016491997be) (ReplayFast.packedGroup 6 0x10f40158a5d0f8e441c80382c481bb0034081832b01ba0dfc17c82b103290376006811502060cac1bc837f052a003c2fe818b020206440d387a504d60da40b580dc83170cac1bc837f087a0bcc2f686c716e6441c0c84103801a17f40818bd506fe0de427481191ada06540c7899d2216189c1c08b72820700342748103123e0034274830502061bdc4bb811916de063c0ca800f0bfa216c0ae862708aa12343c486d709ee2e8400e8a84820700342748119032a0c140818323111a24640f480a50a6202c405a8ecd0a15040e00684e902320654182800f0bfa216c0ae8627020601343668b7307761d1c356924a820704640e489f5092e3e4c4c480a481ab14c4313403b89a60e1c28b85150f51007e08a82f108c5003e007801f065600ec2c580738c3a1784363403b801e003400f832b133a00ec1e583d106fe48341c58eca80770cac06a811912420e0417a924b0bda3c1a00fc00d09d204640ca8111009a00ec1e78389003d00ee08c818f01aa1cdc1d8838116de001c0f78928803f04640c781110bfa426400f924b1b92419c487401f822204640ca804d079e0e3c36683bb12ee17b42f3912716e60dec2ae8538801f003c00f832b17fe2dd200fc433001a13a406a811903922f145f68497032a3e4c6ad83f0801f17f4006800f06562ffc5ea837f06f2366c15f82b710ce080c38681af184a41c4238886d0e0e0b4c21e8a9b0d160d140c58832801f0034274811101aa04640e4848d032a125c2f285eb0bde12547c98737178601bc5b9918d0a720dea006c22b136a01cc115800d001e007c17882eb096200ec2c583c30546466c76691830ef200047fc8102807708ac007801f00a60034215924b00de1cdc83481fd1be5007e007800d00e60c14195822b096a0bdc03e891905aa1bdc52f8e1d007622d4611801e807715941c48552801f00340398305065608ac00782f105d6123424b85eb092a00ec8cd80631c39017e5b08ce6801f08ac0398305001a003c19585fd0d0e046c17684b300be3874310916d22f202a40da850103a2184c76e874706ea2a8c0e6834883a318842fe830503a20dd478289311d2648920e8c5c50b42168c07280c8836b17f4006917900e60bb419581b5005609fc30986e103a109fe0da86210bfa07345da8dc70aa9074631085fd03a20dd47828e930ab507461bd85c506ba1684285405f801a0744215805e83a3187c1158687096601cc176800d060a17f436b844500c614042a583eb077d017e02f80638dc21b5a02fc073001a17f41158b7d00c6111461485fd0d0e00ac0da824703a2046c05484b305da04d4182800f0656361c1cd854b04fe17141ba82fb00be15ec38742fb8cba01ac17f8797130e26a210ad18300024204824910880771a2c01d8d66836b0b4c8b78fd10aa9003e0da800e83a32e241ba8000836b162c28b84b680c71c1c5f684331361003e2c584b70be2145410a400d801a01cc1958de2801b08ac007806303c206d4039832b10b6057418485fd09623fb400685ff0b0506d6115807300c60bc4195800f03c2216c0e983090f121234390800d0b121864314872f167e1bf43bb91f71685018e0078063045601cc0158015096a24a2031c44500e60cac0078015060a009c231885b02ba08ac015892909660b542fe806304fe1b5a031c00f05aa01cc1958015060a009c231885b02ba146c0158bc303a21d1c1308291058a02d41f886d6801f01cc195800f00c60bec17881b510b638745d08ab7133e29c40968df519ce051473d41b5845601cc007806305f6014c178832b0786079429880a917861de40cf81b5046e057407c818110950bee1158073060a0cac614813514f21982031c22b00c601cc182800f00a61fe419582fb10b605745e182eb03de16543cc85ff061200342c1c6190e5e1bf437f8e5a80c708ac039800f06560bec42d815d096a2f0c031804d003d154e2f885e70aca46347c6881880c70c1417b86f700c61594100874716e6007e035801e876b1f84105855285f70bec07c800c85f7003c1158073076a0f241828e65125214c40ae8bc2801f01cc182832b0456003c61481350b06198417d84448b070e1c08d846285f7003c278822b00e60c14195800f185204d48e186610b06216c0ae82fb091a046c5e185950e75198642d8e1d174201f44cf8a71025a3a34330821b04163a8c2b08e948b0701cc195800f2386216c0ae822b060a0bec61481350bfa160c2b083750c4e1a1c08d82ed1cca361c3a185ff0e320984159905d13ba0f5c21990b50f62197403582fe8f63272c4f089af17f6270238cd1c30b2d1c3e560806b0f2d19de761840b1d71197679c8f610416350217fcce705fe34722c1c00f09e30eec3a342fb8be6125410ace6505ed003e039822b060a0bc400781e9002608ac039832b10b61e24178848d0e4204d42d28215048327147308ec50276355a10ac07304561e2436b40dd93120b12006c07306120374006407392ca01ca103c2fb0286052c73b8e6b0b0639f2039c20700e60822103c07305e617cc2f685e70bfa1ec4882837682272af468a4073840e09041158073096a19dc17a85ed233501ce1208207045632144cc82ef0226046c51f88cb10ce17f427184b309e201cc10a837e80e7162c8cd897900e60ca44cf4215856e20ec9248a3f03de38740e2862114ca))) (q (q (ReplayFast.packedGroup 6 0x17f45ea837f039a0de414a82c501c2065431f84c1099203741778a6481831bb40ee81e302d9022600f808906f205348384089803e0dfc044919b01120aec060800f003e13541bc87bd05a60bbc82b8cbb0e89030600f808906f20adc0a680dc8113007c1bf8089018217f4069c26b0c4d030600f837f0182007c17a82d703ea0a5416280b102621d12060c0891746232c00f800f05de013c8cf84d50f7a1d740608cd909ba13544eb80d3023d022600f837f003e02220fac01f06f1067e30f86230002380c52140c18bfa0e0205ec3cb15690226179820905aa1582041c3ed0ac9007e00784b906560c1405e801f0c46187c060808902ee0dd40008179084211041fc80770faa14142819227193e119411d8083033e1a6c17e417785120394310837b062627240fa40898c4204440448e1d098e141428189b11262380c38691148183007c30f8621017a0cac00791dd00020dd4144831309aa03044e481f501cb066c3ea823a818318840888e1d0796131c4d8401f817a0cac00785fd003e030426a8bc30eba039426384c90dae11540ca82ed0d6d039670e8ba10fca2a1200fc00f060a02f400f80e50bfa189c26084c90a0a07f40ca818f16e63e4c0bb41fd8bfa043c08a82ed12f617d20c5c1e50a69039600f80bd0bfa03941e58627023236ba072c32b0bfa003c182801f039a189c1ba88a704c241740c5401f817a003c2fe80e5003e0dec31381af0a6207f40bb818e83fb17f400784d5022a0bb42648724803f039405e800f0bfa007c1bd8627031e36440bb82eb0a5a130426485f482ef01f417b84fd1705007e05e80e5060a043c00f416786c623ca072c00f04ba0cac00785fd06f61f5426084c9220a039442d81fd05e21d1a072c32b001e0dec2fe84c10992140c2638dc9156a02f4182800f0bfa0b4c1ad81f3176a03940b380951b0a252a05ec32b02ee0dd405e861f00020bec14385e914a90bee000861f1fea188470e8287136103561b883ff02b902f606a875d0179049e5058848817b03543f585fd01aa049c195800f0e0e135442d80bd0faa017a093c0d50eba03543f580d502ee003c09383551e22116427e905e824f0cac007812700fa062e0c58e1c824f003c0bb837501aa0c1419582ed22e6116426386d71c3a41745f381c7052203cc0938d8b0449049e39b811b21562e842488126848327b40f2822b8be23b4206ac241045617f406a8241056208ac182832b2336246417b8d8b0bce0eec5a585a50faa017c07c8126856312d466c4241845609040f28c60848308ac0bb8305001e17f417f82eb03d207841b48241099a130c393852d07e63154158424182ee08ac17f81e10bfa003c18282eb03d20da45d182f11a8a0cac8cd919f0dae18ec12084d10a2a10ec17d4241865617f4007830505d607840f483690c760bc42d2824085f7296c17d827f028a154217fc22b02ee134c8df91c30a2a467c82083f30dae27145b4842e8457003c115825d89aa0f2a115c17706ea0cac00782ff05e20e3c12e8d5f20ba387436b84cf00bf08ac02f438f85fe003c0c5817706ea0cac70e8de320ba0adc41d42ff82ee0e3c195837505760ae46af82ff0316003a17fce1d174201f482e8be714b2267c2a681c70e7a2c3c3aa865d027e0bfa1c7c32b001e0e3c0c58de287370a4c324438f801e062c0bb800f0656387416984d51b162a8a17dcd1d0f2e0ec2158c5bf233d073628285031261069e1da8cea82ef07340bb815d06260dec822821305f905de0bb875d034d08ae1158c82834f05dc0e682f105d60c14195800f0bfa135438387eb034e11ac26384c912fa1f2436b422b828a37c202fc05f1999069e70e867b045505de0e6800f09aa0bac182832b0bfa0dec822839b03d207840f28f7b06d22c940bb873d207e45bc0148ffd05f621b41f986d682ef07341cd81e50bfa003c19582eb05e20dec82281e901523dec18281e106d22c9426a82fb02ee133439282b1034e19dc67341778bfa003c0e682eb073607940f480a91ef60c140f0836906560bc41bd9045164a0bec07284d50dae3ff428184fd03e605dc1df42b181f20e3c15843bf877e0e3c42643bf83fa2a242e582b0876337444c9439b839a0dec82282f1001e135419583cb073610ac42d822b0dae133c0fe439b839a0bc41bd9045060a0cac2359125207e0e6c42d81fc87370dec2e280e50e19069e0d3810316c2102c666422b97421d3c5338109109507f63a78761045607f21c7c4530e9d0e2e261855c870307841b4c51305450bee2d289c50c763e046ab82111ecd0ac62b88876840f3384675840119d20014103817f1c010a8e24e849b005909fe3c6879f1ca108ae115813b028a39a41088e6c845708ac70782111c1508ae660813f0422379a103ce150802385a0fec13919cd07461008746839b07346c584f0839b135400741b580520f420d3cd5519123c3a0c5c4c70dad040e7848ef71a91037621e8368801f003c187800c801f0034081832b06fe0de40078a9b220e063a007c00d01ba2f5408783c7001a003c08180dd0656062c1bc837f052a069c13491a8834f0034007810301ba0cac0c5837f1746219c1bc829507b60bbc0c881a721f61fac3588bff06d22ddc934801d0a1611c40e689c5036a26920e6c773036b1e2c4998b31040e27320c5c32b06f20dfc14a8bd50dda) (ReplayFast.packedGroup 6 0x108a11dc7d710ae301c55940f7864603ea01ac00d01f617c416b82d51ed6003a006c00d006a0bdc00980a901e2009c123806791062b4447983eb131e02346be403580ce003400980a905ee041407980f701e2256400782f3061208ec01a827d11d21aac34080b30f1d08ee184810518b603e411d91c1203e0bec31483e6847703e4184810518b608ec2c591bf073a186439787350db6194c25780f915da26ec57985470b7d08ee184835707d9019e614800d80ce0bdc18382af221e04d408f806923820dbc006823a855f0c1c17b8067221e041409a811f008601444ac800f05e61b9c184827d883e0f5c62d83b304fa26bc15789d484fb09f42bc83c50fae2aca13ec27d16110ece4308aa915b626ec57488d1011a04b42bc8d88855f15e43eb423b86c20cd416182ae80d3220c56888f307d601a411d438f8c522882157c2af140e1a547bb423b811a35e20a6ca2311062cbc1f5806902aa398a034cb4103ae23ca033c5fd0c26053430f82f7020a08ec1d982f31b1604d451883090402091c28e85f5090e108c1c780670a5e01a42b48a1680cf15040338686884703e462d86190e5e1b6c2548a0315d22bcc3ef89ba8767184c0a682f70476256400782f31b16047c184896f008646fc6c5824704020d5c4fc85a5131e3d14791820b1a490d5e518810518b603e41e3848705f743545df86188477187c2fe863a829b0bdc30985fd029a0c1c08f8a3100860bec21f8ed4829b0bdc0828959001e0c1c6c58a31040225bc21f91bf001e14243af860b047605342a9430786462562030c0b7015a02e405d80611fb61d1a11dc23b15e10c0e05480a7002614e2157c2af148a0abc34d42d19b8a1dda154d16f048611820dec7950dad06ee1d98dc081df3fb4394408182d206ea034c06913a615a44ec40698c160b440348b350f462c2c91c8aea80d30c542b481f90a22108a033c067135a26e44e989df0ed226fa033c60b05a2019c5a28b350f462c2c2e58aea80cf0c54168860b03f2161428884230cba14440fc831505a208d4241902b03ae152437d806900ce19b40de869d0c8616d41548303060e20dc07783570101108e5738b07084612242ea458595922ce4588858515e11626573857515e914be2c48b388203012c080432389c2003a18cc7f306320c8c175852e8ddb0234304c4270899130616884c08a9318240fc85690a922f22354c48b12350f4e1e9878705ed1a6e15688b28d0f28044fd91e714210f5637383d50ac908ee5758af50b3608ea330c5690cc119de1009013202d19862878b650e11182e30589bf0c0e2762305c6090c162c2a32ec8cf1182227447388d911d60e9430485690b97122445743ed86120fb20efc8a903bd154646c808d156115065788b4512562b22284c32907d90e3e59a8b0713a60e3c0fc812d1d1d13ce7708e8d027e3432241c1d70b962f243d14257825a07e42a0414d829a1984403414d829a239c45188d911ba23042888550829b4544156865d046a095c36f8c07029a26fc284848284af04bc32a8257235e13ca330c86b10aa21944168877104221ec92f84270c0e120a32eca17130228344fd8a1b03f2109c0468f491a8a36fa2c4c569168908ee11d8af08907144424144f3811a2b1a1f6c0f90b121864397872d0db61bbc34e862907da1974279808710f2109c42944f395de109c55240af83f204b405743ed8b1219741f68ad7010e218a1f6c48f07da13cc0aa881f115621d232ecafd15c2301c43444c99b0e3a2a17dca310e3e132216dc2fb05b50e3e1c78b3884772bac288823a8c771f9c6278ef28c6f233c553808d10bd17fe6748ce30009172e2948b990a1a2d122c2c50d09122f8a2c1cc891921108e2118b068aa72d3c56689e3162a23bc43f8b2b0d52287a2a8c59b0b0912c624584b08a7302c40b845059982383c678813b1cd913c609c8cde89a304fc6f244cd8ff63882264c51d2145130e30287d687db27fc1f684a88983122c70644b389aa434a121c0c304861bd2258c3a521760e1224ec73d16be06ac1a5449b9076125224bc501019112561a486f506cd09fe13f879702761f1214dc4b5053512466a08fa908163ec2231ce4d1d6204e478044539c8e34ec0a28efe87db20ac08489fe87d72c6409689e687b70f6c3fa4149829233140a58e12829305240a38cf487d321043f1884487b70f6c69d84071f490f6e20683ff1a790f263ec8f74853728c414d43c7a3923f521dfcc71077e051c0a08dee877f384c09e8e70876b18b451643b187921d8a1c7ca11046a238a1c0c7271fde47aa1b4c40d081e3e9a128cf731e6a09446ed42f5818e437a177c2f505de3e942048faa85eb3eb417a8fb086b72bdc8498af285ff459c13942fb85f62b9c1cf83a315810bee1d083a3154d0bd61fe8fa885df100c1ff8fa6856f18b454b428793660a1c0a5814119b90a1e738814319e9097639e8bcd069508ee42f8ae314022a9c2c28ad883fb2c6457c8bef110507d64fc8c3282db271c0c840c182c603020a6cb2120462baa06ec78b1a6e3bec09f8eac81830d745f3400f801e068461f807500fa02cc05880e30f1d02f60d08c3f05ed022631b8270803f3ae41fe8ebc801f007c00783790112141483840898112003c26a801f06f20dfc26e8bd50bfa189c0d780dd0fd60304113826b192e10f41f480bc81bb)) (q (ReplayFast.packedGroup 6 0x17ec2ca86270ef22d5c51b898310460b2c4e542d18ef2185440a891312ba0b2e0aa833317c907f60fe817501ea019c31482cb22da279446388f08597444444f8caf130507f6033817501ea185444990770b1a45b4489823519f219b48ab82d082eb07f40ba80f5222226ea0fec17501ea0b2c888882282eb019c07a84bf0c2a05d483b83d7076505d630a90770b1a10d430c895d0e5e07f42cc84ec81eb019c30a80f50b2a05d443e848322da41f2241c5fb143a0c863138b57005e055459440f5a22605d4033896d22da135462d80f50c321cbc29388a50642236a23ec3630a4e18a4397862f0c3110d64a486190e5e1b6c3ad902282eb25b40ba89e10c0a1ce43d540f5901220544178c5b03b603d21ebc59505760f5a212c5991be507f628087910b1a23fc2e18c93086a24c2033c51f01f20ca4033831d03a626bc30288ad1595019e07d80f9065207f400784e1063a019c30281d3098622b457943b38e6a1862033c32900cd0856169868a80cf07f400784e100cd07f607c821503fa0ecc10a831d03a626bc1668c1115950ece49c821581f203ec2838425063a0ecc10a84498c5218544f2911120f908560f682bb0c7a163c89385eb042a1a3424643b3863a074c1d989bb22222bca212c31d03a625b43bb864d0e6a12fc30c410f821e09da211c3a509590c86083860319150c7618e80fa83fb0c840fe43ed874229821c7c59911410c76194810c83d7042c18e4181802a23da022c30d03d5010630f8ff5000211d40d7842480633f6c0208079008a005443985ed00860bdc2f58047091a2eac3d78621048e303460c861f002e188c22f843f183a2e3c224803117ba0604428823510490d1e20e8d92845744341a341fba286189a030c01100c1065e0c8819501e629ea086c0f9021a108c115839105be065c1f6861508a2076430a838e821b0e4411583ed021a11f430a81d903f60e3e1c782cf182241f223ec5fb22f21854314907d1102143c08384c4821b0fb41c8847d10ae2aa4565810d0a1e131223ec1d905be0ecc579850f0eb613121d9c2df074a14ac38286710765065e2fd91790c2a065c2708ba11b3e0ccc136871d032a12d423643e797aa13fc24b4391845609241c883e688c3209c0c84391885615e41c843e787ce003c270842384560fb421582ae87ab41741ba83d4855f18a431782ae87db092472d842b04550f9e115861508a241da1ebc8a10b323a620fdc58f05762f8448291271bfe1e540fd8312878302cc1e043d584e220e41a743c18d7e0dea1dec42707c10ece3ad82e8875f0e9425387d68607308c88780a713ea0c0a115c0f904550e462be8b3e85ff2f1c6f0422b85fe0c8c11542ff849208ac00782ff075e0e421d8c4db18b50ebe0eb800f09b6316c30c872f0dfa1ddc6028acb074a2bca17fc9d515d2181430c872d0dca136c2778b088457092430a822b19f20bfa115c96313aa08ac4724391913e230c26188d086df0e941d08a6886af2f3c497433f9a8a2e54053410f8092043a183d1c11695045e08b8194860713544c442fb949e000213ec6150c5241dc86a823d04f9092600682fb123a092217dc2fb123a225217dc1a3123a0bec07c822b06c50bfe1998f3085f72474006907a8597043413ec5cd215a186212ac5931bf909263148321062e241a11dcb790d2d08ae302873923a107f618b88f88347164c5368226829b24bc23d893881831d2c33483d90f7100360068535018208ac00640c1801a030417b80fb001e24145c287cd0a99043e17f854d01660922060c00d0182068c0ff8513047646c42c98c6b061203e42fc86190e5e1b6c23e8b57037103061ce800d1816291c00783c1075e0e44082891706123d2c8d880f90c321cbc36d87d303f90036006827d14120954269827d001a043c1ce8a0904aa2b4c03e8105087a0c243f980f9059642c40a680c109b62d2c80e8c5b0bca18641a6872f0a16262436d919f176e30c41bd882700fe12bc46842cb8c2a003413e8a0904aa2b4c0078b9c84fb09f48e1806904fa470400687f301f203ec00783af07aa1b4417b8309020a0e7426d861518b6186439786db095e435213ec10f237e0034034827d04ab17c428a851704a909f600680f904fa0b2c07d8615236215ac18482ed0c32063c39781510d4618a41b1907d067e288213ec10f096e00348d887f301f20bcc17b83090c321cbc36d823b0c4603ec00786150c2e136c309410f801a01a407d800f07820ebc4ab82f7021e25ec569800d00d203ec00783c1075e255c17b81050da20c248d8839d0fe603e430c872f0db607f6257823a817f08941ba8348801b185400680bf029a07f400791bf05a601f46c5916f1c5e0dbc8d88105087a0c2407c862921aa00d449182fa847718a457b41fd9b1628520a6c43d0c2a0cd205fc00d087a01f4169862100d2185491f8c290236003c4bd83bd09ae184c745400d80d2185400680fb0f9a003a034c8cb01f5019e41189bb017e17243eb400d81f6003401ac4db001d003601a800d05ae019c0fe813500d2443c1818c2313ea0532033c03500ce07f60fe89e680cf00d400682d50be60ec4123848d221e40440334035801a00d407b832905ae04d413e8c5b0af208ec1d9910f060d08ee30c872f0db608ea183c3b3217e017a157c62915ee1f5c250427d95d22c2443884890212) (q (ReplayFast.packedGroup 6 0x6c46b4846a836b0fa422941b1801e0d842fe87070cd2068480981351ad2449422984c307d21c8c0b88bb880ff003c19a84e300fd069e1b083db0f721d343a587b707b20e8c2b38fb880ff028c0d8807f014600ec2fe8707079611120bec58f00f201d415e827882eb26144f48a2710620cf4514407f80fe35a4051407f8076003c19a80a300fe48340be407f8076003c19a80a300fe069c90682f720ca1b1c17b82d500fa091c0e4830f001e0d8433485fd0e8e44fc78283f7085e06d445b88b90ad205d20dac3f70e8e06d45b9801708762a1c5498a8d0ad22a520dac25107920804537836714fd069e051800f066a01fc27181b10bfa0bdc6c5870720ca0cfc0d341b18e3a2e5403a41a785ae04d403e800f0e8e1c8c57f873f034d01fe00783350076028c1768c3f117606c490681150d8e003c0da81c72082080c5c580b320ba0294334807f194a1e741148f68836b003c2fe87470e462dcc0da866906c209141e48cd7040308641118f1883a32a1c1b78a5a836b1fbc164899714d629d452884bb150106c645d84e3090e0cfc38f8201090e003c61f8747030219a41b08aff04a20fa40e881b1055e28aa0c0c225092a0a5482e40fd85d617f40ee861b1f9a36ca051c0a3007603f40078335030217f431384e303170f2c22a8194830317f417681190c361ada0bec4e3079503f6051817d05e203f400783350d8e09bc0ca40fd8076028c0be82f10342003c07e417d801e0c3c0be818100fa0bdc16b813516ea0ac20c0c17d001e0cd42fe82ed0c36149418786d682fb0c3c0be82f720ca062a0bec2ed061e003c2d289c5085e071c8208b8b069219a47d98f3b043a3dfa095c4f31eea09347be40a3807604ac09380a315f60a6c0e78181002606d2095c0a30076073c1e5812b00a628f2095cafb001e0a041008747206204aa07ed013058611ac09a84c2814700ec051844f214e17f40d09013001e03f406984c281fb068480984ec8147073c007824100fa028c82c807900ea321c81e80b30162004c1af817101fa0bbc0be883c824f15fc2b8857b166503f63348bb91092282c23140a3839e090403e800f066a186c2fe812701460aa407e90650a4a0ac2051c07d001e17f43f582f70be60b5c09a82b107ee0fd406380b5002e0b1c051808885630d841ed805f0ae21ee2154c00f05861d1a0c0c13500bd049e03e800f0bfa19a41b0818b01fa080c10080b301860054013802b02e20604050805f1772049a120c00f066a186c2fe82ed187e1c7c29282010dae062a0e8c7531e01073e00781ce83171694095c9c5085d00ee0078335232200ec57d800f066a04ac30d818b1c720c641618f6d1ffa08042608746825700ec0ff82410076003c19a861b0bfa138c0e881e905d604ac39241d1801e0b0c57d828103a107fe2fe812b056100ee007833509ae07fc15484c5007638e4363901303d220d42c584ed8586130a154c4d7001e0cd42fe861b098a0e1c175876d0bfa149436b82a8893f20f41ed42a989c627142d2800f03fe0b0c1c3901305520d843348fb31ec6084c7bf42a983fe0e1c2fe812b224a07840f49013001e127424d80c70552145421d80ae855317f4237849f0551135e1788c3f001e0cd42fe861b0a6e134c8df85930bde0b0c76e874683ff27b40f285f103fd131661f81a115f60e1a261c50500be1d3c3b08229042604e466a40af84fe264c41f8a4b14a602bc52642579c3633ec09d8e78834f069c40b88471086095c3ff44c18bfa36d225fc3f707ea02d467244b7878637020adc15b110512b60d28190895331ec7878f130b723bc20bec5ff19c20ff40be8ed702fa2ef470344a7a4ba129a168c98905a1129e18f8960892f001c8f24487a49245cc83444838086082223ec5691699052e0a58ced0286399a129c0050ff6094c71b4451861235aa0a5c1410296334a221c15103210fb637e91f6875f48cc211439186de484a1b3c51f15420e941f642d1a15e324a157c7c114490a2603380fa81cb2e341b3409b8136421a03bc1a90a15019e19480f90596003c16f806702f60abc19184db18b6186439786fd0db601dc1c881d30eee0eba03bc00f0b5e0fec2fe836b088616347048707244e01e41fc828900ee03940d9866f09090abe16582d106460aba224c5fd0c3e2d5c356826b0cd606521d7caf3075e2b2a168c2cb00ce0b4421ac09f0b2a1fac234845e85a30b2c00784db18b61854168907c859703e428382ca87af41bc1bc43b3866615aa165c06705960ecc04f8595244e027c0c8859509f2116a1e2c33318e50ece1d9847d20f60ece03382cb0766027c48786b111410ece0338615003a0ec61998e0485970b2c22482cb20f50c863568c3485971854228851f03fb07b408640678652019a0bacfad0a8a3d8207ac2a720d1019e07d80f901ea003c1d8806702ea165407a800f0bfa1fac165862909c2143c2ca85fd18822d5c0fe842b14422bdc2608b2c859721f41908fd682eb03d4033817505960b44314862e85a3234c1b142cb801e17f438382cb249210740ae42cba17e05720fec9bb0d52272a0bac0f5001e21f44f0817509c22bca0bac109078a136c58940f580ce05d42fd80f50c2a07f42ca8627146e2d5c16882cb059a11243028c1103a617ec2ca86270a1e0aec1eb911517c21a5c2db85990466431c1ce90dc8597) (ReplayFast.packedGroup 6 0x315c03c83bf1c8e00147258e490e7a01345dc84b901a21e840d64119987e01d481e8119077d00fe03c8dcf019a315c7c38f83007a112c01f83bf1c763c2c322864b21661ad431a815700ea40f40d080b101c6004c56f817082af0fec20d8f891f0a0e0c0ab403f9f0e01e46e78c571f06112c61f804307f6106c7ed8f891f0a02cc071846507063ddc2dd806f0daa42cc35a83dd007e14f46ca8bb11e5505c60998c5909722aec7c24131826204ac1df84e7187d055e0ab83a90ac601ba09dc195032203cc835413189ce137403a801913160cb2095c04d09be01d481e81198162004c09841179dda084c77341158bda0bda07fc8c903aa24fa055c0ab083d03f611a869f13d6482a077c3b90221030621981b708ad02be25a8194814f138426a80190665028e02586ad03dd01be1fe8748809b04d409b80130f6500ee2fe838d07a5008e0618022805b0b24285402381620b1a00cc00f066a006430680230c4217a41b08001086642942ae8473054243fc8cc4023801e0cd400c860d004600ec01683190a2602bc077402d8046003c19a803b23420064051802d23421834175804d00a603f40f7806f038a0302026c48d0bde02ba016c977039230a416a8565071200b402681168147008c00783350076468400c80a305d6029c306867b0182146c28c85ef001e17f444382850486126c0638757017308fc29d855a814f003c1b085fd066a006430680a305d62e5c0d08023007646840578161014e046409540a7801e19a405c8361034203fc36385ef0c1a17f408a87eb014d045628c81a10b2e078c1378d8716ba10fc13f8a510aea295a07fceb11a8204ec72640b98bde18342fe8dc9014f3e4c36440a38046003c19a80190c1a17f417b85f30be215940518389231a029c1f840a3814600ec00783350032008c03e830f05ee0b541b080b901fe0452095c49106d234fc2048d3a822b045408cc7b70e9a01ac2bd83a31a9103fe03f85612206325205cc2f705aa17cc30685fd01fe02e43a340ff8ac23c1464a40a38076003c19a8019004601f41b080a3001e01f433482f70aca17cc187860d0bfa03fc1cd8115822a3ce47be821b1a8104560c08d2904463c9207fcc950e8e11dc88140a385ee17cc30685fd01460e6c05cc64905421712051c2f7061e17f464a8f050e8d00ee0078335003200ec057851309c6028a057c2eb0c1a17f423780c10e42413c0638756814700ec175800f066a006430685fd172e00ec175800f066a006430685fd0236006400783350c1a008c01d82eb014601840d086d6814717f439085f50a32003c051867b0ab6168c6b4849a814717f438385f503a6028c0578b570732167423590b502e203146ee40a38342003c05181bd040e1cf407f40af950e2a4c53481d10bba29f201dc1cf0075029e063864881470d8424f403b8046006401d8c870aca0bda01dc01901461594828802300fa028c16b85f30032003c19a8565086642d409a82d501de02e4057803b001e01f421980a70866116423a898917b60fc2053c2c30e8e425405980a700be09fc2bd818480771fac00c8023014602bc03e856505aa0a7408a874704e2425405980c7007504562b08a9f192902be03e82d70be6159421990b505aa35a400784750a16030c39180ae81ff0d841ed805f0af61eda077c60d070e317c14090950542031c40c90a88173008c00c80a30aca4144007807d0cd20b5c2f98565086642d40ba82b7001e01f433482d70be6159421990b501fe0d842fe8707036a2ee46b480a90abe029a051c02305ed00ee87a83f08047003c19a801905da0bc48088023187e045408c85fd0c1a00ec05c85f507263564051811b0dad028e007860d022a1b1c61f803b017a028c33483610bfa02e42fa80ef023711d43ab40ef82320e4c7ef860d0172071c61f90a5054203bc45d812b0236060610e82291a0d046e7768e9f027e34a2077cd6909fe16a205cc5fd0bde1ae405c8648814717f4796839b16e6028a01dc00f01821ae401d8746818317f42fa8393231902f60e38495053e4172051c4f70321008e61f82f1001e0cd40518023017242545a3874681470bc4176800f066a006430680bd014630a408d84c881470a6c0518a31187e018a05ec2f103fe470a051c00f00b2028c6c58c3f017a1d1c68985c4817b003c6b48180814717f4383829b1b1630fc05185c50b4602be84a8746814728c46c5860d001e15848c680a30b1e16f489f91b48147003c33483611b16412c087897f207622ec0e8825080ff031c8bd4061801e016615b8a2c8033003c00c85ed017a18841b08001084205e40608440807702e405682c10e2a0b1a00cc03b004204d4008903d0032017c007833500760bc45a380608077003c19a84e300b201fc17882eb014600ec0078335015e186c2fe8dc9031e11ac788816b094603ba057c0a300fe003c19a805900760bc417585fd0c3637240c78f1109ee03ba02cc00f066a138c2fe807f05d6003c19a861b0a4a0684051803b0e0e0f2c36b803b014601fc00783350c36069c55b82f105d6003c2fe870703620f2c0d085fd0e0e404c0078059015d06c613191090166125202cc5fd0362031c05a8473092a01642e241b18e0e313c21d41a780fe0bc417580a30076003c19a85fd0c36069c029838d241a0f3a0d3c4e30bfa14940d0800f034e))))) (q (q (q (ReplayFast.packedGroup 6 0x107c3a086130a6200ea089c507155502be31080b50612003c23a850309d217ec8938113034e0dfc048807504da02bc36b41138c421fbc8cd84a681870c242fb84dd09ce138c17a886d0c3a081c1bf8c41001e18845ba80e50186464482081bd04110396623813a8187069c007830906fe1b5c0c58593233d00b61848113005a06041b0402d82260c2430e85e709ba2ebc016835d06fe07cc28580e102d60642016c0e5018600b2089c3090c3a179c26e8113249e0d2c0b1850a82271374853830909ba139c271861d040e0fdc089830906f21d1414381050e961ee43a686690912368477186d68227139c61f8116803f007c177813d0f721edc2b38112822f139c6c941139cbe39641fe83471ca903a60fc803881bf144c299881916f502ae592800b0b1636948f683950155016e78191c10a26178476a841900b503666178dfd16f6014c36740d5985e105c5bd40d183ae222a065c0cb01a2355c10d8f3e81a308a410e8d0e81973e0469682231e5102461bf89f106f1023e08b8f0080f702cc14b914680df37244e3405b964a10c456940478242047c027843c807300e4772403d81e206c201cc039007a34540238e9102721aac7184047807a345401c87170f2500f6032823a807306b401e8ee500de02c406f8dbb007205fc0c18ed91c621d44021811c807300e47a78f5501be057c6dd403d80723d3c037803d1dca03a40898f55019605ec0d680e301be3d1c6dd844b01a2191c32586310c6a10dc7ac80d51e9a0db40d9403980de00f477280e902263d5406581cb1a2a038c06f80471e8e36ec03d9051083a3d4402d8465033606741158e31031a00e4048808f0c8203643398f4d05061ac47ac422b883a30fa0cecee50396345402380df1b76066c20e905100de17c42f381131eae157442384390a7d066e03780b102f605fc0c18ed91c621cfc25a8c7c81d306740cd8f4d01d23a420e5c065035b00f403785f10bce02c46158c2d0fb61bca048c06f0be2179c2f980b31856092c127822a807b08fc01e84c71ea100f60e58f4f01be36ec01e8f55089612e40d686bb07be4344048423f89961bca115c22b1e81072e772823f18ae34520afc44b01c63d1c08980cb01a2192c31a824d0909024606f8dbb1dca3c2c71880cb01620244120817b02fe13ac2aa8ed880df3d5406581cb1ea2091c6dd823b01c63d1c77282511e9e112c01e8f570b7601bc36a86d321660f7c86881ad048212e40af425198ae08ea120c0cb01623c2c048842d0481091e06f823a847f132c09f8e9081b30d441b680d906fa1eb211dcee5047e34520e5c1cb1b76037c070820e839702d47ab90511e9e131c0898f550196112c1288f4701c6345411d80831eb2072c82a8f530efa16bc2d5408388ce020a0e5cf4f1eaa112c08980cb185630b42a5839703963d4a11dcee50da64344123823a84a33d540458c2d185602d47ab84c702260a9c2dd87d116ea1d5c54b854f0b8909362dd8f56848f019405886f3099e1c02120ce3104823d4a089cf5502263d5c20490511e9d044e1fd8f5502263d441fe8afb1e9d09060bd817f1db203cc7db423f8de6051426590111c6108ee7858e30845b0b2c92e4225855a075c18a81f9043f40845e44073865601ca105d0b10221081e306861109d1080602a8e38825338b4666820b1c6901562f48de90402164c1a08ed10a660ee402a8355188e2c9418983f902ba16ec54b840320a20e9a02ac20700e20154059812904e9081e30f85e90bc2057476a84211fea465422083f908e6100c2df8557138a10a2100c5930bf2027c7e685e908d214ca0ffcc47077907de03c874683c70ab48e881d5047507461998c12839f14a433185ce839324147c9821e838b40547c981bd092e07c20dec32103d9062e3df818a836b21641448946836312d45ec401f836206d400f8ec2836b0ffc2018eb683633af475d84091d6505e612984cc81ab1ba435840838b6211fa036c97b22fd00ce0f68c21005f00bc44c81d9112100be44c88e2805700bc00b8083005200ac0198ecb00da29dc06a84408067005c0418033062643dc17e4033805e005c041861f005200ac84b80011fea29dc4d8402f802e020c015802f152e17a42f0815d0066120421485591fe100ce2b0909506260a842d98428805f005c04185e1005e0d6430e8446805f06d400b80830c4200ac0e282fd005e06f40d8402f802e020c01581b5038a0bf430f85e90bc218848aa908d00663b2c036817906023fd42208669067615742a182bb005e08d445c41c58c4615845179094837b17a42f081f704262f4c2ae8a8f062506d600b808302b906c64ba81f913e5020e3108c4700e202d4823819e804b009404182a2834f1dec0c2c00f1b5906060d783d682eb144c306918d209e031c15083f1215105c60f2800c82a715b415681f9045a47420a3c2ad03aa054a098c60d0032187208cc335001e0cca01fc03f02620cd41bd803f02620ccc34083350016038c7ed804701ae003c7138139028e046479a820d1eb5046601f8131066a0ccc007868101ae002c17b841b0aca038c7ed8047070e389c09c814700f2046479b820d1eb9051e75884db009904661c181190a863c646de86331ebd046659b80670a4636c40c1819510ed00fe098803f028e055c1be80e31fb6010c08c415786521a5208cc1190836) (ReplayFast.packedGroup 6 0x1ac1fd80ad001e25744e582cd0056162c2c98b2d11be15fc05d402b87f602b4007895d00b600ac4e582cd185e37f41ce814309b2478457240ad947600ac02d818b12ba138c572810b09ba2c0424480ad04aa164c069c1d3185e0e7484e40ad96022b944ae88df03aa07aa02dcb1b0af60fec02d8a3b001e25744e591111651016e00484e315c900ae035802b16362c8c4e580ad00b60fec007926c815b257418680ac80b7034c46f805b164615c41fd89cb03f2050408940ad83f215c405681d9045d034e0158b1b1646272c18a91fc80b72c8c0158b1b0a1a034c02d88de81a7163c2ca8b2d02fe2ae202dcb2300562c6c2b88bc90e06196402d8b2d0b1a2ae41d0841307b21374580405b97921c1433381d7055a007c118402b804a2cb44e58b2307f600ac2c988df0c5a054c51d800f12b900ae0fc87ed022100260dc90d7024e49ac1b581d701a6237c53e83a3094a147c0048ab909ba2c04098805b1645002678a87eb06c217b4004802b1d8e0f4463b41b989ce435a093c36b21b249ac252851f01a6139c53e83a30af629f4035812707963cf40d08d48824f16345e180df02b9034e4ae90d701a6049c4588a7c824f076426f81eb1601034e18589ca8127034c5978945012607e459140d380ce033658d809b804a06e2049c32b128a0672041c68f05e21b12005d14f024e0fec03c80d31b36092c1bf82b9001638cc7ed801500860be40498595032a043427089470105024e03c837f05723f6c02180151c66002c09383fb01a6366c125809b0107390c7088e251c7a001472088ed041a148c04980cd089614f401c86b30c9638fc31a89430106391204dc07906fe0ae47ed804305f238cc005812701a60824198809b0369082617c80d3021a08247988b1d126e0764560420981a6366c08682f916d6042c2708588824f1c741bf400b8572002c7198c6081a7366c30e8bff0bc609fc1bf82b901a6139c01b8ed1024e2a5c2ba8a8681a70dfc5ff90410c3a17842fb80d3041109fe30e860f0dd63ab41bf8efb057209fc7ed80430272390a13fc61d0c1e1bac06e4279832206a462242758ad243ba054c0490151033e0ea80ce84e324dc409808d112109be22a8191032a03cc0d8426385aa0bda12bc2d30179094e2c18256829f196c0a742518fee2c62065c42f2082032a127c20d20a5093665f820d1979091e273859101bd09060e3904104e508fe3108d7084770bfc8fa422d81be08da115c1d903aa22f2102c20520ca2432061c0c31036042c40541cf83b20e9417286970d3219340e7413d9e4e04f2068c20b01a22532105c1d90415087e2308270842f0ab400d420b83aa2352101ca97055a477a074c31501d107de3b581e503ed057e272815e83e707e40d341cb8b06103c20484f1198d06f60968cde836711443d341ad9aa21b7a022c50d008a07642b48bd0834f15a415581d7043d067633b8038833701544ad418d83b232620c5c16f17fd0606858818082a70c340a94185845a0c9a0c1c029078d06067fa856e82ff15cc208417d89ce003a0b7c4e702c3137400c415f89b200620a1c175068240e42c9892d01b105060d0817c822744b468e411187f615c40358a411a3903be21381552242126434840df988e2bec22f40bb855a07542cf918e815b07641f640ab8aa22192038c4e5066a0eb202dd08f2172323a012c5f90b162d5c0124053a19e2b4421390d8804b02ac012807123ba162c02981af0002466a029c9891229009605591dd004a140c6ce40259e064704055805b09b6135402985130bf20f347b6802480e302ac8ee858b0bf2004405680bb09b601c476a8626817702ec05b850a8157162c05584dd22b2412c23c80df0b5902ae089811101de082c26d80ab0f99044e0a087cd2382162c0af894f06ca0284089917d002e11c44e181432329057e0a087cd24920f0c2c59227028713f427441418b1617e45ab922706aa171a09ec35d06f50126024804b00f904ee013816e823f33e447281d512c504760178c12822f189c2ef83488227163422d894f1925011e8088160805b10f454d868b01e6011a00fc01f09ba044c00f84dd006a055a00fc309005a04ec433801f05f2453c3a2401f803e045c08e8329062a26fc08f89b9180e1b64372802d06121c7c09e81430282057c0bf914f0f0a085c677417f89061c2a0afc3090ac2425c1bb413d937212243fb84bc823f047c09dc3150652045c54e411f864600b208ec3150652208208bc02d003e139c0078315022e0c7c40541178612138c01684e7001e0c540618bff030a007c090831f120623f42b883d900d6396425f8ccc8187042408388fa805b0c541928990803f007c061802d02ad030e00f830906f20dfc5ea8295035e03243e580e1032a064431f80af09b600d426381a703621b5a057c1af0ff9007e05a80af09ce01d405783090c3a030c1bc80c70bc21b1c05a85a7015e0c2430e860d01860de406385e7003e1254102820e803f02bc184861d0c1a030c06284dd026e02d40638117023a0c2430e860d0bc6139c26e84bf19860d1c00f81a6823b080c107401f86120de436b80371986134c00f4117815e0c240618379018a02d406380bb0b4e245416340af8612055c1bc837f2116055c281847506120dfc23c8379016a188405784e1022617f45e182d305e613d48a7826b0ab6)) (q (ReplayFast.packedGroup 6 0x11206bc00b0fc900ce1d08032817b002c8b540b78746011204dc00b146d01fe2bd803280f7164c89384e10342141c51a405b8af6011202bc3a5137a108a019c4e1008900be0ec805a8023007c0eb8adc8017050400f80110bf217ec637800b008a31cc204840318ce1abc634400b98e6002c6288c6f005e00442fc85f70b7610746338213007241b4609852301f22cf2017c00b1d69008e0858af680230044005802f184e008c62e402f802200bc1148211187100be0088b6700462dfa010c1d511c10046017801116fe086c0108c20805f00440058c5c8023002c2fc86250bfa0044005802f16da088c607402f8452002c2fc86250bfa08740088b628047002c10c821316d9008600585f90c4a17f4008c1bf038e37540f6400b8016015c2fb85fb09d1002e00580b70042004402b85fb0bfa44cc7fb813302462e945ac813f173d002e005801f028203e4639400b803e002c3b281410135002e017802301ae007c019814100160de40d580bc805f17dc06b85f90bfa01fc017876500f6032408b88ed039d01fe076807f00f71d942ed85d7018e0acc03d818a80ff03b43b285f701ae015c2fc85d90bf618942fe80c9023a07ec80a86a1139e30d409981b5128e01fa08ec5f90bee3084476811787ca11e489e40ed81ae17f42fc81ed00661dfc49884791505035e05880b501da0ae406b85fd0bf2047c2fb85fd003e0742076c0e30162007c02b85f70bfa0cdc5fe8767028a02f4380876e806717e42ed85d70bee3c9c8cf82c5006601ec4764057803e015a06bc5f90bfa2fd464b81ec817b06e45e5409b8bf217dc2fe81ed023901fe5ac813f1749015e04d81310bb601fc02b80d72379015e02b82b90566452405e80c51a5502f602b82b9056645242fb85fd06662dc41bc8bfd0e3604fc5e5407f80fe17e42fb85fd10b60f1204dc05700fe17e42fb85fd03da026c01781d0813717e404d407f8bee17f419985f90bfa1d9405e405780fe07cc3b286250bfa17dc19c81310bb60a546cc8057237a07ba03fc1f30eca01fc09885fd0bee0ce41978c630bb6176431280fb140e045c0e38c5301d907ce2fe85f7065e0ce42fc80bd83da02f2011ce81004506d62fc85f70bf617f40da8b9e83df17dc2fc85fd10b644e20c5c5df0bee0a5414882970692281c4fc8c80826304c42fc85f711da062c09881ce806717e42fb85fd0065073e2fb85a513f2326a0dcc77516e1062e09880f90b4a326c5d385f90316166c1448b3e831717dc83e41418bfa17dc19941318eca17dc2fe801f0bf207b419980bd823e304a05cca0706c20cd41a140458372137405c804502622a3205cc209125d0186085911e80b3050c6fe40458372137453984e303de01140128060808b2a1c022801f001e14f402c81b9145a268415b81f303f222ec056814105fa1b1a022ca870a1a02e405e8569039e06e454384dd09c629cc13a80450e06198c8218994817b24bc5168a8700b206e42fb831b188227da05cc0b9125e28b415b8a87037217dc18d916b13ed02e65438059037217dc05c81ed06ae037c1528626817306e429e805901721b1c2d289c501be10a205cc0bd071e02e205eca8712da01144cd40b9950e0aec02c8661134101660c58a970b1e01644d080b91175016602c8a8c8173007c0c58a97004a2a1c0f9822e80b306e40c58a9700b207dc10182d3017a02e2101c217125d02e6306858f0c4617dc1698131071617bc28d8243098e02e20c5c1f70769016602c81f7145a22ec549818b150e085c49789f703721f0c54684dd0261062e0dc862323222a5c0fb82c3040619a41b0818b0b4a3fc47bf4217842e08be0fb8a2c842f06e43118217150e464415b421783ee28b410b830b1341085e0fb8a2d056e016445d89a123ea1a5c32682df06ae188c0dc920d14b62a4c80184e314d101660dc86231e0e07dc02c41cf8372137427181cf14e5082600f81b909c606e44d08a6909ba0b3432f8a7283ef06e400784dd09c629cc0f7ca6924fa26820e7c00f124a286449341b983722a1c54c80671bed06e60128de2834f0ccc1319094830b06140fe418d83ae2d020c5c60d09ba04c43ee417f97fe18340b787dc82bf009483d41539592230411a89fa824f068461f811482271c342e041118546144c0f740cd874a076400f81cf0ba2174c29490b9084502b6809824080ab164c02a82fa8137019c72d409383aa085a02dc01f105100ae035857b082a06343614009801225744e5805b165e00ac53e84df09ca48dc580400980b62cbc2fb802b14fa1fa44e58315012628ec05688df01362c8c00481f90be617b42f385f105ae0b54169819d1dba283c1b082eb06a620344008b1a8137016c0c58b2e801302b446f89cb062a024c51d8009038e404c82082730b1e49aa004c9cb164607e418a809314760024507836106a618b45968f610ad2026a004c9cb062a2c8c0fc819d012628ec02d8b2f093a033458d800902be2b92066c0ad11be272c59181f900b62cbc0158a7d13da137c0f281f716021a040968cd51d2a088c73f40ad93960c540498a3b00b62cbc936818b164607e40d3809b804a2c6a02dc0cd0c2a019c86c402b80562cbc2c0805b05161cbc37e809b163602b44ae81d90eee2ca204dc02b01362cba056c02b165e0fec007862b1475016e0158b2f062e272a015c01f00b6) (q (ReplayFast.packedGroup 6 0xc40c782f106b1019e0338039006e1644012861501f606ac1d9406980ce00e401b806901ba13841e181df08ba048c027881d00d901a60338039006e009407c801f04fa048c04b808680cf00e41008036807300dc012803900ee128201cc03909fa00dc124803901f6187c5e1853103c201a411380970246088401280f9003e185462d90a70c321cbc351807b005202040b280a1083e019c1f1834d0c26085c17583d6810300dc01280f718b6007c07c86190e5e1b6c3148881162e301c57b407b80d20924110809711ae255c040813b030633fc314815111e227945a883b7144101de01c80370c3e089c12481d3004a03e400f807700f6036c62d86190e5e19d434991311046227c04989e481b7136c098407b807200dc30f80fb044e0924012861501b60eca03bc15f006d00e601b8039049218540b8807b003e03e407d800102e2009413e4039807200dc124861501f601dc050c9c7032a2f5c8a74077807200dc12480f902ba0614298813109b6107c4c4847500ee30c201cc009006e09248928025003e18541b18629094241f444089e5084e02340508ba7202607e401c8dbf051e10fc06380c5005240e441d817305d636341a78a04814300dc012824906c644940048037004a03e430a8629094241f44408427011a0284365911b073a04c40c08dde814318bc07c801f0e621862043c5911e360ee422f80a10162136c1684067a1d2107c27c816c806f019c07c801f051221c401b8ae9010e2c2430186190e5e1b6c6034087851200dc574806710e203e400f89d50c0a186439786db010e020e27e8008806f138401b40678512396c081801f0512185403380fb15aa00042708e05066603940048e09021a3e4c04180a50329040e05e81d1003e0394004816b01f6043410a81fc81cb0a2403389d509b613845848ba915d1037625b831c81b705ac0c986c0812f07a40064063a2b607c202ac9f5001100ee022862309c602740728062800f0e7c02240018002164c01282270e2206ac0038279188e00ec13481768077068c000400780021c4411380250b26139c0038dfd049207d402a40078002138411381e5186a01e41348f7a800303740008079032a064402184db1fee3f6c1bd80b3016a02ba000c00106f606bc06e84e71ef607fc6d3837f17aa136c04b80070076142c0648333053e11243a3403b86f606bc273837f018e13fc1f28d970ab641140e3821f034e036c7e4400781ba136c00084e71ef60dfc1bd800709c2040c23a841f066621b430982d30075040e00080dd09b60dec0d7850b00020dec06e84e71ef607fc6d3837f0612001c1998449021a040a000c0070216187c31091dd21160002085c0dd05720acc0c2826d07ce09ac273800709b613842568113032a18fc1bc8197087a007c0d88099021606ca089c18504da037415c82b303220f9c31f826109ce0ccc1ba905d0471040e4fc80ca81bb03741878045000e138c08940dd861e003c00f80dd06660dfc1ac826d03090376187800f0c7e06440e481a90206135409984e310b6046406e4103800e040c187804502270f2c0314103800e003c00f81c5021a0f2c0e48191061e216c16d873d0205042e0e9810d168207648a6406b83a22e72003c435000d00be78a80b8805707746c5402389ce1374271801f005601ac0178025162e008c2448c79213a28840ea8621044e23c2017c4e7008a00ac271806b005e007c26e8b3f1612042c2448c79213a284c0e8811e80d70114089839f159e0094561402b89ce011426e802b073e01ac559414d855a0754655406ba46a26ba015c01f0056042c2e982cf0956427436f864f03aa06b2015c14d003e16bc273804509c62524554857f00d611ec05d8415005623443618ae90d26164c17081d304aa1b1c388835b149e30cc000414d803e139c26e91e1029906b627380450afe01ac017841508f62b0c461823f13f90536022893912aa05342bf806b035a471a031c4dd09c60fec031801f08da1b5c00c86e12192072a031c3fb0f2600a403141cb80be094c0e5840f081233da10ec1db05d1037e2ca80de8437139c022801700c5044627380188017002c088406f801601ba0e2c00b0389046e005811a8147002c051421780160e02109c00b0a49022600580888413002c5ab41e78016079a101c00b0fdd07fe0058dc880bb002c02e41fb80161d5a0fbc00b0e0d03ae00580ea83e7002c88241ef80163f320e8c00b22f1073e0058726837f002c7f641b9801617d20dac33307ad06ae0058c4083173494775813f1d3903fe0ec80fe830b002c313414188da0112098c141024604c40c280f903a6185431490770c5e279439c9122830b092401b4141804a00da098c507024700dc0078025148d044e1c88044806f00dc07d40679e2e00de033800f006e044c72d858d0309044e0058c41001e18541d8409d801609bc31340078016165404d8b6f1f9a027c6f5809d000e07c413b4037806e019c72d800b16762f5415d858f16ae3724620890f00122b540cb886d02260a3c0ff8ac2806f002c0918067008a2cec72d82bb0b1e2d5c0048141063a2b0c49e81d3084e04c4893800107c2412401b41418016163c5ab800910e2026c3838a1302aa037c65c413193aa21c45748ac30622329a091c00f00ce258a08ec01f1f2e08646994117825a075466940ed80d6) (ReplayFast.packedGroup 6 0x33486a404383be23b400681f5008601dc0fa822502cd010e286816501f218e45e4402d849a00b400f804900860ccc055800d03da047c71281591d0a028406b816b06fe0264071823e81430284096808301b502ae021802d004a056c0b5805180960642021c2d3005a06ac1918043004a021c0ad816b03220d3c345905b046600242f2830703ea077c28885870e2619f403b88f50261010e041802d0296010c04081f702b5010e006802d0102028406d8097009204b460483a5024500b60bd814b003e012401681f71c72010c19981ed023e389409084e10349010e041802d001e13840a581f721aa01a45f78076805b05ec057802d042a046c19181ff01062fbc055402d815e05ec024802d02e60b4c0548323000a05c438f916f02a2062433286dd17e2020c0d9402d815e05ec0d580490106429c0b4800f05a602a40028323146200b438f91c90d1202fc8b78e2f00a2010c07285970dce077c2d282051b9a32d41088dc281cb009400680e517de04b43e281a681cb064c0728bf9038d05a60bd801f066606c45f7812d12920c0c6c040af803e012416f833300ee1eac16686910d3a020c1bc8351015d046e07d808d032d0386012800c8193076c5e8821c815f007c5f98068814f059c04681228147001c25740919c86024471e81b71c7e0a04720409184e23902024c0490122139c053810c809302442738049021203da02cc00f0b26016204ac71d078201d2048c049014e003c3ad4085801e216402d815c80df003c11e826102b9012e199837920e20242024c105031e065402480b3016a03841bd804b09ba02ba025c105032a0124070837f06f602d4059818f066600d40574049820a063c0378195010a012c39e80790e8a0254000833310da012403d80a4812b04140c78195010a1cf403c874506ea2f540d480c9053e130a025c19509ce0c3c00f804b06b20242025c4e7001e0c3c26e8bd50e1a00040ca83750c3605dc0c2804b0e8e2e2c0f9829f03ce17bc08d90a4809707b4025859101490216082806f031e06a4000819506f20dec39e919f058a0214149818500f2028c30d84dd163e025439584f702d2062c106852d03d9062e08281b905ba070c10640a380de00041bd82c5020a063c0d4919f010a061414b8293032a0de439e8bd50eb2028c2f3818f03520dec1538151011606d417b81d3010e01dc0368113076e1a9c12d40a3820a063c0d4837b233e13dc042825f036a062c2f882f70a5a06fc051418b8ab2077c043818b022608d40b3409583522042037c105032a01bc1bd8bd5039a025476d41cd820a0654000818f00de0dec0e681f7014a02d4101810500de0dec0ca8001031e07340fb821a840706a4012820302d6003426e872a8437411c05241cd8c46327c5c486e90b8501be0c781a917aa24c423c87f1031e06a45ea893104a2073415f8025000206540fb806f176e029400982530406086c00641a5823e07b442d8f30814f041427180a709c20694191828e81230dfc0c280e104da02420d2c4d5032a311c0c781a50e89029e27180a6851f019c08380f682733aac09c8ef885170e9c14083f88513143c03681d702461bb487e4285801a0764118811e850709f47cf420789d2081c30e41e992720094006803303d101161fe80448503100c022427f8802011213ec405008909e6205804484ef103c0224275880e0112139c571008909c6204804484d70ffc0224269881a0112131c3d9008909862bf804484ab13ac147425389d640ca004c4fb0011094627f8008849b1404004416b82d600220a5c61f001102660a580988493007c42e4241803e0a620a3c01f028d08fe0008c308473007c81540e7803e039a05dc01f017508962b6822483cf17b40f34231a0ee10ac866422f96b636e2111c3a1008908366bf805f0446051409c8cd3041a3352111c24d0446134210cccbd0432387a081c2cf059a040a110ce871a1204fc76f40f583b6458410e839d0d2e4924097808b01ea096a029c08709fa0024110805309aa1774869422189b601141d184b2841340940d64115a1e6180429486e30ba24462029cb9d03a6075c036805303b24332029c58f0412002426a90d30916136c02283a3010e15ec8fc8105022a0bdc03e81f705aa048c02982b5011644a210fc12300ce033408642178b4216fa0b4c169001100360068b40805f003401740b9801a02e20c6c00d0319054e0068152842b00341384053801a014a0ffc00d0c6d07f600682508157003405541f5801a2d320f8c00d08f907a6006914c83c300341f541df801a27e20eec00d140d0746006898e839700347ec41c9801a1e0a0e3c00d15b107160068b14836700344df41b1801a254a0d6c00d13dd069e0068aa6832f00344d64193801a2ac20c1c00d14650606006891082e700344844171801a26e20b6c00d119d059600688ee82bf0034459413b801a2922098c00d16a9048e0068ad082270034511410d801a2be2085c00d143d040e006898081f7003444e40f9801a278a07bc00d1105039600688d881bb003444840db801a2192050c00d1041025e006885e810f00345a94081801a00745a0407b801a00748c38b4080ef00344f3406d801a23ca034c00d1631019e00689728073124c004403785562632006c037003e00e42c8806900ce048c00683b9172240bc0e98185193e)))) (q (q (ReplayFast.packedGroup 6 0x342878249026100be0368003009200140188025001a00d4017916d010e143c08f801f008207a410a8609127100be0188035000a0094006802f091e01240018087023e01440c0881502aa402c378867909c2016c3bb4051804a0034287800309aa07f408186bc80830094006850f000601fc0644035804a000c27080da8063000c00284d506660de41bf81af233e1caa017c00309aa01a2015c4e1000500161918003821a000c034848903c207f4017804917d5000e0178035000a41d400140058062000c0e5802f009200140918e39001a021c2878248800b007c00185af0056059c002815b005e01240ea9209012500ae0188003039600bc02482df0b5e00ac0f7821f21aa003400f8593010100c6167800505be000c2d7802f0eb6048400f90d505c6197c34c80690cc600c4036802b0082048c10f80a3051a0032020c59503de136c1164031803e000c2d782cf21aa197c03484db01da098405d4005805e000401780030b5e059c024801f03aa0ab41748697025e033c12d808b032207440a8802f000616bc024807b02d6021c06b81228007000c1998003005e04c4215800503da00940984005800600bc09880310856001400f8025050a30540248e25001a136c1bf81f700b61efc12280a08063021c018800302620094142801f005e012460a80410362122400683af03ee24e2020c131004a00bc215800d00920334043804103ee230a020c0030262009400f802f0092003407a821e8063000c0988025050a007c0178049085600344a4816d043a1a5c097808701ea45840d38f2f08962fdc1bf40038262000c01880031c0a00ba018c025005e003c21582d300a21ef2001c10d0262025c0178049000600c40208123004a00341d2922100d10106017800f0b1a07dc834821706ea067c70180790082107a018c02f010e00940068049061210ac07d81d7248e065c2c681f70d4a00c40414003805e10ac012800d03ea1434036807700d207c40fc8a190472048c00181f6812f00d40174083854a08dc5eb8358810302bc24580d31bf9014e043814720ed00be5ce813b21a6020401790cd005e009408f805303d601a2040d0d300d600bc1189025059e4674029865f00d1017603580b8805f017400f90d3010e00bc03ec14b1ad100be012800d0a1e00bc091805300d2163c2138bc321da1b7c32a912b0fe1017602e807d00da0aac0128f15001a06348128087084a03f203ec0e102be01740eb807d035a021c040808b0b1a117c22d839d084208bc5cc408182be075c02e807d035a08d412c86830c8610943b8407d9e2a0176036805300d2048c8698025010e49ec00640578aea0902025c0270149010e0218275050234d2021c2831a6d009e0138d3104fa3e2a013c04504f234ca00dc24d00d6006c6cf806b04a2325a00dc01b0b2602ba00dc06b06460b4c03e810500d6097404c8a3100360b4c17983d500f9006e043800d0a1e01ac169842b0466435404d8083015e006c1e982670e2620dc09181e11801006e33c86dd17e207140c985750709001600d803500ce001400e81ab0b16006c26a80350106164405f808701020124091804b0886035a00dc005003a06ac2c58b9c800b009c05e802700a6009c002802d02460124012800d09aa006c066816c8037012400684d503b6006c1668171074a045200dc00d03b6012416f84d500860b9c04b8697025e006c1538d9e80870e9417390f30d32198c02b40278262009c2d78b9c804f0014310804900da007c2d7807702b6021c3d586970c9a16bc0f1904d014e38e4006400b85a61a2c01382431b05001607280f3000a039416980cb0c4213545ce802d027a017434580270016004c6c1400581ca188426a80f9173a056c021801f009200b471c80a7015200140ef85a500ba0bc46ec40f981ca03ce01a805280bb0b4c03e8d8b22de3f4402e405380a60382072c62109aa037440a8949219a41dc02481f7005a24e40f486010dbe194488d8427010d038e00781ec81b7007408c8e04804f009c16c8ffb03821bd46c140a59f1e34d413f8f9481433c8479e822302a5014600e805109c20b4c8eb8099035601ec05f858b0102036c01a8137005a028405a919f08f208fc0528fdb06f606541a2866b0f36329409f84a9021a01dc5d481c481b70144169801d013206ac2c582c312b2095c24d80b3066a1a84107405189c200740d5858b173a026400e81ab00f602fc2c58051003a06ac2c58049010e01ec040815102d6048c83b80d7803e075417490d51ef21a42065ca09039102fe0588163186100760068099003901ee04c807a815740e40dd40a185a62e3439540818132059c31081850132162c0404099800201aa02ec0f31b0500ae04c805d0142138405580430b2602bc10080010092164c2d28123010e09540ef84271cba043c00a802700560492057c14b030902ae6798042814301740218001009207942d284e10242007c0ef83331c89026602185930092026405a805d0d42138400081e5024208dc0c240998346010a02ec1f504e6010c2c981df0b4a32740c2404380ba23b402181ef03be169464e405d8246003402181f500ba0c8c00f8049109e08c202ec00d11da010c00f800100920264118802b0142052c0ef85a51f46398418282f11462020c065851d0c260172050c1f50a1a012425890d48133) (ReplayFast.packedGroup 6 0x467c1bc83ab0022007c025800907e243240ca403b80320de41bf8035009a0eac008803b1112065201dc0031aba187201ac00309ce00ea00cc003009a00d400c920c806b000c00f8025006601341e58bff06fe1c745bb804a801b000c2738035001200440198049001a048401f8afb07963ff4012813501da333465b826112a204b4483403f802200cc006812100120124076803f1caa331c6438e4f0502394a01fc01101da00cc0068121001201240178ccd04e2332a017cc87005e39641388e56805f09ac0228e5e801b000c008801f001200d4187802f06fe0de400c86c7035e00fc0258889001900fe008803308ea1b8437c90c90e8900be0178003006a0024024801d0d8e01040278047061e004402a803f00a2050c0294055800600d40048049003a1b1c0278047061e0094029c03500120044019805b01da24d44a6893f1202001c0de4051807e016c8e1895e809f0c3c008803311123db400683bb0e9d0106001861b001200442d78041005e00fc0a18306805f00240198047061e004401a805f2192312c370802e80830024023830f0002004402740358012004401a8001009a0104187801d008e38e4027c0e304c213cc068888501da04b4673403b8006004400c803b0d8d010600e8003009a004401a8001241a38e44af8041111d00d600184e70069010e001858d003a1b1a01ac003009e010c0048011006a01442c88dfd015605d2028c01112c500d60278009006a0164001404f8006010c00480110066013c49d893f128216441318049048e048406080ed1991013e008800912aa03b44b48003001200cc02480110242010c131804f180e203c123859101823322027c2630c0e37e2026c4e70005010e00184e700b600cc0088043016e252201ac003002200cc09087cf01be00d2021c033009200444b68c370e06198c257894880830044076805b134607b41878d0c807f09cc1308966807304a401bc24f043100ae130805b047a009442c401d8006139c001862300e6188404a80370056007201bc033024200d411b802500dd00d60198085046d00ae828830f005500ce2718002801f010c0db800e806313cc110826904d6342a017c01b005a00bc7de402d805a09a41358d4a8037006c13b82710502350a00dc01b1a9201146a6402f9f7e09fc6aa402d9c32351a015c15d06e209c41fc401d8516057200dc27904fa3ee200cc01f061e0d6200ac043001f34cc0218f9704ee3e52006c19504de32c2005cbff0005001600184e7001e0044002800b003e03b400687b700b634da006c003001e004400280ed003e002c006802503ca05fc16187b520261ee469380e9055a00da007c00f002305f4001400f8006003c1b084e70009003e00184dd001e0efc02681490f01003e80884e700160a1a006cfb50005002e4b28003188e003c0028361003206841878c3f207a01d4093871d09aa183c00a80b3212a0bdc2f9808901d6002c01f808e80171d3441e87b5021205e2004c4dd0005001600180090c1e006454d8c3f0006007c004860f003218340ce800500860472004c0030012002c0b78a9a8017000c178861c8013000c0b0843c800b000c0b0800309ba000c16982f31536013c00782571412001430683f7018e125441d826504f5001631081cf042607ec8c580c51f8e3eea001c003004a00b2001c02b000a000c866800d0022001409182230012055c00180308013002c08940038016000c004800509aa00bc1b0801f00323e14643801a8017000c008800509aa01ac00e803305a648fc00f924b1e2211ac005849b00aa031c61f8fe707e2012a019c067001a00d4002801d002243f40918223006500d6002806b00d900ce0ed800502ae041c8b08086803703b46974009803600d416f801f0006003401c801b05be00240198005173a007c01a809f24920e7401840358012001400e820880670014004801d0412000c270801b059e003403681db003e021c917826b1821006e00d803304620372019c01b00da000c2708009003a00bc004801d000a0d84001801f09aa017442d80191f11006e001800900ce092c29084d50032001403880028013007c002800900d6082400d802d00120044002800d000643f4091803300fa2e1c0aa877917d2428465c401b801200140358011001a000c118801b030600d40d6401b801208c4008800d0006006c01cc123006b00cc018c00d00060a1403f868480370024002806b2049002600880f700da048c0468003000a04ec00681d70066006c01c80870a1e2e64226915d0e0610841b98657030e002200dc00d000600140198289010d004600d806d000a00340eb80870006138402d87770e0a199c09d80ed002100be00281dc8037006c006807f000500b60028b9c803700140358209003608c40068241010d006e002806b03ba0d8463f87ea800b00c4001802f029600140168a39044e007c015801b00aa0ccc61f81408037000c01c81990d9a018c00d402d806200bc01640318006001400f8035006201241998131004a07b408f8e2512e2341427080ec806b001401885af02ce014c0894031805e052c0248005085608c41138087001a143c124800d0006042c12084e110b500be018802f0002000c0438005046210ac024813101ee044c00f805701de00340cd8122806300bc0438005046210ac0248621044e)) (q (ReplayFast.packedGroup 5 0x8c00c8309001a007401282cd07de001c05b8abe804b00440198001004608f401a800c803b006c00e81ee80430004011800d103e008443781d9016e0182010c01b003a089a00dc0010046003400d8025004200ac0168805103e0754030402d80460064184800d07de19fc16681d5113500ae0208002804303b4001801100660004011801b004a08f4015812109ba00bc0108ccd2072050c13583f5199100ae1ce801b004a008c006803303a607546e088cd000e22fa00dc023001a006c01581d9008a075400388e1008608aa015c01b002207b40198001024200b401582711c5500b600881ed0066000409080491c59006e008801903da00cc00081210612003400d802d18ae15dc0188e2d0186216411d87ae80630084008803300020484015803704521584711402d802200cc00081211c5200ac79e4021802200cc0008121197a00ac686401b80020064184800d00222214022890b10050006001801d001a004401984dd09ce0004023830f01da006c012920d079607b40108cdf04422214096820a8043000c0088001003600940f6801d241a139c0768031061e1374023800d000e02dc11589a7005a2ab200dc00309ce03b4018830f09ba011c0008023003a0034008801b1c7207b401080b713a2238408b8b04805b04b4669402180060044000801d003638e40f6809d09ce03b418784dd008e008c0068d490442016c010401b8006139c0768031061e1374023801d030a01240088033009e00ec0038cc71a924324370801b005900ee00184e701da012400c84dd00460c240068aaf007626aa018c0030002012c0128045002207b400e920d0066139c1e5830f09ba011c02480ed006232f486486e08097000c27380418092006426e80230612003401989b715ae03b401dc7ab025a053c34c402380060044019802300020484273804100960f2c02484dd04c23954017803a8097007411380238006139c024802300320c24006803304c203b4025814d112d012e001804909ce03b4130801909ba008c184800d00660b343d580bb0d32231432d91ee8083007471c8003003a07bc2738049004600440f68261008201160068011006603fa011c003003a0034008804909ce008c0f78045023e07b41308040808b000c00e8011001a38e401140418006139c26e8e2d202230fc279403f800600cc06c80d5000500ee13080ed1999005e57d8075207a38f472080b5002e01141f98e3e8033000c273800317fe000c30e860f003200440198049003e04840484035935603344e8401980320dfc01a8101002200cc61a401980020de41bf8295003240dc0268033006a00ec1e5837f0032) (q (ReplayFast.packedGroup 3 0x140018014801b0fd41fb8029018a04ca002c04d001200cc103801f00660014006875b000a00cc0068121009a005c002803301ce0036026830f003e00340198009009a081c007400d801a007c0198009009a009c1038b76800704ac001400180020cb2006c01f0022003469a40118006007c26e84e7187e40f403a8e41002602c40998138801b3be40018065000a05147418e41007a03c4808873309be0292003c00302220012000c00309ce006c000842b0055000600d842b003600741008019003a006c2c98a41004200440198001004608f40908309001a00fc056803903a619fc00389ab158a09cc6c7401d8042) (ReplayFast.packedGroup 0 0x480070002013400f80050016000c267800c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32627 : (runProg 6 (evenMask 217) (s32627,get4 s32627 0) p32627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h63 h64 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u111 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u110 110) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2506 u80 80) u104 104) u110 110) 112) u128 128)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s32627 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4927,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z5549,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1822,(R Z6316 u80 80),Z1822,Z1822⟩,⟨(R u57 Z3020 57),Z7060,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5055 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5694 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u48 48),Z6598,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3524,Z7203,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z431 65),(R Z5321 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,(R (R Z5795 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u112 (R u111 Z2431 111) 112),Z6794,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3780,(R (R Z7459 u80 80) u116 116),Z3780,Z3780⟩⟩,⟨⟨Z657,(R Z5429 u91 91),Z657,Z657⟩,⟨Z1659,(R Z6024 u116 116),Z1659,Z1659⟩,⟨(R u20 Z2686 20),Z6907,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z4306,(R Z7732 u116 116),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4964 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z985 20),(R (R Z5585 u63 63) u127 127),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1871,(R Z6394 u116 116),Z1871,Z1871⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7083,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z294,Z5222,Z294,Z294⟩,⟨(R u71 Z1174 71),Z5712,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3589,Z7240,Z3589,Z3589⟩⟩,⟨⟨(R Z489 u76 76),Z5350,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u20 Z1409 20),Z5830,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2563,Z6818,Z2563,Z2563⟩,⟨Z3835,(R Z7510 u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z6104,Z1724,Z1724⟩,⟨Z2857,(R Z6934 u80 80),Z2857,Z2857⟩,⟨Z4390,(R Z7762 u104 104),Z4390,Z4390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4992,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5646 u63 63) u127 127),Z1070,Z1070⟩,⟨(R Z1923 u117 117),Z6456,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3372,(R Z7132 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z329 71),Z5266,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),Z5741,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z6737,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3651,(R Z7278 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z552 12),Z5377,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1484,(R (R Z5862 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2620,(R Z6854 u116 116),Z2620,Z2620⟩,⟨Z3881,Z7568,Z3881,Z3881⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5480 u63 63) u91 91) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R Z6176 u80 80),Z1754,Z1754⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6969 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨Z4474,(R Z7832 u116 116),Z4474,Z4474⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5020 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,Z5667,Z1106,Z1106⟩,⟨Z1977,Z6532,Z1977,Z1977⟩,⟨Z3446,(R Z7172 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z363 71),Z5300,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5765,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6757,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3713,(R (R Z7409 u80 80) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z626,Z5406,Z626,Z626⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5972 u80 80),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2665,Z6888,Z2665,Z2665⟩,⟨Z4200,(R Z7603 u116 116),Z4200,Z4200⟩⟩,⟨⟨Z899,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z899,Z899⟩,⟨Z1791,Z6248,Z1791,Z1791⟩,⟨(R u121 Z2954 121),Z7037,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4936 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z972 20),(R Z5562 u117 117),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1830,(R Z6348 u80 80),Z1830,Z1830⟩,⟨(R u57 Z3033 57),(R Z7068 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5198,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5699,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z6632,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3531,Z7209,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z453 12),(R Z5325 u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1394,(R (R Z5806 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u111 Z2440 111),Z6798,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3786,(R (R Z7466 u80 80) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5435 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6036,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6915 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4316 u91 91),(R Z7739 u116 116),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4975 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z989 20),Z5590,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1885,Z6408,Z1885,Z1885⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7087,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z298,Z5236,Z298,Z298⟩,⟨(R u20 Z1183 20),(R (R Z5716 u63 63) u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6719,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3595,Z7250,Z3595,Z3595⟩⟩,⟨⟨Z493,Z5355,Z493,Z493⟩,⟨(R u20 (R u12 Z1414 12) 20),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6830,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3841,Z7521,Z3841,Z3841⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5460 u91 91) u117 117),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1735,Z6114,Z1735,Z1735⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6939 u80 80),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R Z4418 u63 63) u127 127),(R Z7774 u116 116),(R (R Z4418 u63 63) u127 127),(R (R Z4418 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4999,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R (R Z5652 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1931,Z6472,Z1931,Z1931⟩,⟨Z3378,Z7138,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z333 71),Z5271,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1234 u84 84),(R Z5748 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u111 (R u108 Z2221 108) 111),Z6741,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨Z3663,(R Z7294 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z5381 u63 63) u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R Z1495 u94 94),Z5866,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2637,(R Z6861 u116 116),Z2637,Z2637⟩,⟨Z4069,Z7582,Z4069,Z4069⟩⟩,⟨⟨(R u65 Z851 65),(R Z5486 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z6192,Z1758,Z1758⟩,⟨(R u57 Z2939 57),Z6983,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z5033,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1114,(R (R Z5671 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6542,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3469,(R Z7189 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5306 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5778 u63 63) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6763,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3719,(R (R Z7421 u80 80) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z632,(R (R Z5411 u63 63) u127 127),Z632,Z632⟩,⟨(R (R Z1605 u91 91) u127 127),Z5980,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u20 Z2670 20),Z6892,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨(R Z4240 u117 117),Z7634,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z910,Z5509,Z910,Z910⟩,⟨Z1802,Z6264,Z1802,Z1802⟩,⟨(R u121 Z2958 121),Z7041,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4648 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4949,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z976 20),Z5575,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1839 u44 44),Z6360,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z3058 121),(R Z7072 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z269,Z5206,Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z5703 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R Z6656 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3563,Z7217,Z3563,Z3563⟩⟩,⟨⟨Z473,Z5338,Z473,Z473⟩,⟨Z1398,(R Z5812 u117 117),Z1398,Z1398⟩,⟨(R u57 Z2518 57),Z6806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3803,(R (R Z7482 u80 80) u104 104),Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z5442 u63 63) u91 91) u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z6052,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2815 126),Z6922,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4340 u91 91),(R Z7746 u116 116),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4979,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z996 20),Z5602,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1895,Z6420,Z1895,Z1895⟩,⟨Z3319,Z7097,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),Z5244,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1206,Z5723,Z1206,Z1206⟩,⟨(R u108 Z2164 108),(R Z6726 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3620,(R Z7263 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5363,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5853 u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2605,Z6840,Z2605,Z2605⟩,⟨Z3860,(R Z7529 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u12 Z770 12),(R Z5464 u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1743,Z6128,Z1743,Z1743⟩,⟨Z2884,Z6950,Z2884,Z2884⟩,⟨Z4440,(R (R Z7789 u104 104) u116 116),Z4440,Z4440⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5008 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5657,Z1082,Z1082⟩,⟨Z1957,Z6494,Z1957,Z1957⟩,⟨Z3385,Z7146,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5276 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5752 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2225 108),(R Z6749 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3689,(R Z7299 u80 80),Z3689,Z3689⟩⟩,⟨⟨Z599,Z5387,Z599,Z599⟩,⟨Z1553,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1553,Z1553⟩,⟨Z2657,(R Z6869 u104 104),Z2657,Z2657⟩,⟨Z4084,Z7590,Z4084,Z4084⟩⟩,⟨⟨Z859,(R Z5496 u91 91),Z859,Z859⟩,⟨Z1762,Z6208,Z1762,Z1762⟩,⟨(R u57 Z2946 57),Z6993,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4524⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5046 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1123 u94 94),Z5678,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6552 u104 104),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3477,(R Z7193 u80 80),Z3477,Z3477⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5311 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R Z5784 u117 117),Z1328,Z1328⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6782 u80 80),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3737,(R (R Z7442 u80 80) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z646,(R (R Z5416 u63 63) u127 127),Z646,Z646⟩,⟨(R u64 Z1616 64),Z5990,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u20 Z2676 20),(R Z6896 u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z4260,(R Z7650 u116 116),Z4260,Z4260⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5520 u63 63) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1813,(R Z6288 u116 116),Z1813,Z1813⟩,⟨(R u121 Z2962 121),Z7046,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4955 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R (R Z5580 u63 63) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1848,Z6372,Z1848,Z1848⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7076 u80 80),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z288,(R Z5216 u91 91),Z288,Z288⟩,⟨(R u71 Z1167 71),(R (R Z5707 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z6688 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3569,Z7230,Z3569,Z3569⟩⟩,⟨⟨Z485,Z5342,Z485,Z485⟩,⟨(R u12 Z1404 12),(R (R Z5816 u63 63) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u121 Z2547 121),Z6811,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,Z7492,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z707 7),(R Z5449 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6076,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,Z6926,Z2825,Z2825⟩,⟨Z4372,Z7753,Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4985,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5624 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1919,(R Z6442 u116 116),Z1919,Z1919⟩,⟨Z3328,(R Z7126 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z325 71),Z5253,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R (R Z5731 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2189,Z6732,Z2189,Z2189⟩,⟨Z3642,(R Z7270 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5372 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1447,(R Z5858 u117 117),Z1447,Z1447⟩,⟨Z2611,Z6847,Z2611,Z2611⟩,⟨Z3864,(R Z7537 u116 116),Z3864,Z3864⟩⟩,⟨⟨(R u1 Z817 1),(R Z5471 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,Z6144,Z1750,Z1750⟩,⟨Z2888,Z6960,Z2888,Z2888⟩,⟨Z4460,(R Z7801 u116 116),Z4460,Z4460⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5015,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5661,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6512,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3425,(R Z7156 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),Z5283,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5759,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2271 108),Z6753,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3707,Z7322,Z3707,Z3707⟩⟩,⟨⟨Z620,Z5394,Z620,Z620⟩,⟨Z1574,Z5958,Z1574,Z1574⟩,⟨(R Z2661 u116 116),Z6884,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4105 u117 117),Z7596,(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩,⟨⟨(R u20 Z879 20),(R Z5501 u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1773,Z6232,Z1773,Z1773⟩,⟨(R u121 Z2950 121),Z7000,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4556⟩⟩,⟨⟨⟨Z194,(R Z5051 u117 117),Z194,Z194⟩,⟨(R Z1128 u94 94),Z5684,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6576,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3512,(R (R Z7197 u80 80) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z424 65),(R Z5316 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1340 u94 94),(R (R Z5788 u63 63) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u111 Z2336 111),(R Z6786 u80 80),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3763,(R (R Z7448 u80 80) u104 104),Z3763,Z3763⟩⟩,⟨⟨Z651,(R Z5423 u91 91),Z651,Z651⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6004,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u20 Z2681 20),Z6903,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z4280,Z7691,Z4280,Z4280⟩⟩,⟨⟨(R u20 Z926 20),Z5536,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1817,(R Z6304 u80 80),Z1817,Z1817⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7055,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4730 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4931,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5550 u63 63) u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1824,(R Z6324 u80 80),Z1824,Z1824⟩,⟨(R u57 Z3021 57),Z7061,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5056 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5695,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u48 48),Z6600,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3527,Z7204,Z3527,Z3527⟩⟩,⟨⟨Z436,(R Z5322 u91 91),Z436,Z436⟩,⟨Z1363,(R Z5803 u117 117),Z1363,Z1363⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6795,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3782,(R Z7461 u80 80),Z3782,Z3782⟩⟩,⟨⟨Z663,(R (R (R Z5430 u63 63) u91 91) u127 127),Z663,Z663⟩,⟨(R u1 Z1663 1),Z6028,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z6909,Z2735,Z2735⟩,⟨Z4308,Z7733,Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z986 20),(R (R Z5586 u63 63) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1873,Z6400,Z1873,Z1873⟩,⟨(R u126 Z3197 126),Z7084,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z295,Z5233,Z295,Z295⟩,⟨(R u71 Z1175 71),(R Z5713 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,(R Z6716 u80 80),Z2131,Z2131⟩,⟨Z3591,(R Z7246 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5351 u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u12 Z1410 12),(R (R Z5831 u63 63) u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2576,(R Z6827 u116 116),Z2576,Z2576⟩,⟨Z3837,Z7511,Z3837,Z3837⟩⟩,⟨⟨(R u7 Z722 7),(R Z5454 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z6108,Z1726,Z1726⟩,⟨Z2858,(R Z6936 u80 80),Z2858,Z2858⟩,⟨Z4392,(R Z7768 u116 116),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4993,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,Z6460,Z1924,Z1924⟩,⟨Z3373,(R Z7135 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5267 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R (R Z5742 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u108 Z2217 108),Z6738,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3653,(R (R Z7285 u104 104) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u12 Z554 12),(R Z5378 u117 117),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1485,(R Z5863 u117 117),Z1485,Z1485⟩,⟨Z2623,Z6856,Z2623,Z2623⟩,⟨Z4056,(R Z7576 u116 116),Z4056,Z4056⟩⟩,⟨⟨(R u65 Z845 65),(R Z5483 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z6180,Z1755,Z1755⟩,⟨(R (R Z2928 u104 104) u128 128),Z6970,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨Z4478,(R (R Z7848 u104 104) u116 116),Z4478,Z4478⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5026,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5668 u117 117),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z6534,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3447,Z7174,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z366 71),Z5301,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5766,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6758,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3715,(R Z7412 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z628,(R (R Z5407 u63 63) u127 127),Z628,Z628⟩,⟨(R (R Z1602 u91 91) u127 127),Z5974,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2667,Z6889,Z2667,Z2667⟩,⟨Z4204,Z7604,Z4204,Z4204⟩⟩,⟨⟨Z907,(R Z5506 u91 91),Z907,Z907⟩,⟨Z1794,Z6252,Z1794,Z1794⟩,⟨(R u121 Z2955 121),(R Z7038 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4937 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z973 20),Z5563,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1831,Z6352,Z1831,Z1831⟩,⟨(R u57 Z3034 57),(R Z7069 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z247,Z5199,Z247,Z247⟩,⟨(R u7 Z1146 7),Z5700,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z6636 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3534,(R Z7210 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1395,Z5809,Z1395,Z1395⟩,⟨(R (R u111 Z2453 111) u127 127),Z6799,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3787,(R (R Z7469 u80 80) u104 104),Z3787,Z3787⟩⟩,⟨⟨Z683,(R (R Z5439 u91 91) u117 117),Z683,Z683⟩,⟨(R u65 Z1692 65),Z6040,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2809 126),Z6918,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4322 u91 91),Z7741,(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4976,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z990 20),Z5592,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1888,Z6410,Z1888,Z1888⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7090 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z317 7),Z5237,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),Z5717,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6720,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3609,(R Z7252 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u12 Z499 12),Z5360,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1433,Z5835,Z1433,Z1433⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6837 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3854,Z7522,Z3854,Z3854⟩⟩,⟨⟨(R u71 Z748 71),(R Z5461 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,Z6116,Z1739,Z1739⟩,⟨(R Z2876 u127 127),(R Z6940 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R (R Z4420 u63 63) u127 127),(R Z7777 u104 104),(R (R Z4420 u63 63) u127 127),(R (R Z4420 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5000,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5653,Z1076,Z1076⟩,⟨Z1937,(R Z6476 u104 104),Z1937,Z1937⟩,⟨Z3380,(R Z7140 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z334,(R Z5273 u117 117),Z334,Z334⟩,⟨Z1235,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1235,Z1235⟩,⟨(R u111 (R u108 Z2222 108) 111),(R Z6743 u104 104),(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3674,(R Z7295 u80 80),Z3674,Z3674⟩⟩,⟨⟨(R u12 Z563 12),Z5382,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R Z1496 u94 94),(R (R Z5867 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2651,(R Z6864 u104 104),Z2651,Z2651⟩,⟨Z4072,(R Z7586 u116 116),Z4072,Z4072⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,Z6194,Z1759,Z1759⟩,⟨(R u57 Z2940 57),(R Z6990 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4504⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5034,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1115,Z5674,Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z6544,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3470,(R Z7190 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z392 1),(R Z5308 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,Z5781,Z1316,Z1316⟩,⟨Z2295,(R Z6764 u80 80),Z2295,Z2295⟩,⟨Z3724,(R Z7433 u80 80),Z3724,Z3724⟩⟩,⟨⟨Z635,(R Z5413 u117 117),Z635,Z635⟩,⟨Z1606,Z5984,Z1606,Z1606⟩,⟨Z2672,Z6893,Z2672,Z2672⟩,⟨(R (R Z4250 u63 63) u127 127),(R Z7641 u116 116),(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨(R Z911 u84 84),(R Z5517 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1803,Z6268,Z1803,Z1803⟩,⟨(R u121 Z2959 121),Z7042,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4950,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z977 20),(R (R Z5576 u63 63) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1842 u44 44),Z6362,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z7073 u80 80),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z270,(R (R Z5207 u63 63) u127 127),Z270,Z270⟩,⟨(R u71 Z1161 71),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R Z6668 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3564,Z7220,Z3564,Z3564⟩⟩,⟨⟨Z476,(R (R Z5339 u63 63) u127 127),Z476,Z476⟩,⟨(R u20 Z1399 20),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u121 Z2535 121),Z6807,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3805,(R (R Z7488 u80 80) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5443 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z6056,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),Z6923,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4354 u91 91) u117 117),Z7747,(R (R Z4354 u91 91) u117 117),(R (R Z4354 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4981,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5606,Z1023,Z1023⟩,⟨Z1897,Z6424,Z1897,Z1897⟩,⟨Z3321,Z7098,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z321 71),Z5245,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R (R Z5724 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u108 Z2166 108),(R Z6729 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3632,Z7265,Z3632,Z3632⟩⟩,⟨⟨(R Z541 u76 76),Z5364,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z5854,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R Z2607 u116 116),Z6841,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3861,Z7530,Z3861,Z3861⟩⟩,⟨⟨(R Z782 u48 48),(R Z5465 u91 91),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1744,Z6130,Z1744,Z1744⟩,⟨Z2885,Z6951,Z2885,Z2885⟩,⟨Z4448,(R Z7796 u116 116),Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5009,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5658,Z1088,Z1088⟩,⟨Z1960,Z6496,Z1960,Z1960⟩,⟨Z3386,(R Z7147 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z339 7),Z5277,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),Z5753,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2233 111),Z6750,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3690,(R Z7300 u80 80),Z3690,Z3690⟩⟩,⟨⟨Z606,Z5388,Z606,Z606⟩,⟨Z1554,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1554,Z1554⟩,⟨Z2658,(R Z6872 u116 116),Z2658,Z2658⟩,⟨Z4092,Z7591,Z4092,Z4092⟩⟩,⟨⟨Z864,(R Z5497 u91 91),Z864,Z864⟩,⟨Z1763,Z6212,Z1763,Z1763⟩,⟨(R u57 Z2947 57),Z6995,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4532⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5047 u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z5679 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),(R Z6562 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3501,(R Z7194 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5312 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u94 94),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6783 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3738,(R Z7443 u80 80),Z3738,Z3738⟩⟩,⟨⟨Z647,(R (R Z5417 u63 63) u127 127),Z647,Z647⟩,⟨(R u64 Z1626 64),Z5992,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2678,(R Z6899 u116 116),Z2678,Z2678⟩,⟨Z4266,Z7652,Z4266,Z4266⟩⟩,⟨⟨Z915,Z5527,Z915,Z915⟩,⟨Z1814,Z6292,Z1814,Z1814⟩,⟨(R u121 Z2963 121),(R Z7048 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4956 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z982 20),(R Z5582 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u108 Z1853 108),Z6376,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u108 Z3107 108),(R (R Z7077 u80 80) u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z291,(R Z5219 u91 91),Z291,Z291⟩,⟨(R u71 Z1169 71),Z5708,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z6710 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3570,Z7232,Z3570,Z3570⟩⟩,⟨⟨Z486,Z5343,Z486,Z486⟩,⟨(R u20 Z1405 20),(R (R Z5827 u63 63) u127 127),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u121 Z2548 121),Z6812,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3825,(R Z7499 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5450 u91 91) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6080,Z1706,Z1706⟩,⟨Z2826,(R Z6927 u104 104),Z2826,Z2826⟩,⟨Z4380,(R Z7754 u104 104),Z4380,Z4380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4987 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1047,(R (R Z5631 u63 63) u127 127),Z1047,Z1047⟩,⟨(R Z1920 u117 117),(R Z6444 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3333,Z7128,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5257 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,Z5738,Z1223,Z1223⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6733 u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3644,(R Z7273 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u12 Z548 12),Z5373,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1461,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1461,Z1461⟩,⟨(R Z2612 u116 116),Z6848,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3866,Z7538,Z3866,Z3866⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1751,Z6148,Z1751,Z1751⟩,⟨Z2897,Z6961,Z2897,Z2897⟩,⟨(R (R Z4466 u63 63) u127 127),(R Z7803 u104 104),(R (R Z4466 u63 63) u127 127),(R (R Z4466 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5662 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6516 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3437,(R Z7158 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5284 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R (R Z5760 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6754,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3708,(R Z7398 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z621,Z5395,Z621,Z621⟩,⟨Z1581,Z5960,Z1581,Z1581⟩,⟨(R Z2662 u116 116),Z6885,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4108 u117 117),Z7597,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z882,(R (R (R Z5502 u63 63) u91 91) u127 127),Z882,Z882⟩,⟨Z1787,(R Z6236 u80 80),Z1787,Z1787⟩,⟨(R u121 Z2951 121),Z7001,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4572⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5052 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5685,Z1129,Z1129⟩,⟨Z2042,Z6580,Z2042,Z2042⟩,⟨Z3515,(R (R Z7200 u80 80) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z427 65),(R Z5317 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z5792 u117 117),Z1349,Z1349⟩,⟨(R Z2346 u110 110),(R (R Z6788 u80 80) u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3775,(R (R Z7451 u80 80) u116 116),Z3775,Z3775⟩⟩,⟨⟨Z652,(R Z5426 u91 91),Z652,Z652⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6008,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u20 Z2682 20),Z6904,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z4284,(R Z7695 u116 116),Z4284,Z4284⟩⟩,⟨⟨Z943,Z5540,Z943,Z943⟩,⟨Z1818,(R Z6308 u80 80),Z1818,Z1818⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7056,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4732 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4934,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R (R Z5558 u63 63) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1825,(R Z6328 u80 80),Z1825,Z1825⟩,⟨(R u57 Z3022 57),Z7062,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5193 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5696,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u48 48),Z6604,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3528,Z7205,Z3528,Z3528⟩⟩,⟨⟨Z440,(R (R Z5323 u91 91) u117 117),Z440,Z440⟩,⟨Z1364,Z5804,Z1364,Z1364⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6796,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3783,(R Z7462 u80 80),Z3783,Z3783⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5431 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6030,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6911,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4310 u63 63) u127 127),Z7734,(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4968,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z987 20),Z5587,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1876,Z6404,Z1876,Z1876⟩,⟨(R u126 Z3204 126),Z7085,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z296,(R (R Z5234 u63 63) u127 127),Z296,Z296⟩,⟨Z1177,Z5714,Z1177,Z1177⟩,⟨Z2136,Z6717,Z2136,Z2136⟩,⟨Z3593,Z7248,Z3593,Z3593⟩⟩,⟨⟨Z491,Z5352,Z491,Z491⟩,⟨(R u20 (R u12 Z1411 12) 20),(R Z5832 u117 117),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6828,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3839,Z7513,Z3839,Z3839⟩⟩,⟨⟨(R u71 Z742 71),(R Z5455 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z6110 u80 80),Z1729,Z1729⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6937 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4406 u117 117),Z7769,(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4996,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),Z5650,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1925,Z6464,Z1925,Z1925⟩,⟨Z3375,Z7136,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z331 71),Z5268,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),Z5744,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2219 108),Z6739,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3656,(R Z7292 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u12 Z557 12),Z5379,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1487,(R Z5864 u117 117),Z1487,Z1487⟩,⟨Z2632,Z6857,Z2632,Z2632⟩,⟨Z4060,Z7577,Z4060,Z4060⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5484 u91 91) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z6184,Z1756,Z1756⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6976,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,Z4484⟩⟩,⟨⟨⟨Z141,Z5027,Z141,Z141⟩,⟨Z1109,Z5669,Z1109,Z1109⟩,⟨(R u7 Z1984 7),Z6536,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3454,Z7178,Z3454,Z3454⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5302 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1312 u58 58),(R (R Z5767 u63 63) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 Z2282 108),(R Z6759 u104 104),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3716,(R Z7413 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z629,(R Z5408 u117 117),Z629,Z629⟩,⟨(R Z1603 u127 127),Z5976,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2668,Z6890,Z2668,Z2668⟩,⟨Z4224,(R Z7621 u116 116),Z4224,Z4224⟩⟩,⟨⟨Z908,(R (R (R Z5507 u63 63) u91 91) u127 127),Z908,Z908⟩,⟨Z1797,Z6256,Z1797,Z1797⟩,⟨(R u121 Z2956 121),Z7039,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4939,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z974 20),Z5564,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1834,Z6356,Z1834,Z1834⟩,⟨(R u121 Z3046 121),(R Z7070 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z267,Z5203,Z267,Z267⟩,⟨(R u7 Z1148 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z6648 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3550,(R Z7213 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z459,Z5335,Z459,Z459⟩,⟨(R u20 Z1396 20),(R (R Z5810 u63 63) u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u57 Z2509 57),(R Z6804 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3789,(R (R Z7477 u80 80) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5440 u91 91),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z6044 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2812 126),Z6919,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4332 u91 91),Z7742,(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4977,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z992 20),(R (R Z5597 u63 63) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1893,Z6412,Z1893,Z1893⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7093 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z318 71),Z5239,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1195 20),Z5719,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6723,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3610,(R Z7255 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u12 Z503 12),Z5361,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R Z5836 u63 63) u127 127),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2593,Z6838,Z2593,Z2593⟩,⟨Z3858,Z7525,Z3858,Z3858⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5462 u91 91),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1740,Z6120,Z1740,Z1740⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6941 u80 80) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4423,(R Z7780 u116 116),Z4423,Z4423⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5001 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5654,Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6488 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3382,(R Z7143 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),Z5274,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z5750,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2223 108),(R Z6746 u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3675,(R Z7297 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z5384,(R (R u12 Z569 12) u44 44),(R (R u12 Z569 12) u44 44)⟩,⟨(R Z1497 u94 94),(R (R Z5868 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2655,(R Z6867 u116 116),Z2655,Z2655⟩,⟨Z4076,Z7588,Z4076,Z4076⟩⟩,⟨⟨(R u65 Z854 65),(R Z5494 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z6196,Z1760,Z1760⟩,⟨(R u57 Z2941 57),Z6991,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4506⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5035 u63 63) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1118,(R Z5676 u117 117),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6548,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3472,(R Z7191 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R (R Z5782 u63 63) u127 127),Z1317,Z1317⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6779 u80 80),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3733,(R Z7435 u80 80),Z3733,Z3733⟩⟩,⟨⟨Z638,(R (R (R Z5414 u63 63) u117 117) u127 127),Z638,Z638⟩,⟨Z1614,Z5986,Z1614,Z1614⟩,⟨(R u20 Z2673 20),Z6894,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨(R (R Z4252 u63 63) u127 127),Z7646,(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨(R Z912 u84 84),Z5518,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1805,Z6272,Z1805,Z1805⟩,⟨(R u121 Z2960 121),Z7043,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4708 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4951 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z978 20),(R Z5577 u117 117),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1844 u44 44),Z6364,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3071,(R Z7074 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z284,(R Z5209 u91 91),Z284,Z284⟩,⟨(R u71 Z1163 71),Z5705,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6672,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3566,(R Z7225 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z483,Z5340,Z483,Z483⟩,⟨(R u20 (R u12 Z1402 12) 20),Z5814,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u121 Z2541 121),Z6808,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3806,Z7490,Z3806,Z3806⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5444 u91 91),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z6060,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2818 126),Z6924,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4356 u91 91) u117 117),(R Z7749 u104 104),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4982,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5607 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1899,Z6428,Z1899,Z1899⟩,⟨Z3322,(R Z7105 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5246 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,Z5726,Z1212,Z1212⟩,⟨(R u108 Z2177 108),Z6730,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3635,Z7266,Z3635,Z3635⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z5367,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5855,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2608 u116 116),(R Z6843 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3862,Z7531,Z3862,Z3862⟩⟩,⟨⟨Z811,(R (R Z5469 u91 91) u117 117),Z811,Z811⟩,⟨Z1746,Z6132,Z1746,Z1746⟩,⟨(R u64 Z2886 64),(R Z6957 u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨Z4452,Z7797,Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5659 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1969,Z6500,Z1969,Z1969⟩,⟨Z3388,(R Z7150 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),Z5279,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z5757 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6751,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3691,(R Z7301 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z609,(R (R Z5389 u63 63) u127 127),Z609,Z609⟩,⟨Z1564,(R (R Z5872 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2659,(R (R Z6876 u104 104) u116 116),Z2659,Z2659⟩,⟨Z4100,(R Z7592 u104 104),Z4100,Z4100⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1764,(R Z6216 u104 104),Z1764,Z1764⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6996 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5048,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z5681,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6564 u116 116),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3505,(R Z7195 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z421 65),(R Z5314 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u94 94),Z5786,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u111 Z2332 111),(R Z6784 u80 80),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3739,(R Z7444 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z649,(R Z5419 u91 91),Z649,Z649⟩,⟨Z1637,Z5996,Z1637,Z1637⟩,⟨(R u20 Z2679 20),Z6900,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z4272,(R Z7658 u116 116),Z4272,Z4272⟩⟩,⟨⟨(R Z916 u84 84),(R Z5528 u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1815,(R Z6296 u80 80),Z1815,Z1815⟩,⟨(R u121 Z2964 121),(R Z7051 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4726 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4961 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z983 20),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u108 Z1859 108),Z6380,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7080 u80 80) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z292,(R Z5220 u91 91),Z292,Z292⟩,⟨(R u71 Z1171 71),Z5709,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R Z6712 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3572,Z7237,Z3572,Z3572⟩⟩,⟨⟨(R Z487 u76 76),Z5344,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u12 Z1406 12),(R Z5828 u117 117),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2556 u117 117),(R Z6816 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3830,Z7500,Z3830,Z3830⟩⟩,⟨⟨(R u7 Z713 7),(R Z5451 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6100,Z1712,Z1712⟩,⟨Z2848,(R Z6932 u80 80),Z2848,Z2848⟩,⟨Z4384,(R Z7757 u116 116),Z4384,Z4384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4990 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,Z5638,Z1049,Z1049⟩,⟨(R Z1921 u117 117),Z6448,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3337,Z7129,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z327 71),Z5262,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R Z5739 u117 117),Z1224,Z1224⟩,⟨(R (R Z2212 u44 44) u47 47),Z6734,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3645,(R Z7276 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z549 12),Z5374,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5860,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,Z6849,Z2613,Z2613⟩,⟨Z3868,(R Z7544 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z833,(R Z5473 u91 91),Z833,Z833⟩,⟨Z1752,Z6168,Z1752,Z1752⟩,⟨Z2908,Z6962,Z2908,Z2908⟩,⟨(R (R Z4468 u63 63) u127 127),(R (R Z7810 u104 104) u116 116),(R (R Z4468 u63 63) u127 127),(R (R Z4468 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5018,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5663,Z1103,Z1103⟩,⟨(R Z1975 u110 110),(R Z6526 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3439,Z7162,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z344 7),Z5290,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u91 91),Z5763,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6755,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3710,(R Z7401 u80 80),Z3710,Z3710⟩⟩,⟨⟨Z623,(R (R Z5396 u63 63) u127 127),Z623,Z623⟩,⟨Z1582,Z5964,Z1582,Z1582⟩,⟨(R Z2663 u116 116),(R Z6886 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4118 u63 63) u127 127),Z7598,(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨Z895,(R (R Z5503 u91 91) u117 117),Z895,Z895⟩,⟨Z1788,Z6240,Z1788,Z1788⟩,⟨(R u121 Z2952 121),(R Z7007 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u48 48),(R Z6584 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3519,(R Z7201 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z428 65),(R Z5318 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,Z5793,Z1352,Z1352⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z6791 u80 80) u116 116),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3776,(R Z7452 u80 80),Z3776,Z3776⟩⟩,⟨⟨Z653,(R (R Z5427 u91 91) u117 117),Z653,Z653⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6012 u104 104),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u20 Z2684 20),Z6905,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨(R Z4300 u117 117),(R Z7703 u116 116),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5541 u63 63) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1819,(R Z6310 u80 80),Z1819,Z1819⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7058,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4935,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),Z5561,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1828,(R (R Z6332 u80 80) u104 104),Z1828,Z1828⟩,⟨(R u57 Z3032 57),(R Z7063 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5195,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z6612 u104 104),Z2083,Z2083⟩,⟨Z3530,Z7207,Z3530,Z3530⟩⟩,⟨⟨(R u12 Z452 12),(R Z5324 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1365,Z5805,Z1365,Z1365⟩,⟨(R u111 Z2438 111),Z6797,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3784,(R (R Z7463 u80 80) u104 104),Z3784,Z3784⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5432 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6032,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6912 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4312 u63 63) u127 127),(R Z7736 u104 104),(R (R Z4312 u63 63) u127 127),(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4971,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z988 20),Z5588,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1879,Z6406,Z1879,Z1879⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7086,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z297,Z5235,Z297,Z297⟩,⟨Z1182,Z5715,Z1182,Z1182⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6718,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3594,Z7249,Z3594,Z3594⟩⟩,⟨⟨(R Z492 u76 76),Z5353,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u20 Z1412 20),(R Z5833 u117 117),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6829,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3840,(R Z7520 u116 116),Z3840,Z3840⟩⟩,⟨⟨(R u71 Z745 71),(R Z5458 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R Z6112 u80 80),Z1734,Z1734⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6938 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4408 u117 117),(R Z7771 u104 104),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4997,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),(R (R Z5651 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1928,Z6468,Z1928,Z1928⟩,⟨Z3376,Z7137,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z332 71),Z5269,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1233 u84 84),Z5745,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6740,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3658,(R Z7293 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u12 Z558 12),Z5380,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1490,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1490,Z1490⟩,⟨Z2635,(R Z6858 u104 104),Z2635,Z2635⟩,⟨Z4068,Z7578,Z4068,Z4068⟩⟩,⟨⟨(R u65 Z849 65),(R Z5485 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z6188,Z1757,Z1757⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6980 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,Z4492⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z5028 u63 63) u127 127),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1112,Z5670,Z1112,Z1112⟩,⟨(R u7 Z1987 7),Z6538,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3456,(R Z7188 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z387,Z5305,Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),Z5777,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z6762 u116 116),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3718,(R Z7414 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z631,Z5409,Z631,Z631⟩,⟨(R (R Z1604 u91 91) u127 127),Z5978,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2669,Z6891,Z2669,Z2669⟩,⟨Z4232,(R Z7632 u116 116),Z4232,Z4232⟩⟩,⟨⟨Z909,(R (R (R Z5508 u63 63) u91 91) u127 127),Z909,Z909⟩,⟨Z1799,Z6260,Z1799,Z1799⟩,⟨(R u121 Z2957 121),Z7040,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4946,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z975 20),(R (R Z5565 u63 63) u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1837,Z6358,Z1837,Z1837⟩,⟨(R u121 Z3047 121),(R Z7071 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z268,Z5205,Z268,Z268⟩,⟨(R u7 Z1149 7),(R Z5702 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6652,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3551,Z7215,Z3551,Z3551⟩⟩,⟨⟨Z472,(R Z5336 u117 117),Z472,Z472⟩,⟨(R u12 Z1397 12),(R Z5811 u117 117),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u57 Z2512 57),Z6805,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3801,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3801,Z3801⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5441 u91 91),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z6048,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),Z6920,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4336 u91 91),(R Z7743 u104 104),(R Z4336 u91 91),(R Z4336 u91 91)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4978 u63 63) u127 127),Z35,Z35⟩,⟨(R u20 Z994 20),Z5600,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1894,Z6416,Z1894,Z1894⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),Z5241,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1200 20),Z5722,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6725,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3613,Z7256,Z3613,Z3613⟩⟩,⟨⟨Z519,(R (R Z5362 u63 63) u127 127),Z519,Z519⟩,⟨(R (R Z1442 u84 84) u91 91),(R (R Z5837 u63 63) u127 127),(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨Z2596,Z6839,Z2596,Z2596⟩,⟨Z3859,(R Z7526 u104 104),Z3859,Z3859⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1741,Z6124,Z1741,Z1741⟩,⟨Z2878,(R (R Z6944 u80 80) u116 116),Z2878,Z2878⟩,⟨Z4428,(R Z7785 u116 116),Z4428,Z4428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5006,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5655,Z1079,Z1079⟩,⟨Z1956,Z6492,Z1956,Z1956⟩,⟨Z3384,Z7145,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),Z5275,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5751 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2224 108),Z6748,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3677,(R Z7298 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),(R Z5386 u117 117),(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨(R Z1498 u94 94),(R Z5869 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2656,Z6868,Z2656,Z2656⟩,⟨Z4080,Z7589,Z4080,Z4080⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5495 u91 91) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,Z6200,Z1761,Z1761⟩,⟨(R u57 Z2945 57),Z6992,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5044,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1121,Z5677,Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R Z6550 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3475,(R Z7192 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z402 1),Z5310,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1322,(R Z5783 u117 117),Z1322,Z1322⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6780 u80 80),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3735,(R (R Z7439 u80 80) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z644,Z5415,Z644,Z644⟩,⟨(R u64 Z1615 64),Z5988,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u20 Z2675 20),Z6895,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨(R Z4256 u91 91),(R Z7647 u104 104),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨(R Z913 u84 84),Z5519,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1808,(R Z6276 u104 104),Z1808,Z1808⟩,⟨(R u121 Z2961 121),Z7044,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4954 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z979 20),Z5579,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u108 Z1846 108),Z6368,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u64 Z3089 64),(R Z7075 u80 80),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z287,(R Z5212 u91 91),Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R Z5706 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3568,Z7227,Z3568,Z3568⟩⟩,⟨⟨Z484,Z5341,Z484,Z484⟩,⟨(R u20 Z1403 20),(R (R Z5815 u63 63) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u121 Z2542 121),Z6809,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3820,Z7491,Z3820,Z3820⟩⟩,⟨⟨Z705,(R Z5448 u91 91),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6068,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2821 u117 117),Z6925,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R (R (R Z4366 u63 63) u91 91) u127 127),(R Z7752 u116 116),(R (R (R Z4366 u63 63) u91 91) u127 127),(R (R (R Z4366 u63 63) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4983,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R (R Z5616 u63 63) u127 127),Z1044,Z1044⟩,⟨(R Z1918 u117 117),(R Z6432 u104 104),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z3326,Z7107,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z324 71),Z5252,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,Z5730,Z1217,Z1217⟩,⟨(R Z2187 u110 110),Z6731,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3641,(R Z7267 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z5371,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5856 u63 63) u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2610 u116 116),(R Z6846 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3863,Z7532,Z3863,Z3863⟩⟩,⟨⟨(R u1 Z814 1),(R Z5470 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,Z6136,Z1749,Z1749⟩,⟨(R u64 Z2887 64),Z6959,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R Z4456 u117 117),(R Z7798 u104 104),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5011 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5660,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6508,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3390,(R Z7153 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z341 7),Z5282,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),Z5758,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2270 108),Z6752,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3696,(R (R Z7302 u80 80) u104 104),Z3696,Z3696⟩⟩,⟨⟨Z615,(R Z5393 u117 117),Z615,Z615⟩,⟨Z1565,Z5956,Z1565,Z1565⟩,⟨(R Z2660 u116 116),(R Z6883 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4104,(R Z7595 u116 116),Z4104,Z4104⟩⟩,⟨⟨(R u20 Z877 20),(R Z5500 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1765,(R Z6228 u116 116),Z1765,Z1765⟩,⟨(R u121 Z2949 121),(R Z6999 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5049,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R Z5683 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),Z6572,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3509,(R Z7196 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z422 65),(R Z5315 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),(R (R Z5787 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u111 Z2334 111),(R Z6785 u80 80),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3756,(R Z7445 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z650,(R Z5420 u91 91),Z650,Z650⟩,⟨(R (R Z1654 u94 94) u128 128),Z6000,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2680,Z6901,Z2680,Z2680⟩,⟨Z4276,Z7688,Z4276,Z4276⟩⟩,⟨⟨Z917,(R (R Z5531 u63 63) u127 127),Z917,Z917⟩,⟨Z1816,(R Z6300 u80 80),Z1816,Z1816⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7054,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4728 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4963 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z984 20),Z5584,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6384 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7082,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z293,(R (R (R Z5221 u63 63) u91 91) u127 127),Z293,Z293⟩,⟨(R u71 Z1172 71),Z5711,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3579,Z7239,Z3579,Z3579⟩⟩,⟨⟨(R Z488 u76 76),Z5346,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5829,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2560,Z6817,Z2560,Z2560⟩,⟨Z3833,Z7502,Z3833,Z3833⟩⟩,⟨⟨(R u7 Z716 7),(R Z5452 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,Z6102,Z1723,Z1723⟩,⟨(R Z2851 u63 63),(R Z6933 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z4388,(R (R Z7761 u104 104) u116 116),Z4388,Z4388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4991,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1060,(R (R Z5642 u63 63) u127 127),Z1060,Z1060⟩,⟨(R Z1922 u117 117),Z6452,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3339,Z7130,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z328 71),Z5265,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,Z5740,Z1228,Z1228⟩,⟨(R Z2213 u44 44),Z6735,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3649,Z7277,Z3649,Z3649⟩⟩,⟨⟨(R u12 Z551 12),Z5376,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5861 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2619,(R Z6851 u104 104),Z2619,Z2619⟩,⟨Z3875,(R Z7566 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z840 65),(R Z5479 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z6172,Z1753,Z1753⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6965,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨Z4472,(R (R Z7825 u104 104) u116 116),Z4472,Z4472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5019,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5664,Z1105,Z1105⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6528 u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3443,(R (R Z7165 u104 104) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5291 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z5764 u117 117),Z1288,Z1288⟩,⟨(R u108 Z2276 108),Z6756,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3712,(R Z7403 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z625,Z5405,Z625,Z625⟩,⟨(R Z1600 u91 91),Z5968,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2664 u116 116),Z6887,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7600 u104 104),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨Z897,(R (R Z5504 u91 91) u117 117),Z897,Z897⟩,⟨Z1790,Z6244,Z1790,Z1790⟩,⟨(R u121 Z2953 121),(R Z7025 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5054,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5693,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,(R Z6596 u116 116),Z2053,Z2053⟩,⟨Z3522,Z7202,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z430 65),(R Z5319 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5794,Z1358,Z1358⟩,⟨(R u112 (R u111 Z2429 111) 112),Z6793,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3778,(R Z7453 u80 80),Z3778,Z3778⟩⟩,⟨⟨Z654,(R Z5428 u91 91),Z654,Z654⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6022 u116 116),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u20 Z2685 20),Z6906,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z4304,Z7704,Z4304,Z4304⟩⟩,⟨⟨(R Z966 u84 84),Z5548,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1821,(R Z6312 u80 80),Z1821,Z1821⟩,⟨Z3018,Z7059,Z3018,Z3018⟩,Z4925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32627 ok32627)
