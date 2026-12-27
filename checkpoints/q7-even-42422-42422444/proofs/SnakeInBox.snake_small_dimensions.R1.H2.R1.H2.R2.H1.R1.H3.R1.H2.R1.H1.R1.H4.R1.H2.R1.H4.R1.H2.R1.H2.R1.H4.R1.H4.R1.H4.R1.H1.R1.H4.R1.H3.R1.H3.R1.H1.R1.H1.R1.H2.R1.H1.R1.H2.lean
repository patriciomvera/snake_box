import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s21310 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150395803058917769260) (lf 155653) (lf 155653)) (node (lf 15637733513) (lf 1117018060370149476) (lf 15637733513) (lf 15637733513)) (node (lf 123159329702032) (lf 6789149493632830849036) (lf 123159329702032) (lf 123159329702032)) (lf 3178761)) (node (node (lf 112711552966797) (lf 8634085131775761973300) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 134704134275094) (lf 11879702701) (lf 11879702701)) (node (lf 14832804045) (lf 999906879482658838) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 12416458903) (lf 1008922871206674490) (lf 12416458903) (lf 12416458903)) (node (lf 1515703) (lf 1103509463866605616) (lf 1515703) (lf 1515703)) (node (lf 66528037642343) (lf 999900283754971178) (lf 66528037642343) (lf 66528037642343)) (lf 1116987274916986924)) (node (node (lf 12953329821) (lf 9150611993433217990732) (lf 12953329821) (lf 12953329821)) (node (lf 55530236715013) (lf 909815094786129928) (lf 55530236715013) (lf 55530236715013)) (lf 1728691) (lf 125353654616164))) (node (node (node (lf 1335443) (lf 954857687458938924) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1103473177297993736) (lf 1400875) (lf 1400875)) (node (lf 186922681532436) (lf 6051225691885624573972) (lf 186922681532436) (lf 186922681532436)) (lf 3227927)) (node (node (lf 9731940489) (lf 1116992771199549494) (lf 9731940489) (lf 9731940489)) (node (lf 819754100241744018) (lf 1130507970812559392) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101305041) (lf 7010528444612839030810) (lf 15101305041) (lf 15101305041)) (lf 3490139)) (node (node (lf 50031738707987) (lf 9150485886046581620800) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 138003609010238) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 24294285410) (lf 999906881764360248) (lf 24294285410) (lf 24294285410)) (lf 100064887177270)) (node (node (lf 12013838499) (lf 1035944470044786772) (lf 12013838499) (lf 12013838499)) (node (lf 5839069251) (lf 1071957875511197704) (lf 5839069251) (lf 5839069251)) (lf 7986667575) (lf 774704901707366428))) (node (node (node (lf 11074084997) (lf 94566456623148) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 1130484879725854732) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16711868617) (lf 6789167512429386874900) (lf 16711868617) (lf 16711868617)) (lf 3260711)) (node (node (lf 10403111059) (lf 9150485880549023481910) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 138004682539044) (lf 34638441930791) (lf 34638441930791)) (node (lf 15772442787) (lf 936856485370560544) (lf 15772442787) (lf 15772442787)) (lf 3408241)) (node (node (lf 103914386186381) (lf 9150620994035402981440) (lf 103914386186381) (lf 103914386186381)) (node (lf 864796144030826654) (lf 134705745363048) (lf 864796144030826654) (lf 864796144030826654)) (lf 15906676909) (lf 105562176995392)) (node (node (lf 12148056227) (lf 1035945569556414550) (lf 12148056227) (lf 12148056227)) (node (lf 1044949476249731208) (lf 6272559594774731063308) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2056429) (lf 85770363158556))) (node (node (node (lf 1122437) (lf 8486367063997741006900) (lf 1122437) (lf 1122437)) (node (lf 11879702699) (lf 1130494775867523092) (lf 11879702699) (lf 11879702699)) (node (lf 190221619183642) (lf 936833394954944534) (lf 190221619183642) (lf 190221619183642)) (lf 3424565)) (node (node (lf 1237015) (lf 1026920779055136822) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1103483075184492586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892455) (lf 6789194543922755797030) (lf 1892455) (lf 1892455)) (lf 774704907143184412)) (node (node (lf 12819095703) (lf 1008916276150272072) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305052832) (lf 5903624711100845686792) (lf 869299194305052832) (lf 869299194305052832)) (lf 679987) (lf 1008923973604081750)) (node (node (lf 15503515811) (lf 1026943868799320160) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301381) (lf 6125012663782550487052) (lf 121510062301381) (lf 121510062301381)) (lf 991329) (lf 963856089681149980)))) (node (node (node (node (lf 1161964990027153412) (lf 819749697698054188) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12416491657) (lf 1117019159881777254) (lf 12416491657) (lf 12416491657)) (node (lf 6107619411) (lf 7231889365801174908940) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 7527046286980976582794) (lf 8486529193584326639668) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 138004682424342) (lf 106114751766673) (lf 106114751766673)) (node (lf 123710025195679) (lf 6051252716781923729434) (lf 123710025195679) (lf 123710025195679)) (lf 3457353)) (node (node (lf 1515671) (lf 1008923970718318650) (lf 1515671) (lf 1515671)) (node (lf 12953526453) (lf 1103489673193881656) (lf 12953526453) (lf 12953526453)) (node (lf 62129454227529) (lf 936856486041649194) (lf 62129454227529) (lf 62129454227529)) (lf 1116991672695062580)) (node (node (lf 123708011454621) (lf 8265105231896812109908) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 909817293809418248) (lf 117111747289283) (lf 117111747289283)) (lf 2007253) (lf 1117019160754192486))) (node (node (node (lf 1089541) (lf 963864886713696300) (lf 1089541) (lf 1089541)) (node (lf 1342130966965346338) (lf 1103486371437723656) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 9003002017000365523092) (lf 7231817312605183361044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195163)) (node (node (lf 11879456905) (lf 7822284278442500816950) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112869924) (lf 1103509462792863776) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6913040483) (lf 936849887898042394) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 120407194837147) (lf 9150539929242110165056) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058221) (lf 134704134651972) (lf 12685058221) (lf 12685058221)) (node (lf 131407411962027) (lf 122059750834232) (lf 131407411962027) (lf 131407411962027)) (lf 105562444922938)) (node (node (lf 15235113123) (lf 116556689178708) (lf 15235113123) (lf 15235113123)) (node (lf 6912925769) (lf 936856483759947784) (lf 6912925769) (lf 6912925769)) (lf 16577781975) (lf 8486276978811053899804))) (node (node (node (lf 13221601413) (lf 7822239241346715402292) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1130496974353940492) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711950549) (lf 936849887495389204) (lf 16711950549) (lf 16711950549)) (lf 3195179)) (node (node (lf 14161240211) (lf 7896161326730020814902) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 1130504672680280102) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1603338648727339076) (lf 936839992964333604) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506547)) (node (node (lf 8117288054694580748428) (lf 105561572900928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 864796144030826654) (lf 16443621598) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040935654) (lf 1026930675532202056)) (node (node (lf 15369347237) (lf 117656200806486) (lf 15369347237) (lf 15369347237)) (node (lf 129207314768067) (lf 7231790286609372577804) (lf 129207314768067) (lf 129207314768067)) (lf 2007261) (lf 7822320292945868685340))) (node (node (node (lf 1269899) (lf 9150485879449511854132) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 1103489670777962516) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675210) (lf 936838892513165334) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359031)) (node (node (lf 1252047979033059346) (lf 1053942375879884854) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 66524279136309) (lf 138002266669098) (lf 66524279136309) (lf 66524279136309)) (node (lf 131407143526567) (lf 909828290939125798) (lf 131407143526567) (lf 131407143526567)) (lf 1053928084040663068)) (node (node (lf 1318945) (lf 1026930674659786824) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 7231799291609604079624) (lf 565315) (lf 565315)) (lf 2007267) (lf 1117012563684425818)) (node (node (lf 127005875298467) (lf 1053965465624068192) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323533) (lf 6051252709085342334988) (lf 130306155323533) (lf 130306155323533)) (lf 794689) (lf 1008892086894460956)))) (node (node (node (node (lf 1335429) (lf 864785693971841068) (lf 1335429) (lf 1335429)) (node (lf 15637881009) (lf 136347898544240) (lf 15637881009) (lf 15637881009)) (node (lf 14698602707) (lf 936849886958518284) (lf 14698602707) (lf 14698602707)) (lf 3260685)) (node (node (lf 1302673) (lf 1035926877858742324) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 1130507970409906202) (lf 3691421747) (lf 3691421747)) (node (lf 123160269373598) (lf 7231844337501482516506) (lf 123160269373598) (lf 123160269373598)) (lf 3424597)) (node (node (lf 1220745) (lf 1035951066443415610) (lf 1220745) (lf 1220745)) (node (lf 16711622837) (lf 134705074077752) (lf 16711622837) (lf 16711622837)) (node (lf 15638257893) (lf 1071957878195552304) (lf 15638257893) (lf 15638257893)) (lf 100064886734902)) (node (node (lf 8265006124671624773776) (lf 981901274516242516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377247941) (lf 936839991085285384) (lf 125908377247941) (lf 125908377247941)) (lf 8121147495) (lf 128652189614186))) (node (node (node (lf 4630585349) (lf 1008900882047959084) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981860438154) (lf 134704134160392) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16577716439) (lf 6789122476433113088020) (lf 16577716439) (lf 16577716439)) (lf 3178785)) (node (node (lf 7674638256168252833928) (lf 8486367065097252634678) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915996995749) (lf 1103483074781839396) (lf 103915996995749) (lf 103915996995749)) (node (lf 106993846205060452603936802) (lf 936838893184253984) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3506533)) (node (node (lf 981870491076804746) (lf 9150548936441364922432) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1564735) (lf 134706147917892) (lf 1564735) (lf 1564735)) (node (lf 9224444023324234498218) (lf 122059750932548) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 136348770959418)) (node (node (lf 55528894275619) (lf 9150566962934502342742) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899512329) (lf 1044946173352017928) (lf 4899512329) (lf 4899512329)) (lf 2039929) (lf 8486313007608072929308))) (node (node (node (lf 1122439) (lf 819754095744565300) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 1130507969470382092) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711950537) (lf 999906879348441108) (lf 16711950537) (lf 16711950537)) (lf 3457325)) (node (node (lf 10182836931262867980292) (lf 963870383332311094) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841255) (lf 138002266636326) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108474425541) (lf 1071950180808736804) (lf 128108474425541) (lf 128108474425541)) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 918844283602698312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356162593) (lf 5534653800828964536328) (lf 35738356162593) (lf 35738356162593)) (lf 131407344877742) (lf 109960491941960)) (node (node (lf 125906229502117) (lf 1008926171754922074) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058123378647646346) (lf 8559955859918876213260) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1810621) (lf 900805695837372444))) (node (node (node (lf 42334217805837) (lf 9150539922645040398388) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 1130531059751780372) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 936839992024809494) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309881)) (node (node (lf 12282224791) (lf 1116992771602710582) (lf 12282224791) (lf 12282224791)) (node (lf 11511308769138242404404) (lf 1103509463463952426) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1071984270166999206) (lf 936856485773213734) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 864785695783780396)) (node (node (lf 158336117375009) (lf 1117002666804641864) (lf 158336117375009) (lf 158336117375009)) (node (lf 14161633475) (lf 1071939183813246984) (lf 14161633475) (lf 14161633475)) (lf 2023651) (lf 1053965467436007520)) (node (node (lf 12416508069) (lf 123153758945376) (lf 12416508069) (lf 12416508069)) (node (lf 8707854107422429315212) (lf 7231844329804901122060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3219847) (lf 1035913683719208988)))) (node (node (node (node (lf 1597575) (lf 900814490990870572) (lf 1597575) (lf 1597575)) (node (lf 1044931881714614408) (lf 1103464381204840456) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1744981) (lf 7231979437793722482700) (lf 1744981) (lf 1744981)) (lf 3227925)) (node (node (lf 1302663) (lf 1116991671688364084) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 1103472079396962336) (lf 12148170915) (lf 12148170915)) (node (lf 15101321437) (lf 6789149501329412243482) (lf 15101321437) (lf 15101321437)) (lf 3359063)) (node (node (lf 1515657) (lf 136347495825466) (lf 1515657) (lf 1515657)) (node (lf 2039993) (lf 138004682702904) (lf 2039993) (lf 2039993)) (node (lf 15638241481) (lf 936853188446240824) (lf 15638241481) (lf 15638241481)) (lf 981884783653765174)) (node (node (lf 2886000675) (lf 1008922872280514644) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 936845488643506184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523800663) (lf 9329164400))) (node (node (node (lf 2483200005) (lf 1026915281496997932) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 1130531058946473992) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101255893) (lf 1071944682176774164) (lf 15101255893) (lf 15101255893)) (lf 3195173)) (node (node (lf 1812127763) (lf 7822320307239519846454) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 134703731736612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15369789603) (lf 936849888300695584) (lf 15369789603) (lf 15369789603)) (lf 3391851)) (node (node (lf 18143888236557) (lf 1008911878103760960) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 16846143690) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906726117) (lf 130857454616680) (lf 15906726117) (lf 15906726117)) (lf 1035933476740448320)) (node (node (lf 10773348923200854310916) (lf 1008923971792142422) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399365) (lf 5682263784414951669772) (lf 14027399365) (lf 14027399365)) (lf 16712016057) (lf 819740901605031964))) (node (node (node (lf 17716813828) (lf 7527136372163099492404) (lf 17716813828) (lf 17716813828)) (node (lf 8707655931444491223180) (lf 1103509461450686476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1117015867253227720) (lf 130855843561492) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3260721)) (node (node (lf 10537312389) (lf 1008906379606097974) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322647) (lf 138003608813606) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003074085041039229092) (lf 8560118002699601379364) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3219847)) (node (node (lf 14966595743) (lf 981894678385999944) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 909804099669688328) (lf 106115691389089) (lf 106115691389089)) (lf 974931) (lf 1008922874092453972)) (node (node (lf 161631833481250) (lf 1117012562812010586) (lf 161631833481250) (lf 161631833481250)) (node (lf 114912724082885) (lf 6272568601973985820684) (lf 114912724082885) (lf 114912724082885)) (lf 1040497) (lf 954848890426392604))) (node (node (node (lf 112710479126669) (lf 963869283820683316) (lf 112710479126669) (lf 112710479126669)) (node (lf 167130062790700) (lf 1103478675795738646) (lf 167130062790700) (lf 167130062790700)) (node (lf 14832853149) (lf 999895884366217238) (lf 14832853149) (lf 14832853149)) (lf 3473723)) (node (node (lf 10134659209) (lf 1116998268757737530) (lf 10134659209) (lf 10134659209)) (node (lf 12416639157) (lf 1103486374122078256) (lf 12416639157) (lf 12416639157)) (node (lf 1908841) (lf 7010555475006696325162) (lf 1908841) (lf 1908841)) (lf 1008900883859898412)) (node (node (lf 123705863954589) (lf 9150539935839179931724) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530236715075) (lf 936833394015420424) (lf 55530236715075) (lf 55530236715075)) (lf 2056403) (lf 1117015862219309152)) (node (node (lf 11879637129) (lf 9150621013826612281444) (lf 11879637129) (lf 11879637129)) (node (lf 123159329734856) (lf 6272631652368769122316) (lf 123159329734856) (lf 123159329734856)) (lf 3293443) (lf 1116978477548830748))))) (node (node (node (node (node (lf 286725) (lf 7822239236948668891180) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 1053968764158951526) (lf 12416589989) (lf 12416589989)) (node (lf 1728595) (lf 999890386136907788) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 6346382602072256233604) (lf 1008905280094470196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 138002669158422) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832803997) (lf 114362766508054) (lf 14832803997) (lf 14832803997)) (lf 3195205)) (node (node (lf 1319063) (lf 1053958868151468090) (lf 1319063) (lf 1319063)) (node (lf 16711622839) (lf 134706147754032) (lf 16711622839) (lf 16711622839)) (node (lf 62129454243913) (lf 8560118005998136262698) (lf 62129454243913) (lf 62129454243913)) (lf 94567060717612)) (node (node (lf 15100813469) (lf 1117004865827897420) (lf 15100813469) (lf 15100813469)) (node (lf 55531042086981) (lf 936836692550352904) (lf 55531042086981) (lf 55531042086981)) (lf 9224480056518695862450) (lf 1117018060974129252))) (node (node (node (lf 1597587) (lf 8412679162496524402732) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1103475376321282056) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916741) (lf 6125012668180596998164) (lf 14295916741) (lf 14295916741)) (lf 3277079)) (node (node (lf 10805715085) (lf 100064014319670) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 1103489671583268896) (lf 1482805) (lf 1482805)) (node (lf 15101206689) (lf 8560054946807259938842) (lf 15101206689) (lf 15101206689)) (lf 3318163)) (node (node (lf 1270046982634954770) (lf 918839884616663104) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12953559221) (lf 1103509464806129726) (lf 12953559221) (lf 12953559221)) (node (lf 199018786078762) (lf 8560172056890246201400) (lf 199018786078762) (lf 199018786078762)) (lf 1116992772475125814)) (node (node (lf 15235063971) (lf 9150621005030519259220) (lf 15235063971) (lf 15235063971)) (node (lf 6912811075) (lf 909831587460792328) (lf 6912811075) (lf 6912811075)) (lf 16712130791) (lf 7084324429206577840156))) (node (node (node (lf 13221568645) (lf 1116987274044571692) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458380) (lf 1103469879031496716) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1761481) (lf 936842190913880084) (lf 1761481) (lf 1761481)) (lf 3309863)) (node (node (lf 12013723795) (lf 918834387058524214) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 1130496976098770982) (lf 34638441930775) (lf 34638441930775)) (node (lf 8634112179769926238370) (lf 130855441006624) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457393)) (node (node (lf 88521223348365) (lf 1053947873438023744) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935550638) (lf 16443621584) (lf 105565935550638) (lf 105565935550638)) (lf 15906480301) (lf 105562445430848)) (node (node (lf 15369281699) (lf 1035945570495938646) (lf 15369281699) (lf 15369281699)) (node (lf 120410282221763) (lf 6493920523659648335884) (lf 120410282221763) (lf 120410282221763)) (lf 2056413) (lf 7379562406379015110684))) (node (node (node (lf 1187977) (lf 864790092018352180) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 1103475377126588436) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066955) (lf 999883789738131478) (lf 122610245066955) (lf 122610245066955)) (lf 3473717)) (node (node (lf 47832446984211) (lf 1035927977370370102) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 1130507971483648042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 999895885439959078) (lf 7047274535) (lf 7047274535)) (lf 85771235573788)) (node (node (lf 14966579351) (lf 8486529204579442917448) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 936830095480487944) (lf 869299194036617376) (lf 869299194036617376)) (lf 1666396739890462770) (lf 1026938372113596502)) (node (node (lf 12282355879) (lf 8634112177562782056544) (lf 12282355879) (lf 12282355879)) (node (lf 130306155323589) (lf 6789095450437302304780) (lf 130306155323589) (lf 130306155323589)) (lf 991297) (lf 9150548916650155622428)))) (node (node (node (node (lf 1106053) (lf 9150404810258172526636) (lf 1106053) (lf 1106053)) (node (lf 15637880997) (lf 1117021358502314090) (lf 15637880997) (lf 15637880997)) (node (lf 14698586323) (lf 1071950179198124044) (lf 14698586323) (lf 14698586323)) (lf 3178765)) (node (node (lf 7527046286980775231620) (lf 1026919678603984948) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460881) (lf 1130494776270176282) (lf 12953460881) (lf 12953460881)) (node (lf 122610245099679) (lf 6125039693076896153626) (lf 122610245099679) (lf 122610245099679)) (lf 3457357)) (node (node (lf 10805747849) (lf 117655261069370) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184565) (lf 134703731900472) (lf 136902151184565) (lf 136902151184565)) (node (lf 66527500738633) (lf 7010591507102250238000) (lf 66527500738633) (lf 66527500738633)) (lf 1116991672963498036)) (node (node (lf 12953329809) (lf 963886876006727764) (lf 12953329809) (lf 12953329809)) (node (lf 125907840311491) (lf 936838891573641224) (lf 125907840311491) (lf 125907840311491)) (lf 2007221) (lf 126452897923174))) (node (node (node (lf 872488965) (lf 8412724198492798189612) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 1103489669972656136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1761367) (lf 1071941383641841684) (lf 1761367) (lf 1761367)) (lf 3244315)) (node (node (lf 14026940553) (lf 7896071254737473241142) (lf 14026940553) (lf 14026940553)) (node (lf 1387139475112869908) (lf 138004682506272) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 7181475939) (lf 999900282681229338) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 711654513434574986) (lf 954868682575216704) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12685058205) (lf 138002669535300) (lf 12685058205) (lf 12685058205)) (node (lf 131407411765419) (lf 1044949475108126776) (lf 131407411765419) (lf 131407411765419)) (lf 109960491499578)) (node (node (lf 8338730055520019054755) (lf 1117009264277127252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229559387750466) (lf 999906878543134728) (lf 1468229559387750466) (lf 1468229559387750466)) (lf 16577781943) (lf 774704905331245084))) (node (node (node (lf 11074183301) (lf 7896026217641687826484) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 1103478675124649996) (lf 103915460059301) (lf 103915460059301)) (node (lf 1843413) (lf 8560117993903508357140) (lf 1843413) (lf 1843413)) (lf 3244331)) (node (node (lf 7748434236364146507923) (lf 954863184077553718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1103486373450989606) (lf 105015777091751) (lf 105015777091751)) (node (lf 1603338648727339044) (lf 999890387747520548) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 1116998269160849472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015575691422) (lf 16846274782) (lf 105015575691422) (lf 105015575691422)) (lf 131407344877742) (lf 109960491827272)) (node (node (lf 12148056197) (lf 1117010363788755030) (lf 12148056197) (lf 12148056197)) (node (lf 981896882577490058) (lf 909808497984700428) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007229) (lf 8486403079600620503068))) (node (node (node (lf 1400971) (lf 918833287546896436) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 134704134258708) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956933029675162) (lf 999889287296352278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178809)) (node (node (lf 152837888065559) (lf 1053942376819408950) (lf 152837888065559) (lf 152837888065559)) (node (lf 66524816023607) (lf 134704134438954) (lf 66524816023607) (lf 66524816023607)) (node (lf 135805726941351) (lf 936849888703348774) (lf 135805726941351) (lf 135805726941351)) (lf 1116978478823964700)) (node (node (lf 158333969637404) (lf 1035937872975020104) (lf 158333969637404) (lf 158333969637404)) (node (lf 13624713411) (lf 909809597227909128) (lf 13624713411) (lf 13624713411)) (lf 2007251) (lf 119856096591962)) (node (node (lf 127005875364007) (lf 9150639026026098540640) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793800333) (lf 6125039685380314759180) (lf 121509793800333) (lf 121509793800333)) (lf 3162371) (lf 8486529180390187106332)))) (node (node (node (node (lf 1597573) (lf 9150449846254446313516) (lf 1597573) (lf 1597573)) (node (lf 15637815433) (lf 1103458883646619656) (lf 15637815433) (lf 15637815433)) (node (lf 14430134419) (lf 999900281741705228) (lf 14430134419) (lf 14430134419)) (lf 3293453)) (node (node (lf 1433745) (lf 9150620987438333214772) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 1130511268944838682) (lf 3959857203) (lf 3959857203)) (node (lf 123160269340830) (lf 936836693758312474) (lf 123160269340830) (lf 123160269340830)) (lf 3473749)) (node (node (lf 1515669) (lf 123152819290170) (lf 1515669) (lf 1515669)) (node (lf 1581241) (lf 138003608961080) (lf 1581241) (lf 1581241)) (node (lf 16712016103) (lf 909831590145146928) (lf 16712016103) (lf 16712016103)) (lf 864791193341919286)) (node (node (lf 1335331) (lf 9150566961834990714964) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 909820592344350728) (lf 125907840311429) (lf 125907840311429)) (lf 8121147479) (lf 136348502524016))) (node (node (node (lf 1409392645) (lf 8486529189186280128556) (lf 1409392645) (lf 1409392645)) (node (lf 1053936882281627786) (lf 134705073684488) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14967038103) (lf 7010483405318030360596) (lf 14967038103) (lf 14967038103)) (lf 3211553)) (node (node (lf 1204243) (lf 864791191529979958) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1103486373316771876) (lf 99517816152213) (lf 99517816152213)) (node (lf 15504023779) (lf 6272640670563140157472) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 981871590588432522) (lf 8634085138372831739968) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244535) (lf 138004682801220) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224444023324234301610) (lf 1044949475913433156) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 9329164346)) (node (node (lf 29140078338053) (lf 8412724221582542372950) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047028745) (lf 122059750440968) (lf 7047028745) (lf 7047028745)) (lf 8121032761) (lf 810733702350274588))) (node (node (node (lf 1237127) (lf 9150404814656219037748) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 1103489670241091596) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843401) (lf 122059347886100) (lf 1843401) (lf 1843401)) (lf 3178801)) (node (node (lf 10182981046450943836164) (lf 9150548930943806783542) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841239) (lf 134704134406182) (lf 105015642841239) (lf 105015642841239)) (node (lf 130307766132933) (lf 6789194542823244169252) (lf 130307766132933) (lf 130307766132933)) (lf 3473785)) (node (node (lf 10805829787) (lf 954873079682203720) (lf 10805829787) (lf 10805829787)) (node (lf 35737953509409) (lf 5682227753418909384712) (lf 35737953509409) (lf 35737953509409)) (lf 7584161841) (lf 1008918476045942860)) (node (node (lf 125905692565637) (lf 9150612001129799385178) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173196812426) (lf 1071938084570038284) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1126034063100707004) (lf 918820094346887196))) (node (node (node (lf 1206988891270258692) (lf 954862085505450036) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16040583343) (lf 138004682407956) (lf 16040583343) (lf 16040583343)) (node (lf 15101305051) (lf 999892585831284758) (lf 15101305051) (lf 15101305051)) (lf 3359035)) (node (node (lf 14429905047) (lf 1008911876090232890) (lf 14429905047) (lf 14429905047)) (node (lf 1405189058732695606) (lf 134706147704874) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1108013067185963174) (lf 130855441055782) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 954857688331354156)) (node (node (lf 1297089473536073756) (lf 109959619412040) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 15235375299) (lf 5903651732698609958920) (lf 15235375299) (lf 15235375299)) (lf 2023635) (lf 123154362925152)) (node (node (lf 11208532105) (lf 1117015861346893920) (lf 11208532105) (lf 11208532105)) (node (lf 8707854109071898083468) (lf 936836692818788364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3252619) (lf 9150620974244193681436)))) (node (node (node (node (lf 1204363) (lf 9150485875051465343020) (lf 1204363) (lf 1204363)) (node (lf 1044936279761125512) (lf 1130485978969063432) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 186922681647172) (lf 936856484028383244) (lf 186922681647172) (lf 186922681647172)) (lf 3277077)) (node (node (lf 1433735) (lf 98964503134260) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 1103473178908606496) (lf 12148170899) (lf 12148170899)) (node (lf 15101321425) (lf 999890387076431898) (lf 15101321425) (lf 15101321425)) (lf 3359067)) (node (node (lf 828750302433935496) (lf 8456634426) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638576050203) (lf 1130511271360757822) (lf 34638576050203) (lf 34638576050203)) (node (lf 16712016073) (lf 999903583229427768) (lf 16712016073) (lf 16712016073)) (lf 1008906381418037302)) (node (node (lf 3422871587) (lf 1008922873220038740) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 909828288925859848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523800631) (lf 136348502573176))) (node (node (node (lf 4630683653) (lf 1035922479812231212) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 134706147426312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761493) (lf 936838892378947604) (lf 1761493) (lf 1761493)) (lf 3162407)) (node (node (lf 10403094675) (lf 7896107283534492270646) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 134704134389796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15772475619) (lf 999900283083882528) (lf 15772475619) (lf 15772475619)) (lf 3441003)) (node (node (lf 15944730714125) (lf 1026926275673751616) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432179870104240182) (lf 134705745313896) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 15906726093) (lf 127558248693864) (lf 15906726093) (lf 15906726093)) (lf 1053947875249963072)) (node (node (lf 10773348927598900822020) (lf 9150593984532266614870) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035269) (lf 5903624713299868942348) (lf 128107132035269) (lf 128107132035269)) (lf 1121531563521933496) (lf 9150404801462079504412))) (node (node (node (lf 145140366778372) (lf 7822284277342989189172) (lf 145140366778372) (lf 145140366778372)) (node (lf 8707709976289488486540) (lf 138004682342412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794139) (lf 1044957169273602068) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 12147990677) (lf 9150593966940080570422) (lf 12147990677) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 134706147672102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003056068993060733092) (lf 936856485638996004) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3416479)) (node (node (lf 10671579287) (lf 8634085142770878251080) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 936825697433911304) (lf 106115691323553) (lf 106115691323553)) (lf 974899) (lf 1117009265149542484)) (node (node (lf 161635054706722) (lf 8486529217773582450784) (lf 161635054706722) (lf 161635054706722)) (node (lf 130306155323595) (lf 936831195260567564) (lf 130306155323595) (lf 130306155323595)) (lf 1040481) (lf 954848891365916700))) (node (node (node (lf 112711552868493) (lf 9150548929844295155764) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369155863667154988) (lf 1103486372377247766) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101305045) (lf 936849887629606934) (lf 15101305045) (lf 15101305045)) (lf 3506491)) (node (node (lf 12416376981) (lf 105561572507706) (lf 12416376981) (lf 12416376981)) (node (lf 12953526455) (lf 1103489672657010736) (lf 12953526455) (lf 12953526455)) (node (lf 62129454243941) (lf 1071953479746322474) (lf 62129454243941) (lf 62129454243941)) (lf 1026915282369413164)) (node (node (lf 15100813471) (lf 963882478899740748) (lf 15100813471) (lf 15100813471)) (node (lf 46734412161093) (lf 999883788798607368) (lf 46734412161093) (lf 46734412161093)) (lf 2056371) (lf 123154363039840)) (node (node (lf 15637815463) (lf 1053967664647323748) (lf 15637815463) (lf 15637815463)) (node (lf 1008921229187940496) (lf 6789140486433576091660) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3318163) (lf 85770363600924))))) (node (node (node (node (node (lf 548869) (lf 8043600165833586163756) (lf 548869) (lf 548869)) (node (lf 11879620745) (lf 1117019159479058534) (lf 11879620745) (lf 11879620745)) (node (lf 5839167571) (lf 6789167508031340363788) (lf 5839167571) (lf 5839167571)) (lf 3227913)) (node (node (lf 7526974222789667537028) (lf 9150593965840568942644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460911) (lf 1103509462121775126) (lf 12953460911) (lf 12953460911)) (node (lf 14832738461) (lf 122059750555670) (lf 14832738461) (lf 14832738461)) (lf 3162439)) (node (node (lf 12416376969) (lf 116555749425210) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 138004682637360) (lf 16711622839) (lf 16711622839)) (node (lf 66527500755017) (lf 1071957877792899114) (lf 66527500755017) (lf 66527500755017)) (lf 94567329153068)) (node (node (lf 106113677893777) (lf 112158642667596) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926090784102505085681668) (lf 999887087333539848) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2040053) (lf 1117018061242564708))) (node (node (node (lf 1597603) (lf 963864885774172204) (lf 1597603) (lf 1597603)) (node (lf 1342104577746755618) (lf 1103483072902791176) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14832804037) (lf 6789095454835348815892) (lf 14832804037) (lf 14832804037)) (lf 3293463)) (node (node (lf 11879456909) (lf 7379562420672666271798) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579237) (lf 134704134357024) (lf 31339638579237) (lf 31339638579237)) (node (lf 1013431976714698912) (lf 1071950180137648154) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3514795)) (node (node (lf 1270064574820999186) (lf 9150503900445091135552) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 12953559213) (lf 134706147868734) (lf 12953559213) (lf 12953559213)) (node (lf 199018786078762) (lf 114362766786616) (lf 199018786078762) (lf 199018786078762)) (lf 100064618856502)) (node (node (lf 11476983971) (lf 1053958868554301524) (lf 11476983971) (lf 11476983971)) (node (lf 712777) (lf 1071961174046130184) (lf 712777) (lf 712777)) (lf 16712130775) (lf 7895981168451274506268))) (node (node (node (lf 10000375941) (lf 7379517383576880857140) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510409228) (lf 1103473177566429196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 2040023) (lf 936845489448812564) (lf 2040023) (lf 2040023)) (lf 3326247)) (node (node (lf 14161207443) (lf 9150503894947532996662) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1103478676869480486) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876069) (lf 1044949473497514016) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 103914654638221) (lf 9150639008433912496192) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565935550622) (lf 16846274768) (lf 105565935550622) (lf 105565935550622)) (lf 1067481769849749676) (lf 1008916276754251848)) (node (node (lf 125906229436579) (lf 1053959968065929302) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206375243971) (lf 6789068428839538032652) (lf 129206375243971) (lf 129206375243971)) (lf 2056381) (lf 864776897878818844))) (node (node (node (lf 1646729) (lf 9150449850652492824628) (lf 1646729) (lf 1646729)) (node (lf 12819243183) (lf 1103486372243030036) (lf 12819243183) (lf 12819243183)) (node (lf 122610245001371) (lf 936836693489877014) (lf 122610245001371) (lf 122610245001371)) (lf 3506485)) (node (node (lf 152835740327954) (lf 9150620988537844842550) (lf 152835740327954) (lf 152835740327954)) (node (lf 1515577) (lf 1103489672254357546) (lf 1515577) (lf 1515577)) (node (lf 13208400238713586335782) (lf 7010591501604692099110) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 864776899690758172)) (node (node (lf 14966841503) (lf 1026930673720262728) (lf 14966841503) (lf 14966841503)) (node (lf 869298094524989600) (lf 999880490263674888) (lf 869298094524989600) (lf 869298094524989600)) (lf 2023669) (lf 117657073221718)) (node (node (lf 15503581351) (lf 1035951067114553440) (lf 15503581351) (lf 15503581351)) (node (lf 114912724033677) (lf 7010456379322219577356) (lf 114912724033677) (lf 114912724033677)) (lf 925793) (lf 8412724189696705167388)))) (node (node (node (node (lf 1138821) (lf 819749698637578284) (lf 1138821) (lf 1138821)) (node (lf 15637717129) (lf 128651317084266) (lf 15637717129) (lf 15637717129)) (node (lf 14295916739) (lf 6789194529629104635916) (lf 14295916739) (lf 14295916739)) (lf 3195149)) (node (node (lf 1187979) (lf 9150611980239078457396) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 1103475377529241626) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123160269373654) (lf 6789122479731647971354) (lf 123160269373654) (lf 123160269373654)) (lf 3375445)) (node (node (lf 12416458901) (lf 1117010363385823290) (lf 12416458901) (lf 12416458901)) (node (lf 1515701) (lf 134704134553656) (lf 1515701) (lf 1515701)) (node (lf 66528037642313) (lf 936849889374437424) (lf 66528037642313) (lf 66528037642313)) (lf 98965107228724)) (node (node (lf 15101075617) (lf 9150548947436481200212) (lf 15101075617) (lf 15101075617)) (node (lf 125907840344261) (lf 6789149491433807593480) (lf 125907840344261) (lf 125907840344261)) (lf 2023543) (lf 126453166358630))) (node (node (node (lf 1409359877) (lf 8486511174787770613804) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981860438178) (lf 134703731507208) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1540295949585891350) (lf 6051252713483388846100) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3277083)) (node (node (lf 14027071633) (lf 8265006136212335362102) (lf 14027071633) (lf 14027071633)) (node (lf 1387137825643986964) (lf 1103473179177041956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6778806339) (lf 8560117997202043240474) (lf 6778806339) (lf 6778806339)) (lf 3424613)) (node (node (lf 8043492070650799079562) (lf 8265105220901695832128) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 138003609059396) (lf 12684992669) (lf 12684992669)) (node (lf 129207851638955) (lf 130855843856440) (lf 129207851638955) (lf 129207851638955)) (lf 123154631229498)) (node (node (lf 1351717) (lf 8265123247394833252438) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 114362766393352) (lf 1646665) (lf 1646665)) (lf 16577650871) (lf 9150359765465805717532))) (node (node (node (lf 13221666949) (lf 8264961099116549947444) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1103483073171226636) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745097) (lf 936853186030321684) (lf 1745097) (lf 1745097)) (lf 3309867)) (node (node (lf 1220629) (lf 9150539923744552026166) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1130507971215212582) (lf 105015777091735) (lf 105015777091735)) (node (lf 1603336999258325028) (lf 6789167521225479897124) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375481)) (node (node (lf 8117414157133615939724) (lf 918844282663174216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581121) (lf 134706148212840) (lf 1581121) (lf 1581121)) (lf 16040935598) (lf 1117002668079775816)) (node (node (lf 15369412773) (lf 8412724223781565628506) (lf 15369412773) (lf 15369412773)) (node (lf 1053954476615417994) (lf 936830095748923404) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1941725) (lf 900805694897848348))) (node (node (node (lf 1663115) (lf 9150503893848021368884) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 138002669142036) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029609626) (lf 1071946881334280214) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227961)) (node (node (lf 1252047979033059346) (lf 1116992771199991862) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 66524816023605) (lf 138002669322282) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108016365787996386) (lf 999900283486535718) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 85771236130844)) (node (node (lf 158336117121052) (lf 9150620998433449492552) (lf 158336117121052) (lf 158336117121052)) (node (lf 14161584323) (lf 936831194992132104) (lf 14161584323) (lf 14161584323)) (lf 2007219) (lf 1026943869671735392)) (node (node (lf 8486322024707295297670) (lf 1053965466563592288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 6789122472035066576908) (lf 130305886822541) (lf 130305886822541)) (lf 3187075) (lf 1026906484464451612)))) (node (node (node (node (lf 1204359) (lf 864785694911365164) (lf 1204359) (lf 1204359)) (node (lf 828759099600830600) (lf 1103463281693196296) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698569923) (lf 8560117989505461846028) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 1302667) (lf 1053941276368257076) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 138002266538010) (lf 3959873587) (lf 3959873587)) (node (lf 122610177982622) (lf 8560027925209495666714) (lf 122610177982622) (lf 122610177982622)) (lf 3490133)) (node (node (lf 1319049) (lf 1117015860944044090) (lf 1319049) (lf 1319049)) (node (lf 16711688377) (lf 1103509464403476536) (lf 16711688377) (lf 16711688377)) (node (lf 15638257865) (lf 936856486444302384) (lf 15638257865) (lf 15638257865)) (lf 900819990092513334)) (node (node (lf 2617548835) (lf 8412724220483030745172) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 936842190108573704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8121147447) (lf 136348770959472))) (node (node (node (lf 2483134469) (lf 1026915280557473836) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981793255562) (lf 138003608567816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804653068439) (lf 7231844334202947633172) (lf 135804653068439) (lf 135804653068439)) (lf 3244321)) (node (node (lf 1543675923) (lf 9150449851752004452406) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1130507971080994852) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15772459235) (lf 6789149504627947126816) (lf 15772459235) (lf 15772459235)) (lf 3424615)) (node (node (lf 1286173) (lf 1008911877164236864) (lf 1286173) (lf 1286173)) (node (lf 69823350956091) (lf 16443375818) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224435015574619766954) (lf 1071984267817189444) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 900825487919087680)) (node (node (lf 55528894341157) (lf 8486511197877514797142) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 1044949471886901256) (lf 57729259970569) (lf 57729259970569)) (lf 1693419988264484920) (lf 7379517370382741323804))) (node (node (node (lf 1368199) (lf 819754096684089396) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 134704134193164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 2040033) (lf 122059750539284) (lf 2040033) (lf 2040033)) (lf 3211569)) (node (node (lf 10537312403) (lf 963870384271835190) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 138002669289510) (lf 105015642742935) (lf 105015642742935)) (node (lf 128108474179749) (lf 936849888569131044) (lf 128108474179749) (lf 128108474179749)) (lf 3539321)) (node (node (lf 10805829783) (lf 9150539933640156676168) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421873) (lf 5903588682303826657288) (lf 106115691421873) (lf 106115691421873)) (lf 202317723664432) (lf 1117004867103031372)) (node (node (lf 8412526040113556504708) (lf 1117012562409291866) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 5682272791614206427148) (lf 1679437) (lf 1679437)) (lf 210015244697662) (lf 7896161312436369653788))) (node (node (node (lf 1207006483456303108) (lf 8265105214304626065460) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1450033) (lf 1103472078725873686) (lf 1450033) (lf 1450033)) (node (lf 14832853205) (lf 6789194535126662774806) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 7896026205551422750854) (lf 1026926274868150330) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405189058732695604) (lf 138004682588202) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1108016365787996326) (lf 122059750686758) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 963864887586111532)) (node (node (lf 10805829789) (lf 1117002667207360584) (lf 10805829789) (lf 10805829789)) (node (lf 1017928978064244931) (lf 7010456377123196321800) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 2023603) (lf 123154631360608)) (node (node (lf 15637733541) (lf 8634112179761805312100) (lf 15637733541) (lf 15637733541)) (node (lf 123709085556937) (lf 8560009903114404757516) (lf 123709085556937) (lf 123709085556937)) (lf 3260675) (lf 1035913684658733084)))) (node (node (node (node (lf 1335435) (lf 8265096202707324796972) (lf 1335435) (lf 1335435)) (node (lf 1044936280432230536) (lf 1103469878763061256) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 186922681647124) (lf 1044949472155336716) (lf 186922681647124) (lf 186922681647124)) (lf 3162391)) (node (node (lf 1433759) (lf 1116991672091082804) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 1130494776672829472) (lf 12282388643) (lf 12282388643)) (node (lf 15101321377) (lf 6494019610548032061466) (lf 15101321377) (lf 15101321377)) (lf 3391835)) (node (node (lf 1269787) (lf 136347898544186) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 138002266832958) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117020816129425608) (lf 8560145035292481929272) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1035927978913873974)) (node (node (lf 11208532131) (lf 1026937270790029396) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 936849886690082824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986798679) (lf 136348771008632))) (node (node (node (lf 4630814725) (lf 9150620983040286703660) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 138004682309640) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950551) (lf 6789149498030877360148) (lf 16711950551) (lf 16711950551)) (lf 3211559)) (node (node (lf 12013707411) (lf 8043681236124437119030) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 134705073913892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15504007331) (lf 8560118000500578123808) (lf 15504007331) (lf 15504007331)) (lf 3457387)) (node (node (lf 18143888187405) (lf 9150611986836148224064) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372719) (lf 16846274762) (lf 106115691372719) (lf 106115691372719)) (lf 15906726061) (lf 105562445316160)) (node (node (lf 10773348927599370608644) (lf 1008923972731666518) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15638077641) (lf 6051198665889813790732) (lf 15638077641) (lf 15638077641)) (lf 2056427) (lf 900805692213379100))) (node (node (node (lf 145140366778372) (lf 7896071253637961613364) (lf 145140366778372) (lf 145140366778372)) (node (lf 8707709974640019669132) (lf 1103464382010146836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 23220412498) (lf 6272586621870053474326) (lf 23220412498) (lf 23220412498)) (lf 3375413)) (node (node (lf 12147925125) (lf 1026920778115612726) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 138004682555430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003074083391570215076) (lf 999892586905026598) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359103)) (node (node (lf 12819095707) (lf 1008916275210747976) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118384) (lf 999876092217098248) (lf 869299194305118384) (lf 869299194305118384)) (lf 811091) (lf 116557561708628)) (node (node (lf 161635054829607) (lf 8634103170363527299168) (lf 161635054829607) (lf 161635054829607)) (node (lf 114912724082829) (lf 999881590043754508) (lf 114912724082829) (lf 114912724082829)) (lf 1040449) (lf 8265105201110486532124))) (node (node (node (lf 112710479093893) (lf 963869284760207412) (lf 112710479093893) (lf 112710479093893)) (node (lf 167133284016172) (lf 1103489670912180246) (lf 167133284016172) (lf 167133284016172)) (node (lf 15101305037) (lf 999903580947726358) (lf 15101305037) (lf 15101305037)) (lf 3244351)) (node (node (lf 1237141) (lf 1008916274136809530) (lf 1237141) (lf 1237141)) (node (lf 12953526455) (lf 134704134488112) (lf 12953526455) (lf 12953526455)) (node (lf 66527500755045) (lf 7231952432688632627242) (lf 66527500755045) (lf 66527500755045)) (lf 1053936880133685292)) (node (node (lf 123708011454623) (lf 8486511192379956658252) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505183301) (lf 1071941382836535304) (lf 55530505183301) (lf 55530505183301)) (lf 1859795) (lf 123154631475296)) (node (node (lf 12416508041) (lf 1117018059967430756) (lf 12416508041) (lf 12416508041)) (node (lf 114912656949392) (lf 7231862344203410636812) (lf 114912656949392) (lf 114912656949392)) (lf 3482023) (lf 1116978477951549468))))) (node (node (node (node (node (lf 286739) (lf 8412535047308448284716) (lf 286739) (lf 286739)) (node (lf 15637815461) (lf 126452293828710) (lf 15637815461) (lf 15637815461)) (node (lf 6107603027) (lf 7010528436916257636364) (lf 6107603027) (lf 6107603027)) (lf 3260681)) (node (node (lf 7527046280383705464964) (lf 1008905281033994292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 134706147541014) (lf 12953460909) (lf 12953460909)) (node (lf 123710025195735) (lf 1044949472826425366) (lf 123710025195735) (lf 123710025195735)) (lf 3342663)) (node (node (lf 1237129) (lf 116556688949306) (lf 1237129) (lf 1237129)) (node (lf 12953526453) (lf 1130507972423172152) (lf 12953526453) (lf 12953526453)) (node (lf 66528037642341) (lf 1071961176327831594) (lf 66528037642341) (lf 66528037642341)) (lf 98965375107124)) (node (node (lf 123705863938193) (lf 1117004866230616140) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713432342723) (lf 7231862342004387381256) (lf 112713432342723) (lf 112713432342723)) (lf 2007269) (lf 126453166243942))) (node (node (node (lf 7158066364012550996100) (lf 9150548925446248644652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966025822242) (lf 1130504670667014152) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14295802005) (lf 7010456383720266088468) (lf 14295802005) (lf 14295802005)) (lf 3162395)) (node (node (lf 14026940557) (lf 7527136373262611120182) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 138003608764448) (lf 31339638464533) (lf 31339638464533)) (node (lf 1859683) (lf 7010591495007622332442) (lf 1859683) (lf 1859683)) (lf 3309923)) (node (node (lf 1270064576834265106) (lf 954868681635692608) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12953559197) (lf 138004682752062) (lf 12953559197) (lf 12953559197)) (node (lf 131407411962059) (lf 1044946176573243448) (lf 131407411962059) (lf 131407411962059)) (lf 100064887291958)) (node (node (lf 12013887651) (lf 1117009263874408532) (lf 12013887651) (lf 12013887651)) (node (lf 843849) (lf 909834885995724808) (lf 843849) (lf 843849)) (lf 16712130743) (lf 8264916049926136627228))) (node (node (node (lf 11074117765) (lf 7527091336166825705524) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1130494775330652172) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101239497) (lf 7010591491709087449108) (lf 15101239497) (lf 15101239497)) (lf 3162411)) (node (node (lf 12013756563) (lf 918834387998048310) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1130500274633703462) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731139018789) (lf 1071984265401270304) (lf 57731139018789) (lf 57731139018789)) (lf 3359091)) (node (node (lf 6936696433977169445004) (lf 1116998268758130752) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105565935485086) (lf 134705745477736) (lf 105565935485086) (lf 105565935485086)) (lf 131407411994799) (lf 1008916277022687304)) (node (node (lf 12148121765) (lf 1117010363386036310) (lf 12148121765) (lf 12148121765)) (node (lf 129207314784459) (lf 7010429357724455305228) (lf 129207314784459) (lf 129207314784459)) (lf 2007277) (lf 9150449837458353291292))) (node (node (node (lf 1155211) (lf 864790092957876276) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 1130507970007253012) (lf 16040468655) (lf 16040468655)) (node (lf 120410684874907) (lf 999887088273063958) (lf 120410684874907) (lf 120410684874907)) (lf 3522869)) (node (node (lf 152837887811602) (lf 1035927978309894198) (lf 152837887811602) (lf 152837887811602)) (node (lf 35737953558581) (lf 1130511270018580522) (lf 35737953558581) (lf 35737953558581)) (node (lf 131407277777063) (lf 7231952430489609371686) (lf 131407277777063) (lf 131407277777063)) (lf 1008892087766876188)) (node (node (lf 8191210140627843104918) (lf 9150611991234194735176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 5903633718300100444168) (lf 1597507) (lf 1597507)) (lf 2056437) (lf 117656804900950)) (node (node (lf 15503646887) (lf 1035951068054077536) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301325) (lf 7231817308207136849932) (lf 121510062301325) (lf 121510062301325)) (lf 925761) (lf 1008892085954936860)))) (node (node (node (node (lf 1204357) (lf 94566456180780) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 1117021358905032810) (lf 12416589961) (lf 12416589961)) (node (lf 14295916691) (lf 7010591487311040937996) (lf 14295916691) (lf 14295916691)) (lf 3244301)) (node (node (lf 1187975) (lf 1026919679543509044) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1130496975293464602) (lf 1466419) (lf 1466419)) (node (lf 1008928926708973726) (lf 7010483408616565243930) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391829)) (node (node (lf 1319061) (lf 1026943867054456890) (lf 1319061) (lf 1319061)) (node (lf 16711622837) (lf 138002669436984) (lf 16711622837) (lf 16711622837)) (node (lf 136904835916005) (lf 999900284157624368) (lf 136904835916005) (lf 136904835916005)) (lf 98965375664180)) (node (node (lf 123708011454609) (lf 963886876946251860) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377215173) (lf 909818393321062408) (lf 125908377215173) (lf 125908377215173)) (lf 8523817079) (lf 1117021359777448042))) (node (node (node (lf 2483101701) (lf 8634085127377715462188) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 138002266390536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14967038163) (lf 6125039689778361270292) (lf 14967038163) (lf 14967038163)) (lf 3293467)) (node (node (lf 14027202705) (lf 8412580088802280210486) (lf 14027202705) (lf 14027202705)) (node (lf 1387139475112755220) (lf 1130494776941264932) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 7181492323) (lf 6125057710773940551712) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 981871590655615114) (lf 963875880890449984) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 864795044384964764) (lf 1103509465208782916) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9224444023324234498250) (lf 1071984267011883064) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 9329049658)) (node (node (lf 29140078338083) (lf 981902374027870294) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047028805) (lf 122059347787784) (lf 7047028805) (lf 7047028805)) (lf 1117028512710705334) (lf 774704906270769180))) (node (node (node (lf 13221798021) (lf 8486322028001467220020) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1103486371706159116) (lf 97318390243469) (lf 97318390243469)) (node (lf 2040021) (lf 936856484565254164) (lf 2040021) (lf 2040021)) (lf 3375405)) (node (node (lf 46732801187861) (lf 8265105215404137693238) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 1103489671985922086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1603338648727093284) (lf 7010528450110397169700) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3408249)) (node (node (lf 8117414155484147122316) (lf 9150503904843137646664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356228129) (lf 5460866824533992112136) (lf 35738356228129) (lf 35738356228129)) (lf 16040902830) (lf 109960223506504)) (node (node (lf 15369281669) (lf 1008926170815397978) (lf 15369281669) (lf 15369281669)) (node (lf 1053962173263995018) (lf 999880490532110348) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1941693) (lf 9150485866255372320796))) (node (node (node (lf 1155085) (lf 954862084565925940) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 1103509461987557396) (lf 12819226791) (lf 12819226791)) (node (lf 9224362949183415074970) (lf 6789149499130388987926) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277113)) (node (node (lf 12282159251) (lf 100064014762038) (lf 12282159251) (lf 12282159251)) (node (lf 1405158271937331252) (lf 138003608846378) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076870068535266394278) (lf 999903582021468198) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 94567328596012)) (node (node (lf 1297089473536073756) (lf 1053952271484534856) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 15235326147) (lf 999881589775319048) (lf 15235326147) (lf 15235326147)) (lf 2056439) (lf 1035951068658057312)) (node (node (lf 11879637157) (lf 1117015860944175200) (lf 11879637157) (lf 11879637157)) (node (lf 8707854109071898132620) (lf 7010483400919983849484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3195139) (lf 9150611967044938924060)))) (node (node (node (node (lf 1335431) (lf 8265042159511796252716) (lf 1335431) (lf 1335431)) (node (lf 1044936280432230564) (lf 1130484879457419272) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14698569875) (lf 1071957875779633164) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 1433739) (lf 9150639001836842729524) (lf 1433739) (lf 1433739)) (node (lf 12282405043) (lf 138004682457114) (lf 12282405043) (lf 12282405043)) (node (lf 1843297) (lf 6272640667264605274138) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 1515681) (lf 125352782102586) (lf 1515681) (lf 1515681)) (node (lf 16711688377) (lf 134706147819576) (lf 16711688377) (lf 16711688377)) (node (lf 16712016101) (lf 909831590682017848) (lf 16712016101) (lf 16712016101)) (lf 963870384875814966)) (node (node (lf 2885984291) (lf 8634085149367948017748) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 1071950178929688584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8523800679) (lf 9060728944))) (node (node (node (lf 4630618117) (lf 9150611975841031946284) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1103509461182251016) (lf 1417261) (lf 1417261)) (node (lf 1108007568553951382) (lf 936836693355659284) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277089)) (node (node (lf 1812111379) (lf 864791192469504054) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 1103489671851704356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15369789635) (lf 7010591498306157215776) (lf 15369789635) (lf 15369789635)) (lf 3359083)) (node (node (lf 18143888236565) (lf 9150593972437638709312) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 16846029002) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224444022773874507946) (lf 15973728458) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1008911878707740736)) (node (node (lf 55528894275589) (lf 8634085150467459645526) (lf 55528894275589) (lf 55528894275589)) (node (lf 1477237857281671176) (lf 5534689831825006821388) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 16712130793) (lf 7896026204447548293148))) (node (node (node (lf 1122313) (lf 98963563167796) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 138003608600588) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2040009) (lf 1044949472692207636) (lf 2040009) (lf 2040009)) (lf 3244337)) (node (node (lf 12147925139) (lf 8486511180285328752694) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322663) (lf 134705073930278) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003074085041039229124) (lf 999900283352317988) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3187075)) (node (node (lf 12819112095) (lf 954873080621727816) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 6124949611188743929864) (lf 106115691389105) (lf 106115691389105)) (lf 974947) (lf 112159515197516)) (node (node (lf 1368103) (lf 119855224062042) (lf 1368103) (lf 1368103)) (node (lf 182524098150412) (lf 6051207673089068548108) (lf 182524098150412) (lf 182524098150412)) (lf 1040505) (lf 8486457122796149047324))) (node (node (node (lf 1207006484530044932) (lf 8412679166894570913844) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 62126769446957) (lf 1103473178237517846) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853197) (lf 936845489583030294) (lf 14832853197) (lf 14832853197)) (lf 3440955)) (node (node (lf 10805764245) (lf 105560632983610) (lf 10805764245) (lf 10805764245)) (node (lf 106115288719541) (lf 1103483075587145776) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108016365720846502) (lf 6789194546121779052586) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981879286095626284)) (node (node (lf 106113677910173) (lf 954875278705459276) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 909811796251197448) (lf 1613893) (lf 1613893)) (lf 2056419) (lf 1117015861950873696)) (node (node (lf 12416589991) (lf 1035953266137808996) (lf 12416589991) (lf 12416589991)) (node (lf 123709085556881) (lf 6125057699778824273932) (lf 123709085556881) (lf 123709085556881)) (lf 3285391) (lf 1053928083168247836)))) (node (node (node (node (lf 1597579) (lf 9150539918246993887276) (lf 1597579) (lf 1597579)) (node (lf 1044936280432214152) (lf 1103472077786349576) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1531270608053633044) (lf 936831195797438484) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211543)) (node (node (lf 783713206245867654) (lf 1026920777309962294) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 12282388627) (lf 1130496975696117792) (lf 12282388627) (lf 12282388627)) (node (lf 123710025113761) (lf 6789167515727921758234) (lf 123710025113761) (lf 123710025113761)) (lf 3440987)) (node (node (lf 50031738724379) (lf 900825486107148352) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 138002669486142) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1925227) (lf 936856486981173304) (lf 1925227) (lf 1925227)) (lf 1035927979182309430)) (node (node (lf 11476967587) (lf 9150611997831264501844) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 999900281473269768) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7986798647) (lf 6715389547731715719196))) (node (node (node (lf 9463472261) (lf 1116987273641852972) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 1103463281961631756) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843415) (lf 936839991890591764) (lf 1843415) (lf 1843415)) (lf 3227943)) (node (node (lf 14161191059) (lf 8265042165009354391606) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1103509463061299236) (lf 1499191) (lf 1499191)) (node (lf 15772442819) (lf 1071957877121810464) (lf 15772442819) (lf 15772442819)) (lf 3285391)) (node (node (lf 103914386186389) (lf 1026926276613275712) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372703) (lf 16846143696) (lf 106115691372703) (lf 106115691372703)) (lf 15906676941) (lf 1116998270033264704)) (node (node (lf 11611185315) (lf 1026938371241181270) (lf 11611185315) (lf 11611185315)) (node (lf 14027399305) (lf 6124985642184786214924) (lf 14027399305) (lf 14027399305)) (lf 2056411) (lf 85769423634460))) (node (node (node (lf 17717329929) (lf 8265006135112823734324) (lf 17717329929) (lf 17717329929)) (node (lf 8707709976289488437388) (lf 1103473178103300116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 190221619183642) (lf 6789095455934860443670) (lf 190221619183642) (lf 190221619183642)) (lf 3391797)) (node (node (lf 7822230220957683957892) (lf 9150611981338590085174) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 1130500274902138922) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003074085041038983332) (lf 1071950180942954534) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3383707)) (node (node (lf 14966579355) (lf 9150593976835685220424) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118368) (lf 5682263782215928414216) (lf 869299194305118368) (lf 869299194305118368)) (lf 811059) (lf 1008923973335646294)) (node (node (lf 12282290339) (lf 1026943867859796064) (lf 12282290339) (lf 12282290339)) (node (lf 112713566560397) (lf 6051225687487578062860) (lf 112713566560397) (lf 112713566560397)) (lf 991345) (lf 8412679153700431380508))) (node (node (node (lf 112711552835717) (lf 981883682330198068) (lf 112711552835717) (lf 112711552835717)) (node (lf 167133284139057) (lf 138002266505238) (lf 167133284139057) (lf 167133284139057)) (node (lf 15101304989) (lf 936856484699471894) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 10805764233) (lf 109959619084346) (lf 10805764233) (lf 10805764233)) (node (lf 136902151184567) (lf 138003608895536) (lf 136902151184567) (lf 136902151184567)) (node (lf 57731273498697) (lf 936849888971784234) (lf 57731273498697) (lf 57731273498697)) (lf 1116987274648551468)) (node (node (lf 10805813393) (lf 1008918474234003532) (lf 10805813393) (lf 10805813393)) (node (lf 55531042054213) (lf 6125039683181291503624) (lf 55531042054213) (lf 55531042054213)) (lf 1859763) (lf 1035953267949748324)) (node (node (lf 15637880999) (lf 125352782200932) (lf 15637880999) (lf 15637880999)) (node (lf 123159329734800) (lf 936838891842076684) (lf 123159329734800) (lf 123159329734800)) (lf 3514795) (lf 810742498443296812))))))
set_option maxRecDepth 524288 in
private def p21310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17cc31d860503b20b146cd8a889b4f00b402c4d9b81ee01640168a72874f0b3408a8aaa859b36ac1378add059a369c51e42cd958203b41268af51b5609bc56e8199059a0d0c1a683a6859b2b04076824f160a093457a8199046e0afc0ec8d9b0c762a242f682cd0ca62c641a982789b4f2b04076824d15ea06641278b0502d208dc1048b191b4e0d4c15f82791ac207626d6c6d70c7536ae0b48ac101da093c2e2834b068e0bec1b24da98db218a2560c0ed158209946d48d93068d36a60768287158317142e085bd0dc7096c12f806b04d61b8a0d8c0ed0b8a17042de808d0122024c1a382890362096c12f86e3833e08d20d8c0a7168903b60d88af501da1b8c3748b050476296c05180ed03622bd437186e9160a08ec52d806704722b040238da9010d1a1636b86849b532c1411d8a5b1b3b2cf46c8c3dd16891ba60ab826506b60d1a371cd93155636742e286e3026a36ac6d48365152e0d1c0498d908dc706c457a8d9d1b4e36b416a8add03320afc55586e301260d1c1a68dae8dc706c457a80ed0dc636746d38dad05aa2b740cc82bf1556363458c8db1013e099458246e38b8a170c2de806700d2053437482230dc536c61a98daf83b205ac31d86d70c6136b66ce8da7057e2aac2e2857b0ade2a24170826f068e0d341b2822d01ca18742f6863102d636ae09a8da9152e364409c80a514b536a62df812f80d204ba6c8cd910272019c52d4da78b8a0d0c6d0c34b04ca0d926c6c57b0ade014c02a82e11b1936760d88af51b3a36946d08b0506ae0d0c15f82cb15ba0664101820f03b22b0451e863b005e17b430080589b4b055c1ac83469b4306c457a80ed04722b0411d8a5b008e019c6ce85bf1556082451e8da1026a020c0488d8b025e0afc16682cb152e2a2456e8da3817236260cc8d889b43364c1a5834705960d3456e8199074d367e0ae8d849b3b03b40d88af50126025c137826515ba2c140cc823904762b0452d8047010604d46ce8343069a0d6455583a7041228f21d3c16b0c6218d42f685f30c7618140ed83a700bd36760d88af501da09945828239158209bc56e8199057e0b345448209147a366e0ec863b0bda18046c4800100b1362607281d90c47188c35f8640906b039440ac0590e07187432cc6d70c01185e0b580d10c6617c636c861681db06c457a85bf01da1c146c98703069a17c404982650cb22c12381c1b115ea03b46c983430e0620540798828902b16fc215849516951c0e0d88af501da364c1a3826f102a0d0c2bd856f05c20c0c2f188428d871b7c36345f183622bd407687050e0617c414585f79b26027a2f8cd93168a17142df834b05f617dc1b241b18b7a05be0358d9a81db06c41a680ed1b2616fc5a5816f069a014c1a582bf05aa2b740cc81d90c7617b432985f104f22c122f8c28b06b6027c55585c50b86019c0348a5b029a2a5c09c86e084f70f741e741b181da364c1a18347057e0b54132826b15ba2c1457a819903b218ec2f686530bba176413d40ed9b2616fc5448b4b03620d1c135849515ea10ac076822d816602e46c441b19696364c2df834d036205be049809704ca2c140b78aab1aaa2d120d8c34d1512364c36188350b7e16f42bd856f06960afc17d8b1905c2077c1168af51b3a2a5c05c80e503620d9c59e82f180da0f4a0d8c61f0be217bc30e85ed0c1602e40d880290012065c560804b008e29cc52d813b00e506c61a6861d0c3e17b42f8866b0bde36840ea82f11b3e2b040d880089b430d3415182ee9b3f075417881b715810bc62eb82f09b3b2c642e285bf0af6159c0348133001e02cc05d8a73056e07540728ac10c3a0a9c2f6866b05dd03b61a18347057e09bc0768add0c4a06640ec85fb0c851ae636d86b89b3316fc6cc4d9b84d608c26cbc0691b3136560cc81d88d871b0c1a18d8b1b2a025c04e82651b2e2c126ccc0c10265365e1a685bf0cb305bc5558b450bef35545a5416f8b7e09e432c85f70c6e2d2c248849702de04d46c8812f152d3656361834b1b2705945a54d91826a04dc09c8a7314b6363e02280829b1b026404d834a9b170244049834a8d87361c2b785670a2e0c0c2dd45fd8bfa1b0a6c3cd87068b175c1a24d899b0a2a5a6c3c8430bb220fa6c2c5bf1b0701a409943458bbe21021a1c345013a0d0a6becd7d0ce501e6193848500f1360607982e08cbf1b6c32f4d7f8b160a5c15b46698dbe19a26bec6df0cb935ee203841c8d231b443484d79815a0d926bbc31f1aeb1a84352867a9ae71a3434dc6df0d351a6636f869890730aac2ffc6650bfe1a5420e48359072176441a4185830a160a330c6d10cc135c62d0842c9adf102422f443d887a12520c2c0210046130a03cc18500f205326a6c5770ad235326b6c3270ba535ae135822a9ad3101420d4d67801e008c1cb4d6580d6067c135822e8497067c125822a9ac7162c18383230569358631d86d70ca5357e19285d283471afc31141a18342068c2c14d5d88fa0fba6adc159091d356623e83f2893f127c2004d5784ce153a6a9c06d06d6354a6aac159093e12426a9c3d907953546242832d0ba5353e2bc856b1a9b0c9c6a5c4850ba535260d2822a8d571b6c3554d4788fa174a6a2c5810ae60c040f382e08dbb1b7c36e412d819204b26a1c40d081e009a6a0c29506660c7269fc1a504d207b269ec40908b9) (ReplayFast.packedGroup 6 0x10fc2484a6d84922a5a530c2c701c929462f2827e949317944eb47bd9b8e05c21e7c06d079d19f605c80e68493092452887bd0b7e059c24882490b7a1b6c6eb461d85aa0d2a19dc5bf0b7a0bc2124c7bd0cfa0cec18d85bd0492298403685bf0b7a0f4c1b5836702ce124424d8ad51656066401883b100ba180436b85eb0c7600246ca80b701720b045368a8301f62c3a124c06d0b7e16f43de83d306d6059c24883cf023a17142e18b331b2218745a283b11aaa0fd4555814d049119f63de85bf02ce19f424847c38b7a298233ec49b166d0cee3de85bf0b7a19f403683cf07a60f54012836b0f861a1c11982371666187419d80311b9a01da3e1c06d0b7e16f41e9836b02ce12441e78331023a17142e18ae707622bd4576827b1b4a35541fa8a49029a099c54f836102722b7c1a887c28cfb19f459e4a9d83b6000c02c4a8989361242530c2710a9919f633e8ae88f7b1ef45a54a5b869a05aa52bc2bf069529460768b2686770cec5994a47805601da3dec5bf0b7a1ef459c806d0d0e0f4c577836b165a00c41d88b3f04f6295c6d2826704e22bfc56c823b03320894325c05d1b32192a3e0c27f1ac236523dec7bd1b562c823dec31b15de1a1c59c46db84e61532343c06b0b7a09b411a80250b7e0f4a33ec5bd0c5b09b42a646218946100230eca5b04f62d12002c00500b51816017805a867700c41d8805a82cf0cec0b386db0c5a2cf454b8af501da2d2c5a2827b164e05640b18a5b06362aac54481390c39092609c87bc82cf02742de854d1696058c0b3809d0b7a1a1a0b3c24906ae059c070809d0c421812314c09d0a9918860ac8165154118165908b05154d0d5e16386248493059c54e815915b1059e0b3816504922b6219dc09d1b49092631282bf068617140b482491b1a0d92124c625058a0afc0b283571625059e30286250c0a05a4070862d02ce1f0404e8a8b159a02e46e58a511b9218845238135026e1b2c530867d1b1e0924561831b067518163e086050c51092611b8249049a2b1c5578ab5805e09e402c8a679b32195a528c62d15161f0404e80950b7a04e40b5861d0c6e0c6c35f8ac30c2208c411b802b00e518a604e85bd0a9a2b7230ec0b90c52048a302c1690c5a171416282c715222c1c05c861d026a2b240b583610c6a1b2c302862101ce29441d2805a94a300bc1018ab48c3b0b1c30e47c1869a375415f83430f820b1c564861d94ce2c7c30e862d152202e404a85bf0b7a294402d86010dae17ac0048367163929460488095005200ac0188a511bb62c6a533c09d012a16f40c9819915c518761d68b1f0c3a0ec458d461d8c5a2a4405c816901c2059c0488dd901ce187436b860b0c62299c0b6849707f60f541f28d9d14a1299e0488095026e04e45338a51008a376e1f280849bb316fc215849b09192b2631682bf06860b1c54880b902d203840b385bf026a2b240b686350d961884073842b091a375e24d8b1e959317142e181690c5a053415f8343058e2a4405c80e102ce02442df8497091a10ac073861d0dae180402f83ad07622c6c58f83e507f518a62df862b0c521b2c36c86210c66039c0b6842b092e12323e0c34d1baa0afc1a181690c5a17142e18acd05860ccc19b8ac90f82044c0a547c18c5a2a2c3e08137022629826eac62515b2059456683511baa2b1a41ac5e902d918b60af809d0b7a15345a546258c4a1a8c32181d9000e000c41a46258c12189431646878a9a2a22326c6a30c9919fe33f86868493019c2de8249046137562de8add1ba7099c2a646db80d61b6a6e8cd9b02d5373e2eb89fe9b9b36643074dcb817203926e2c31b04491b6e2de8dc48ceb1b6c33a4dc982d603946e3c5f30c69184e32686a30c2529ce03380a5049e29ca6e2c1a504d208d26e1c6a30bf10d5e1ab83428d3b1b6c34e468f8db61a3a6e0c293055536fe149831e95c708d45714a3d833228f46ca4dbd8cb213842a44dbb83020d926dcc5df141936de14982a89b6b04cc0118b1d87a62c726d9c3b500620172329c15b0ca536c614a8339063d050e05181428f5302843d44d9f8176367a6c7c091012a363a6d7c0ed1b5709cc6d2c5bd0a99191e36b86469b3b00ac03a463f8d9618fa6cdc6351b331b2c30246738dbe19ca6c6c3131b19364e0ca81da9b1b0c041a14b058af615bc0ab8da505c20d2a306c6d90c192b06300805e8d87158c36186a894e7011c0414a3d844e18f4324c6d90c911ec60c483648f53019c01f80828cb71ea43d881b50fd519660cc81da84f7019c2df85bd04f5195601580588ca701a46cc462d80b2000407245fb80e609e430686d90ca917de036809e8be71b2c31045ed8bf6196a0a1c0670286363a1d3c2a705de039433583598dae1872166c6bf0c5906c60178058821b358413c40ed9582019c0d880ed160a09946c9834706ae363404f40ed821a03b42e285c104ea095c13585bd1582019c11a8017036217da086cd931582043409a80470362019c6ce8084845b196431d410d95820d6415f80ed049a2bd408685ed0c3a18ec6ca8add05aa2a2411680e4821b0d6456080ed049e2c141d38a3d059a2aac11b857b0ade180432980591b3609e4016834d14e60d1c086826f05c10d6656080ed049e2c141d38a3d059a2aac1268af5046e0d0c1a5834d06b209bc58c8add033209e432986570bda)) (q (ReplayFast.packedGroup 6 0x3ee18b80fb0dd5311e3ba801b012a03d422281018e7e17743ce40fb820203ec61346af8eea389400d809501ea1114623467984460c8429186af0cf12cae5958778988f1c8c19c879c98671a9c264476b86721d0a38cc76b06721c62607c06700d2303a613c06700d22fbe5f78c268eeb006c04a80f5087e17842ef877497df311c619813b17dd309e6138c8e8ce319c43044ddd8b163772356c6ad0c6938ce20083ee9c6337345234e2f864e38b60c0835e9c57019c03480fd0206051a712c01b012a03d42228731087e3892714c5d106c9389e2ef872e9c4b17843964c27984e04f45f24c47826e04e45e34c0f994e303c09d8c46996f303c09c8cb69c4701240434e21834e06a42c14e1f9bde0cb40424e1d815e0ffa70dc1950bd538660ab809e848f09841238e17833e08aa70ac1571c1125ae285850712d52596280850509fa2592709c5df0bae25ca708ce0f1c2217642ee89469c2328442f3894a9c1f177c2eb85e31291383625584cc9c1702b40518bcc8c2708ec03986130449382613283409c0f01ac135809e9c0b02d405c8bb8844f065c11c82269c07056c06080f49c030a5c19582b69bff02940434d078446341a6fec485010205426fdc26506950c4618882b69bf312a42654df7880a10726fac41108d537ce05d812a9be3029c1ff439f8abe13321cac39500260e7a6f7c0a7010d37b602483df06d60e5a6f5c57109b137a633382a89bcf15fc26e4de58d1e1aac264855d0835378e18482bc9bc303cc2d684369bbf0c8c0e682bc9bbb0c8c2e94ddb852e0ae26ecc39109b9375e6be8dc09bab16b407982de9ba306241af44b98972009a34fc69f0d2210720c3c4b9096e009a0bcc18702f2027a6e4c6510cf1371e25a84d89b870a4c1904dbd833e08ba6dac28706b936ae18a85ba80f3121403c8327013e019c0a64da588ee11ba576c16b15da01ca6d1c049010936760ac80ad013d182e0198d9b0d0e0d643054d9b827a01ca6c8c4bb0a5d363623f81509b1300fc0424d8584ce152a6b5c15b018204aa6b0c4bb0a99355616180e49a9301cc576816c9a7f031c0954b4b86a22a9a5a2c41108e6121c2344b3f886603d2571c53915c52a862608aa0967b120c2e94b1b858e2c6a59cc3bf08012cde0ca81b1045a0762599c29705692cb609c816a965717943ca4b2780a6058404f4b2180b6373403a4b1f84ce0a3258ec53b0a692c6e05a8d8896270994052824f05192c1e18d8122960b09940b283d2955705945554aff8a9e153425d853495eb05840298aaa95df05b403a8aed8c1a18ca574c36f07352b9e1628dca95c712d429a4adf80e6034430c860e95bb188c0ee4a518c0e182431b85ed14a205c256ccd9b02d9096612c8d9495ab0a4c18e4ad18bd205aa566c83502d52b262c285d28dbf09cc2a746d9893610022fac0ed0be91b5e11b80868da306840ea42598c8219bc177425584b2173c12a4251808e028c1288145828a020a365c27306911b2626a839a8d8f01cc362c6ad0c1d1afe09b802d154d1af605383e5010d0dbe1b7836d0b05094e023825307da021a35bc0590e06372a35ac3ed0ba51ab66cc80588bf700ac55342e3806a08fc2fd42db85b615d417146a58da21ad2340c6d10d5919b6365866c8c331b2c30c45eb8dae17aa333c6810ccd1a8635286a08d2b1a9434a46af8d8a1af2345c6c50d151a2636286888d4f1b1435745f98dbe17e2351c6df0d6d12c635184b08ce31a8c338466f8d7e19ba31bc6bf0c6d17be36c85ee8d071b6434146398db218e22b1c6c90ac517e6363856289631a9c25840098bf200222fac5f5001117be2f780088bd717ac0044ac780d635aa125c06b0495127e056849e879701b41e5408b80ce022a043c067010d13662c384d88573162c15c42bb8b160aea1e6c06d07990f4603683d08a6316f429841ed80aa07b211ac06b046908ae035822a845f01ac117423180d608c2561c06b1a9108ce035823288d716fc23545358b7a14d2236c5bf08d911be2df846e88d316fc23440f580a603d2042c0670109020e03380828113019c04444d78b0e135a26fc58709bd136e2c384da89bb161c26e44298b1210a2299c5bd0a6514de2de85368a5f16f429742b78b160ada15ec58b05790ad62c582b48b7716142dd412d80d204b2095c069025504c6034813088e316fc2384aaf80aa34fa51ac05d1469289e02e8a269437017450d4a1780ba285a51cc05d14712aae139809e954f374402c4aa1897e009a54fc53b0ba52a5633186518d8a19420a4c53f0ba5051e0a485d1028d2a4e1948a918a86095a547c35104f12a2e1638dca950717940b84a7f8922124c208846e94db02b41fe4a2f858a18924ebc2c51b45189e36b8626821b3654111810c8f8708fc01a80728c8707640048dc30c851a1e05a80e4874f02d41d3465381de032a31dcb3d0b7a18a42df8a831671186e2ef89d687a702bc04f4249832a07620b3c285013d04ce02e8a2e81db1afc30d405d80ba03b46d5805d8492059c2df85bd00ba2a440348db480bb194c02e87c30b7a16fc0368167026629b202ec6530b7a16fc036816700ba04ce099802307a5017653685bd0492059c343833b00460dac6c28a9315162a3c01883b100ba180436b863b1b79194e59e87c3152a194c568835714fd2a5e1638d94952b092454a4a83892a) (q (ReplayFast.packedGroup 6 0x126c5b1475f80a21d7c5b240eb875a023c028849701d61dec2008b628ef7125c3bd4b5f875e2ea25aac20b17151dee07583ad011e100427a47098966136237fc58b181113d6028811317390a862ed879a81d703ac08982a081d70eb404780eb0766100462b44f189ea15c427840eb85420eb400c800b076228d430e8c4f01d6109437f83990e12082c61d47098ef616e43658b550bc20c1c3844b558a86357a365c055187e014c60f80990c4a0d5c15f8c4d0d96316237fc055187e16e4262839109aa30ec01781950dfe08dc0dc8a678c72180c02c46ff811e002c0438bcd0dfe08fc1088c448dff178437f40eb875a0ec430e8c4f00aa30fc0298c1f0b720064005801708b20e6c364842b098a30ec01781b1032a180430183590c72084407581b9188a0b1c11b8239189a2b1c6214a358032002c2c48587073629a2150c3ad011e0a842008c4885430a841d685b908b2109c218c3ad0c3a10be1d88d1e85430eb43bd805500a6006400a800b002e10ac21d83b107661e2c5868d2919d631ec68f8d2b086210bc1cd86c9098a134466a8583005e06c40ca86010c060d6431c80eb03760afc15182a08d93006400586c88f170eb430e413f813204fa362c02b0d8a01d23c1c54301020fca3bdc09900a216fc2488a348e131bfc38481b50f051dbe3b78b61169e04e45af476f8ede2d5409d8b728edf04f409b8b528ecf06d42674303860630c23afc0990925134e00c800b09a60e6a3a2c5a705fe16ea3a0c5410ba51cde3968df88c9b299c13e462f89e6358427a45b98e6e16e42d8809b0132023c02a805300a200640058457089e1114249862f080234a45d9864d05b6145c1cd83471a620d3401883b105e619c402d47378e8a0c5c39b877b0bd21d0239bc5db0bba1cda3a2c4450b76168c3af874507521dba3a2c4570e891d7e3b385db0ebd1dbe3c585db0edd1d163a785db0e8930c62d385ba98330cb46fe4c098656352a601c4790ba52f963578dc08e3b03ec6e047178a8207446f382b48e2b12cc279464d8e2a1c5c1d485130e3918be02a80530c3a33d469482c51909187604784008a5b14ac29684ec8c2711e40a8400384de1872000c31b0476000c0918001000e184a001c62f059a19343088dc5000601ca5ecc0b51aa92f561b98582968b0134213839c827f04fc6f94a8d831e0fdc252417982f21dc241cc37f0ef312ac26445598ab2156c41c477188fe12923b6c37d0a1613223b0c1571c0d1d66024808a8eab2e341d88ce68ea717943bc472d9bd21aca370c06700d615040e8825c84ab019c0358287038e09521aac3550dc2389c398471b98ea33841638d0a8dc30d5422a872d0bca1cba1aac6e108aa0d5238cc09700da01ac2b885a318610d5637087750e3638ec1898b4501ee025c04a806b0e021bac38c847d06aa1da407c8e2506961e742a68d070f1d0d56380879508fa1dd43758295012e01ac00e8069023e1d4c3c78223193e317416282c3192e32840f683551946139c652435580d601a41118a8d0aa6327433c83550956174c29f87848ea711f4380806d00ce0034035801d00d22b8c29d8e250f0a357429a858907ea12ec2e9874d0f12147419184ff0e1607540da8c948e3303dc04b809500da019c03580690eaa01c438c82230f1e2b8c3a98769023e2f8c5ea82c306962f923a9c7850eaa025c04a8067003e003407c875b073a0d2c3ce83830672306238cc0f7012e0254033806b180a2f64161834b180d1b8671d86e116551bde19182b48dc3111437087610bca1d92370c6e10ddb0c9c1898097012a0d2c71646e78b4616ea370c42b0e360c4c07b8097012a007403486e7091e1b842d181ed06961bdc3a383390e32047c37647479a3631f41628cee8dc3113c37046f79956318c1628c9a8dc303dc189871b0dce1b842dd86f70856025424780f700ce01ac37c87530e8e337411d823d19c6081c665475380d631cc11d823d18f2081c635474780d60b14680823b047a343c1038cd68df3304c5ee82c518051bde04b801d0a2607b2370c42b012a123c14a80690dc21bcc37b811f080e32ac22f8c63058635da373cb45012a01b403486e714fe11b2373c31308561c8407c871b0b420a54033801f001a01ac2e684771c7e0e5c71e87470df21b9c3ac875306f601c4202876d1812088c3b84e3d862610ac3908e3f0bca38f271fc51b0b7538f61d2874a8e43025403680690ae6124c238471b9c7a1c6c2f287209c7b38ec22a87229c77175c2ef87989c7306341b24e2580da01ac5718067003e003429d8e249a0f0ce4683476d80da01ac57185350eda129c1c185638ac638de34a841a9c6b1a542b14e2b890a0fba618c54f0a6d30966188c2502722f12712c3f107de0fd41cd4cb78996329e3538662991f072412a4c4785220aaa3bac32700ce01a43ba4c27985a04e45de4c0f84ea0cc41b04b758956132a5a2c06d0c751e062ef87808eeb11fc0c4814c81f301b4034847501f11abe33286951bed03ee333869681f3102c23740f7988e025c04a8e251c561dd4357834b069a006c04a80f500ce01ac03480fb088a1bac3918295181e2d146508be5063e19dc3308c27019a03dc07c836316ea00ac02c82870c0e1c04337823d055a0bd2613c103184d2d1600d809501ea01b408f8769168a2caa607c06700d2303c65380f7196d) (ReplayFast.packedGroup 6 0x24d24a4c9490bca24e25eec0cf1bed2f6e1bf8d6883a70e4c0e984dc8f2f1fe406789a68f271e4c2ec85d714151e4e6dc8a0e884b10943cb85d70f252eae2eb85df11352e9e5c085d90bbe22725cfc9e10bb2277a499c5e312652e264f885dd126927b64f685d913d12e162eb892884d3069413482349703226c2eb889880170ba40054b6b8bae1fa25b4c5d7110d2d862f287fa96bf175c433473789f61cda59fc163167d01de01a807696b30ecc5af496b89fa25aa09fc15f027d2d560198c128f0712143c14aef88fa3892390c5a50e41000e0b08002958713ec6fc4a7d860e377a523c5bf0262008c2de82f10c75286e135824a8dc30ca437049f984d22b0a4b6cd0907622e524b2c04703a9258e28d8daa902b06243b84145814605123cdc57f09e51e2e25a853909b11dee16280b501ca00b440a47738c0e016238bc58105c11b5e1b483aa8d93029c04446c784722a3a362c26d0a56152a35ac1650921187e02580de8c3b16742c98599141111ee28485030a1a27e2218c4fb0a12141c4b6439992ce25944b141db80561b1a0dcc0a11b110506205846a827f119424840eb86521c5a02ec53b097e0f142974019833a07b200bc0490105002e00b8431027e002c1d6808f0802014c08b8c648017050409f8053002e10c402e83ad03b600b400583d5003218745ed8c1f1825006600583ad003211ec1f3861e80330eb40478401075a0ec4075805300a2286c35a861e80170eb41d9802d00a6023c02a801900160fec30f8c71190e0e6426284d5042231a463b81950362180c30686390d9206e436b8bda874712140a841db80a2005c029813f0f162db20a0c13f002e0eb40478141076210045234141886204fc0298051002e01741d6808f02822da45b683fb07b22daa0a0c11700a600b41d9878b190e082c6348c6503621804301860d0d8a36b4029805518e206540ed83a30d922f6c0a08c61016e386a364c13d187d04fe00b805d0d9204fc3b940eb80a603ac53e413f8936128c0298c670762126c1d680530ef632040298051143604fc5ee477b805a125c09e8a168ee71b2424d805300a2005c5b746c980a6014400b8b6d075a005c30f80530862017400c800b005a0ecc643811718ca112c1cb86c907aa31a40d886030c1a304c5ed8ded19051b161088c768c3f014c52384a1876231fa24cc481085110de2b58565086d0e96203841a81a700cc577401780ba10c424c801701a60e92212c5df0bb21e6a1d2c051175a10941d681170d8a0f5402883a51701109631d83ad00a2109409f8b58884b01445d640d3802e1264218811700ba03341d6808f00a2006400584a10c3e0e5c1e58419084a034c5ad8087010a0cb40a584651765034e019845b016a2e0c09e80d30c2a189c0928bb308ca2de230fc017075a128424c8431022e01445c1801707be0f541d684a1093201445ad805d074b02d409e8b9f0c1a0e92250c3d90d89005e24c843100ba187c00b84a10f151b2e21b84588943045c250849709361b2c01d877b00a20f541ee8aef16b91b2e0288baa89430eb4028861d09362e1204dc4a10ba5005e24c8431022e017405a809b00aa014400b8b81171e2e9c1b4803b074a18342f78c09032a2e4c5c4822b046e09346cd8b588c3f1264365843116c2017405a83a500a22ea41b4803b0bde06545aa43a58c3e0e92365c05500a22e42362c08f0032002c36583fa827f03ac09f449980ba02d46d3860106b20e961d280e68863014421886c5173904fe24c808f00160f941fd8e1f027e174a23dc01900160fac61b443180ba00b402c860308621b14692805d00a631ec05a83ad0be218340168099003200540058c31072e30ec20c8c1101a611ec09a87729863026400a83d507be304403a813502761dce0958ca88d8b1b14618443187621dcc2184c3b811e00640058085072e04d461d4c3f847e01ca362c3ad0d8930ee20c80d2986f10941cb4c3180ba033402980510235050604c8015028204aa60fcdcd1b4d304e09e8074981306642f74b9f806601d223dc0330276034a09fc019001611ec09f4aef827a2bba5b2c57d08512d860288ad996be2ed23bdc3ad0ef5291e029805116d928d622580de942f2b6402c4077847e01da362c4a30c3917ae1ea8a4689eb06d415784d3994e133a24cc08f07c60ff209fc47d072d03ae00c800b0b12161c1cd405d81d6134c028805d027e126c0898b9e827f134c27a805d8762017407584d3075a0154029801900161b1424d84990226112c68f839b142e161c2e9813f18f632a467583b3017234ac3648cd5005e06540d8860106b217ac1d080e6942f0064005839b0a7e0e5a362c6c50226043c65d46c5875a285c250844b0d8a044c69046c580ba0064005839b072e161c29f83d507ca174c089813f19561b146094a17822634a23bbcad903611dce68f849b1a4103ae075875f8b721ddc2ef87728d97112c1cb44d3875a023c3af83b309a6315c36c8c5a89a71d7c1d684d30c3a312418986ca89a70eb43af83b1146a014450b80eb00aa00640058b61093630fc627849d093230dc22586c909a60e6c61d85d3098a00bc0ca81b10c06181c31c8637037606e40b68171054608dc09a834d065d2d8662a8c510ef60f64629477b811e0ff2362c1390d891d7e028875f087e0eb430e8b628ebf01445b2875f00a2)))) (q (q (ReplayFast.packedGroup 6 0x492730c3270299397e710822a82e71ab40b94e5d847609e272dc4d51bd539667108ac69caf02441fe431f852a0c7a72ac15f02550b3e16a82cf06c51ef63de80e49ca717643fe47cb8f9614243f84e4d896639326dac313114f0c946da4859878e3692423c859114e0bb4423485985d60ba442c455b819e311a2abc5570ab5394617d82dd05c2087419e828b164d006613880189bd7013c0ea4cab861e073465582b50b9e37aa727cddf004e035c15b43cd856a173c26c43738afa11bc1b983cc9bd737ac2dd42f786460bda726c51109b1392e19181cd05ed1f9e2ec87e69be31cb418a85170e8a2abc10b42f785ee2cca6bac04f1bcd30261ee8df0928335d422f48e591ca25041738892917b054c09548bb917222f460488ba846302ac0288165013d06a6118822b035214ba724c3bf0156126c1fd462d8a5618b26e3c0a707ba021400983ca88eb14e428c8dc6828311d40a0475f8a360c0a150c75f0bc20a826b7c51509e10a86150875e9a67047c6b745b9876234ca150c5b90541391e14985f897130c945c44d9b8656366a0e9c54303a5376629f8dd89c8b0b041244e438c82181c54e4e418d56133a71fc329038e0ad271ec0cf1b8122de02683968507097c12e82830469219e033806d07e1215642a88b705d2219a71bc0ef05c138ce2b985750195252e478894b05ce2272717c0a1010d2136392884c90ab0bac176885490bf217c4244e2b828e380c08d4e278bba1cfa712c57f0ae20b7a275c4eb0b05387e19381891b19386e2d584f29c1b018c10e49939326252a30ec157028d164630e85908483088c1204c1599b2305411e8d0299ef0ea44e54ccd99ee333411f8c049bcf01b46f34e0784c2099c2984dfd84c208aa6f4c2230639360e0ae8d829bcf0dac01343d187a212dc1b584dc9a2b02d40734cf5804a0cee19d863a941f024424a49b1941e210a4c9c91d066623c247ccb9907623452351ccf51362264a094c12908d502fe05f88f88a471a8c2914de1967e046a507ca0f044624722b1c2930ac5377e14c829b004d373614e8dcc8d7b012435e4dcd853e009a47cc8f9067222d24d6c405135916b62d68d809b7302047154d9b81b60af2450cde108b102fe19b8335114102f605e80bf0b05362629e85bd0ba5166e2c7859a82eb05fc0ba49c388f211a22c8c591138535f62eb891a8e1b161c29e832d0b7a11fc2e9400b80161c326bbc53d0b7a11fc6af485f90be16c4174884889a7134c154476d89561db26b9c58f0b2627226b0c58f0b2a23ba448ce03029513f627e8507112130ee2ef8c3a9a97177c44a452584421492690c4ff140926be2038405135d346e67182b49023178c2ef8810929f0e0c4a74d0f907e06d444c4c1f92ea17644b843a5983e0e92685c5d9138d166e2cc859b11a53426185835e95871b0c561477183061dc24a7c37f129d341e089835e99eb101c204898c87ef0fdc04f455b8ab6132a1c4c3890851338e0e081cb004d1a063408ce2973f2e7c2ed85e513fd253607d841e8d170e0c1bf894c87af0dec6b4868b07ad307e60f8e0c99df38d420f43a38a121ac203ec07d07451cb618a872c99c712ac2914cdd87060e94665cc1f099d273e4e885d9139d32ee2028562995715d42dd4ca786f635a22fac5f501a1329625984da99470c4c7174c878d9e16d2345c68b0d2522a60088025072d21c61c584dc90bf0bb4454484d90be0bac426485b80ce01b40468e32909321c442d82eb10911c96643872491cf163c2ca859111cd328627981e589da07942a6420386be080c1b04c9d82ae052a64dc06900ce053a49bc2f107e11d3e1f880a708011c9646d82e7126d002e392800b0e9d325e1b583cc8a1f143c3734c958b56079c259851109dd321e17482ed11591cb628986e68ab7156c3964c85994e37e2641c55f055912f62d584bd0b05320602280a5010507a62be857303d213da35dc2e710151a962d4858289cb1aec35284e490731014358c37f107238dc35849b1880a26c263ec40706fe106a5b4cb6918a931e6027839a98ef0e0c6f24c758aca15a42764945928a1ac2639c2910b3e17e225cc4df09b20e4c25c4c7185220aa2635c5ab05c131a60d684d898c316ac6304c6785220b9c1544c65808e022a631c29105d20aa25eac37117a90aae15589450cc91486257852096d317845b4488f8bae223a5b5c5e116d5316e35886b30cce1a5462d82ac98c3079c2794c5d8392095a62dc561083d251634a842089870dcc2614933928a17844994c55913a176c4424c39985630e409c8bd2986f0c9461b4c5385d22372628c2fb05b531361928ac88d031aec3408778988b047c6e14c43970a17642eb89a6970b26a42ef89aa93e727cc2ec85db133127ce4d485e5133524ae49585dd170924ae49585e3135527be62189f30bb2175c4f749f3988627c42ef89f29887176c2f285e1142127b64f685db0bca2832443cc43110617644434c438bb6179444d49eb93d624e62f085e30bae24e24f5c9eb0bba17a44f949eb9296176c49b4945928a17a44f54b5f8bc62d7a61fcc3f0bc2178c42f4c3f910a17a44324c3b8bc6250a61bc28704bd05d60ba809e986335f456a4c1f8d2a1ac2609c6cf0cbe1a3c15585610839302669e8d731bed2e2614381c904bd25262b285d2926b24d42f385e9171124d64a485db0bb2) (ReplayFast.packedGroup 6 0x2b8a122c0a50109002e00580e98b0a1624621400b86b603a41a782ed05d2002c2b38a7b06b6002c074834f05d2033c2b38e8905ca172c005835f06b60a1c19880e9054e0d3c174856704ea03342e481511cd201bc08e85df104a0914485456785ca033421f85670bd317842ef88d886b7002c2e582e506ca03a41a782ed05d20a9c0668a7b0b960b941b2843f06b61b9455d435b8bc222b21a7c0e9054e002c17280cd0b92161c2e585850b12171c2c5834f06b60d94498893d1252033c3e38151088624841bf8abb008e2ca46f6839b004a25946dc839486b703a415385850b120d6c4c6844313122d041038aba86b709d41a780e9054e002c17280cd0b92172c2c280cf06b617a442f893102a239a41af828700de04741988827121a09161228dc91b7d17a617280cd040a046c10381ef0b92161c2b485650b9616242c58443086613cc2f48151049e011c4b2802507362d042c385850ec2259c23d89fc8ec316142188b5912e117a62c287ef0f9e1fcc27f8b4686b703a41538aba869f002c06682e501d217a41ad87611cd21dec1538a99069e2acc0ae8265069a0d1a3bdc35b0b96002c06685c905ca17a43b08151069a15942b681ef16260b723b0c0cd0ace217a1adc00b06b51b962b2856d1b0203cc0f9811a8bd303a4173858511a610fc2f488da81d316142c580e910f610fc2c5858518a9159e2b2856d1b0203cc0fc811a86b72a941a98afc85bf161c2b485650b0a14740fd84f681d303a421f85850b162da20eec2c50f7903a62c581dc8017002c07482df054e04540818a3115762a040fa877b15a50b7e2c5858511320b7c2f3886485bf16142c58899031a179444240e980161614074835a82ff060c4f540e9888603a40058b4102fe045451883b305ca161c2c2897112ce39e42188181043a079c49082e70f6905fe2c385850b16223443488990a122d02005c17f0b16002c2f1885d0b16161443b417f8bbe0bb40058589124e177c176800b05be05fc49742df85da0ba4459417f819a002c17680cf05be177c17285650ada36046ea826f02fe1d8216fc5c90b96326c372417f82fe1f12005c7dd05be172c07482e506ba06340c5800b067a055c2e485670b0a16242b5876100d201b453f88a08ec315942b682e51b02015470c410d8b0e16140f3851c80170b7c2e580e905ca0d740ab858b0bae002c08680970695043607485cb05ca0d740c58157069a15a42e38103013e1d8413782730a622bcc56d8a8716060b14451810d11d51f7616f87038b0a16242d6c18d08b10b7e0c68181088617843ee41dd8bae21f2074c2df088621e415380e902060afc747884503de29d41618ab281d316b40ee8879054e0b942b2856d020604545a080e903de0b843da40e9943e29d46d380b50e0603a23dac5870b0a230446f850911d916b60ee82df10f20a9c17482ed0f6a08140fc85ad157d1ed643c82e903ba1ed451b8da70c020d64745810315091ed643c82ed05d20b7c15385ad03de287c6d3860106b23a2c0818a748b5b0b942b685890b1622242d688b9114a06043da48898b0e15942b6850b0a1a360446e44fd89fa2224280888a90f323242d981dd0206045443c48c983ba0b7c2c2858b11322d042c285870b162234284844310d121de21f8c3e85bf0b7c0ee8103022a21dc43cca85146e00b402c860106b2345243bc58b0b0a21ec2c388770a0e21e216fc58505be0d6e42f8a77030626ea16fc2ed05ca162446482df06b629ee2ef892e85bf15942b6810305bd29de0c0885e83bb077453b835b020629ec15382e50aca15b42c28589040e07ec53a82e1155a232416288d294f70b942b2856d0b0a162c43d885d05d607ec170884a94ef077408182e50aca15b42c582df14f629dc4254a7b8ada0b942b282df0b0a162446488d314ef07ec42248c985d20bb446488ab019e06043db43a789ee14720eec1fb0ada0b942d682070426161c2c2844302063a3c4228e91069a14742708a7b03ba2ab41d38a7683bb07743208dad034618045ec8a19036229d253dcacb14f61dec51448459d0e2b2c1628a7a8f6b211406787b49d2310fc73b4e8f82ae0d6c7044e8d8426287a743c2c3058229da4ddce871375356e2328d5a9d1702d4074419b832a066c1544e898bbe1f82743c5e912613a162af82a89d0717644cc4e8187ba029c1fe46c38d8613224d5c5d913551f9e3f387e89cff16144f74e7d9252177c4934e7b87be0e72639c4a918e51fbe2c385850b16223406787ee9cef16144f5485f8b0a162c73b484990be212446682e7125139e62c285890b16255443480cf0f9d39de43d85850b12263406787e29ceb176450049898b0e16142c4899f134e14244aa48758bce24f23eec5890b161f7443a80cf13110c86149822306412cf62c4832d167939ce28a821a9ce301140454e6f8392150426c42e386a20b8a733c5cd0b9e0532717c03f1c5d323619d836b0c750c7619c829506392f8e7338be302763232736c53f09bd39ae16081dc87eb0fd44f54e698b9617240a54e67827a2f8a5f0c13d026e2f8269cc4e319c933ce295822e992309b411a4c2f85f60d8a5f8cd3909c633ca5f3cbe7027604dc5f84be797ce04f46484bed97da2efa611cc29027230d25f6cc23027230ba5f1cbed026e2f8a732c7850e0206d43854e638bae177c3fd40b98172)) (q (ReplayFast.packedGroup 6 0x18dc38c400782b207f45a78163000e09d43824007822a2eec0ac8bbf04122f141a9827f0cae17cc31f8107176e0b1400380e482c72f3c3118163176d188e0af8bb902ca2f1c0ac8bbf058e2a2c3118159177e07f45a7820d04922ef2395c21117891ca671082348c630f641fe41fd979e05645df816302ca1c845db41598c622f140fe81588c6318c41ac87278e4e2f1c5e7816302be2edc7028d5482b305645e7472782ca2f3a318c6010c621c9c5a7811503fa07e45dd8bc517860d4c0b8849701222ce45e6472782d22f440fa872882d30ecc02f415982c605940ac8bb702d22eea35bc3bd0c4105a63988bc70e4e2d3c0b48bbd005e1adc395473197a60274397c1a517851cae5dc815f179d06965a78bc706a205a45de8ab5046e08e45e081a5045e14ac5e5472983622ef2393c2c303ee2f120b4c16901c207c408d472382c203d2390c357178d1c7e24d8bcc8e032f3407980f10de22f3a0ecc70103b11c6e02a8a41147e06c402c8bbd00520674018802706de2f2238cc119178a0d4c0b8423184622f3a003c00703b11c4e1ec8c9684632f2c5e6806d04611c3e1ec8bc88e0336b456046f18936124a372c433179d1a7e6eb8dbe8cf32f8c612433791c224fc1998916866b0cd4457833911e90cd619b8335113d02fe05f89928c9f24a43e380cf10c904a623c81288bff06c41168d928bbb013c1ce45a58092161c2c485a48ba3013406f45a586d639ea2d1c4e315b51176203869f08b9159e18282da8a971154222848c8a470044253c02507351146257811f0cf10dce2ff82ac86ab079c10e40f99c7603e218cc0cf18710c3e2f185df0e790be60c6835e8483150c6a840f9861e1cac07c8319061e09043c4873f1c96159a07cc31901f20904187834d0e560be402b84f906aa07341b9821e86ab09042b38788861f0c6412a824108a21cfc187873884ab09541aa445186320c3404b8319069a090400e81ed01f2015c04684f9043608740e3828c861f025c00e81ed00da13e418785bb0e3215445f84241863213e4120830f0dcd10f62ba857f09d9090627c80f900ae0c64120843d04aa040221ec7230e62025c046806d06aa1c04390873f06661e5414682771a25090639882f9052e079c71f8e1b043a086c38084a7097609d40d6878f0482088c291864e86331c1c27c843d012e025418c83470a9611442d386e50e7a115c39c85030e6911463a18729012e02541a3801d01ee1c4c2dd83390b46169422881ed092a1d1a2a5c5dd0e1e0c6427c843d012e02541a3854b0b4e1b943cc84570f1a140c3a8454b8e6601b4393833305ce345a21ec097012a1d141a5843c89bf309c610444197d2322409d8c2c871f2a5412040f9888213e418180f9071e1d8438086f1069e1e3c04b806b0e62088c26f854b172d137e07c838f0ec21c041a7878f0e62088c378809700ce01ac26f81f30a9633ec605823f19a1137e07c838f0ec21c041a7878f0e62088c378878901f20d3c04b806b0a96137a1c7c6f1088203e41a7809700d613e41c78745050e1e3c3c487310a961c041118b9703f2137e2718cde871f1bc422080f906e713e41818789069e025c04680670036003403580690a960a343ca86e10a8239bc0e485030e161cc412e84df0e9a1744196838d071e0dcc37580df0eb61da4067811f18551c4609d8bea8de3110407c866189f212cc630444181f213e4330844109661bc473783548de312cc7378097011a0a32220c08d012e1104330828d06aa110607c85410cc21c441a78097012a019c5c4834108821bc439c471180ce13e438d86e10a822e24737820f0ae21c4238dc097011a0d5414647118b76025c04a8341003a07b4391873f0e161cc43c482e7066634e2330c097012a0d2c33047078f2a17643ce47058232085a330c66101f11bc604b85510f1a1c7c19b8ba48883138c22046618ef61bc438385dd0e4e19843b087048cc30ccc1a7879100ce01ac1118d41180e33e433b823f0cc2333c63381cd0e1d1c1e3b086f109f21bbc39782770e2203dc655870705ce0c6404b801d0b761c6c2d181ec8de31e6c394879b069e1cec38987610de2088c39e876b00d6154c67c479b80ce01ac1aa8541064a096a3bdc43d02011d86033806b191d10f6189876081f310f407c4721812e0254390443d887a1e14032874d0a121e52390c355068118be2ba879a88a301b403485730ef61c8221ec09500da01a431785730b4a114421e87b589261dee239846e88a318bc2d187190a921142317c4f9023216ea228c06d1a6d03e622880f90c5e159c395c4f9060518be27c83030f11114607c844109c61e3427185d90f0d110604b801d03da01b45c740f9812e025407c84410b560d2a220c4f908a203e404b80950881114604b862e8883079c1a5433b827205b207cc77b0f7a1ed4036806b01f22e4c036806906362dda07cc43d01f2007c19d8095011a01b4006806908a229fc249847708820fec1ce872a88a303e400f800d08a20e6c24d872b96b21caa21ec095087a12423dec06d175d1ed60368ba28ef71dec3ce83131c4d1dee3ce806d0e621dec391833917451dee27c85ab0dc91d8645383548dcb079c279857f05b9159e3c284fb0f2912e629f84b8879b15c42ba83cc882b14fc26b439189020e445b28dd886b7008c20a8da51caa11a21a7c06b00da) (q (ReplayFast.packedGroup 6 0x594378435b87860d6a398c2d506811cbe0578b1e871312041c4472b8056016a2c8c5b10b211c9e23e8a8c82b7056c6cb47258a2e32aa141c325050516462c78590859b1194166452b84da14ac6de47178ae61c5a38fc71f1102179444a447b864e11ea0f2c4b303ca1c5238dc71b17b514662598dd8871b14641c6472183ce314238fcd4b08aa225a0c3c1c3030d1c6e61986928e331504192828718b91c3e0678420894f129c0ea4705872a0e6c0248d5c8e03341460b823b1a211b96372886311320bac42846e58dca22cc17688ec8dcb0b9c17489468d6f21544a5448b891604a2352c5350a5e09b42a7468b89661a92343c293055919fe28b87448c8b0854315c26f03d9189640c84550bca205a073c53901cd188e0da86ab0cbe320c265461d836a1aac32f85019d0a132a0cfc19f0afa2162248c16309dd0d1e2808491068e0c9c0b2827306960bec29345a98a12141c4ba45298d16254c1be89768a4f0a2c1b245218b6227ba280c347084a1cb436f434784e605941a3449182ca09cc5558069068e39843ba84790921134e14984d289d70c8c684438d871a39b2274c12b0262057c23444e580de08ec66644bd805600d401b8b86891f008401288a909720e6a23dc2fd1c590d060b0826f068111266578beb047a32ca21ec14d008a052a21ac045010910c652489d0882f2d843f44413909a105a003c00708f6104c285850513ed104e23d841313f9105e39288848827131423d8d2087a70094115823304da01721d5c30d1b35061e0c384da87330ca46ef82ba863b0c8c6f142e383ce35ba16bcd1d1a060c6c65642cd82be123a163c5870e81092629084af09c908c61938dd0845312ec25a851c8413150c1fe41fd815e10020fbc223063907a608e8dc283bb224408d41a582ca124a0cfc3c7163905a62a18db882c715fc2b882dc824f15040e48e4c820b09cc70c40e5827a0b8a059c2c715ba1a1a047c32706c101560ae861c800f0e644b5843112e100160038bb7000a03945e68e0b17a602cc5e74015893a356a003c6e5002a001c02a4005802a001c08280050856015638080f4800b04140298bcb179e2f340728b4f000e17dc00283ad07621c7c38783fa800b2f3402a8bbf01ca2d3c5e9808f04da138c5e086590c8a36b433f8601000a0eaa082cbcd00aa2efc0728b4f176e28bc5e28bd3179e045c059405580aa09c45e9405580aa001c2fb8bca81cb2f345e7806501c9039e25a84dc811f2f4404780e7015603145e780b30209039e5e883bd01cd031605686b6811f2f441de8bc5018a2f0c5e880e7011e382c0558bbb169e049c5df8163178205a41a9819f179200c45288058833f0afc59b8bbd033e00540278de7179505a65e28b4f177e28bc5db801502d1058e5e28bd101ce382c5dd80ab169e049c5df8a2f176e00540b182bf02d32cfc5e74163818a2f0c1a98d950f82190433785df05e5049e04984e70a9d03165e880af018a1454073c40109362f3a062cbd10e56001c5e880af03f62efc6c283bd07fa10041098b4f145e2edc02980cb069e2bbc224851c81830d440b840b3969e02cc0608007018a032e13383d2818301b45e540b38166001c02a80c1177d03165dd8b4f178603145df80cb169e02cc0d240cb969e03145df849b019604fc5e540cb800e124c21580b3002a3814073834b03460b4416b86070e3503160598007018318941ab82bf06962f1a059c27104e61c845df4015802a2ee45e78bcb179a126c09f4015802a2f1c059800701962efc0608bb704622d3c52b8624802b02cc0658bbf01822edc00a801b000e027c5e680ab06ae2d3a059cbd301962efc0608bb70166001c139826d178e2f0418d80c5024e116c5e78a891799032e08e81630182005400d8021000e2f4c5e7827103da027c14f80cb082e104c507416397a62f340b1826f01822edc05980150036001c2738bd1013e05a4055860106b207720b1c16317a2139c5e94163823a03045db80150036001c27c816304e2027c5e68e0b015e02ac3978bba82c738cc21e84ed0afa032a062c62b0c7e2a5a060c0c517a609c45df8273178e09b45e080c11b2a0b040b140c1818a2f4c1388bbf01822ee41398bc704da2f0418d81990166008c31e86491b5208a4093851f08b60bc45e5416382122f12062cbd3147e290400380c3018a058c5e3854d1796149c2c182d90695058e0f482cd17a603045dc8163177e03140618021000e290451f81f709c208245e081fd179d0826059802303320c6c32c81270c7a116c5e5864905e2147c11441fd846a14a429585830b521ed421a849483ef153c5e941e997a6058c5df864100422f2c2a784e10cb22f04295823482c703bc06280c3004207b451f8a4102c62f4a0eec00701ce2f3c2158493093a126c05881f7023105a65e680ab02d22d3a0b1c4e909d5056614e81e909790466070811a820b04245db40e581561b62003cbcd01ca001c5e181fd169e05645df820f040a2f145de8e45178e05845db82c5049103960038bc303fa2d3c32081a3041e1c9c5e2400783fa2d3c1df81fd169e04545dd816317a205645df80910802125c00380e502322f1c1a881710c6a19b40ee8bc5041204145de8bb7058e09220eec2c11cd614041794119892e04545dd8159177e05840ae8bb71c0a04645e2835303b9039608a8bbb0c82) (ReplayFast.packedGroup 6 0x59a150c0a50111056e150815a820b0a84082439985420e62247c2a1091d05e615081788bef0a842fb478d854235d2065c2a10195059e15081668f130a847274175854205d23bdc2a11bcd1dae1508dde87ef0a841fb47698542373225cc2a1097101e615080788ea30a846ce473785422aaa398c2a11609027e150809e804f0a8401346ff8952167456146e98542205406583668d030a8472b81788657177c195464d98ee321a323c543189918662578e348be30c9414385f10ec1184e1838323050e071c3094617831a129230ac54301020972309c761043e17d608583648be3043c1b2408b81161d6402380e68b7306d439b458f92aa253c4b3456d8b060a8455045378542346a0c3c2a1030d137e1d88cf0870b00bc553436986d20e1226dc30906460be2220c53f0881131e29d844188fa37721b3c3270f610a861b382a08853088c340442586fe12a438d43eb895232ea1b3c45508490d0e34984fb095230ca19ac4a909f61322199c4f3000d0cae2f0895c8637257c2ed897485730c4c14582b8861f16e45da42dd86460d9215cc18b06c909ae135856c856324542ef8912850715c426d425389be110409e813717bd09462978282848f172c1b241f380e200120ccc23917f503ee38780cf01f5065e0cb891f0bbe24820cbc5e30bce25c20c8ce3b0f290406187810082c3164c2c7415b9a8610a20aaca010bb227f20a9c45313d505162eb85df1309048e30f85d109b9046628b830281ff0fac6d140f7955e14c2076c49b07f103464fc816f05b9030e0ae8d3e814319346d94091917e235c1d488ce80e702442004053897e0f2429b40518ffa17643fc4049938e00e62ec89ca806720f441f84fb106d000662482a300a201246b58ca9016e0004194832300720afc6ed80a1182200cc09d80d10c2a189c6d6807314361cc40298cfe814700cc11d80fe80e704ec05b8d19160e01ca029cd9519d500e60008323065201440248d6b19520a8c624803901860ae40508c11027600cc05b8052807300041918051009235ac6548c49007204dc09d8cb9182205540518191087e03d201cc00106460ca46248051009235ac65480b7054600e415c80a1182200cc029c0d101fe18543138053013a058470b81231a320c6c67f405380a6343411d807280a7091c67f8b071c12346201cc0010652312402880491ad632a405b82a30562335401c80d101da181c0298c110f5206c45ce405398920a8c02880491ad632a405b8cd50072034430c860f00020ca40ad80fe8003312402880491ad632a402982a31afe0af415b80f7053600046868a73048e07bc6088cff19d600cc09d819902320d9c6714119816e17d2000c2bd038e000207fc0b702762b7a000c2b70092000468c85750b020af462480511ad632a405b82a3161a2c3c0508e59182233fc019813b04762b7a000c2bd189201440248d6b1952184c0508c1102760004039c15319fd01260398049057a071c05040498092343403980ff18f60144194832304a205143d48cd51bb6003c5ce88bd195204641a18d18823306c4300864706ae33ac4fc8cff032e08e46e2404980e603fc63d8051189229cc66a82bd0572376c2e78329064605142bf8299009237f468f84dd19fe385468c8335098e2c6c69581fb19d501ce07f80511892304408c8cd5057a0ae46ed832906460a6c14c88bd195204ec0398d0d1bfa33fc11e879f0f421e8c1998e151a3101ce6248c1101fe014408c82b9053622f4654813b0aea160415e832918f60a8c0394119838e312407f8c7b0232343412381ef19fe33ac3748b1b1a31046608c81539c2e09b46964119982233fc62482a301fe046409d8ca900a2054c0978d2908ca349208cc23b189200cc63d80b515bd03fe6248c7b016a0a8c65c811901fe30420adccd505721f0c11e82991a1a37f467f411982320ca402887a90235028602880470142020a08ccc4918f632e402882a3057a046460880470142071c0414119816a03fe019813d01a2185c30c86351069031e0a3815108f2360a050c051014632e462480a1173a00b415180c718f635ac65480b7026e034407686071b4d031e05180a10231026669f80c7013211dc1ad8dde80a3014430a860106560af40e3813518920a8c5878da7173a03fc0508e2f020e31ec05a80d10076347c12986fe80a30cac15b829b1c0204d462482a300a22e7401680590c0617c406880b518f62cfc69440519b5a0cac15e81c7039a0adc14d857500a207cc10680ff19d634ac0338e2f19c60f4c67f865909c216ec032800681ff304419582b70aea160415e813518920a8c0ad8751028e03fc63d47618652184e0e382bc82b7304462482a3026a0cac15e82b70b0215d43a88c7b01fe184c0ad4751840a3434039c0b500662c3458780d10c2a18641ac860f00e608ec67f89f91cb233ac5308d188e9b35ac65447478102150c49b465380c60852260c29f0ca506ae26081aa8e870c94222843f13d51d062f389128e7f008c00980de8e7b151c6c8431f823e101c4a0831e8e77359c2e8471d8e3a35ea0c2cd3f030a04aa394c11d1b610cde423886d124a0b9c46240fb81f60ab219ac335066d15b62ba856d0af61604394473981861c8a274c4e908dd031e06381308e6b113c399c44b13dd163e2ca858f11a91bc62cd85a111e1041605681048787))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c15e810f01fa1f7431583970caa06c45ff4397869a0b1c5418783091a2dec09c8b5c858f2d9c5bf8ae716e50a3e39286290736007c1ca809909f20dac18683230e5a0ddc17281ad056612341478783074a1aa4228428f8bca0a3a144c6551b4e00120a1c1430a4e020a12ec42f17390946238895c848726e40e9c5db139107462f289b481d7176447840398bb226fa000c00108aa16a4000825108aa0a2416384b31ca6115426d8323061238e413a818d0ec2033406e8111144e11044d580eb048600e2075c24506120c8c075854103a2074c4548c9104b9090e202841d0d2619442ec8987108626c40388242858f310c16383a31ce90b1e202803885130c8c1848e39031a125c2a48b19197e0a242208a7d01ba044412286ad17410a26003851d1a5d094622a84db06620c8c1848e39031a1fe44e389a70ec21014066841d0d1a1b7450885990ba9074e184832301d615040e881d305120b1c1cb836b01fe22a412847cd938e25c41d48a048003000422c47c987c60f8456440018e5a00021d2c95d13320e944ef47c58bca11c2356cc1702e200ac35640018a9200023d1c5d912c10006184832300020d940fe8d2c80030c24087818b080200023d0c9e513720ea44ae47898bb6281a238c5db12e511462ed89fe88531f343f083a90fe10a3e15b82bd0b020a3c2bf81ad08e20dd41bb8429074a114448743a58d620e944d64429903a265421489008d531de4354869b0f1226bc35847899316241469989908f071fb43f088390fb11d8615e848914e619e2361c7610a12140c4fa45a186121cb422a84f9088a0c8c0878365040e1bdc599828f0ec223a44e28a0313f626942d084a906fe101436147618bca26dc4cb89e3084a27723acc37f19962f6a39cc95b0bca25ba370c9e90bb62832263c94506690ca62df873883a70ca40e986e103a203ac15a80dd098d0e6617688aa857701ac033825c83a707442a182bb03a615fc43841d383a21b8415d83990afe074a39cc5410b0e300a388c5bf18051bc63ea87d707521f22292c4531c25131e1c5876a82d31e0c3bd816888e7200c6bd880484c7098c0f643ab88e60eaa25cc5930de1123e00e848e85970b2c25c44b78b7a131a1adc47706b50b2e25b82ca881b0b4c39c4389881a0e22272c27509c9123e008848e89db13b447244c98a4a0272256c379095a1322384c51119491b2e29f84d8861b0c3471f8761038e0a1c549826904d6085408583628503383c2868520846b097c12e828104691ad6026839c879b1ad428881cd061a0f340f2c51103c91ad639a85df0a4210fc09385b108a6175c70987931886272441c89fe8a6f0c343b585368cd30774242866883bb0c9c189818103b919a60c083271c560ae404345378f12008429b462f82ca37ea127c24f1bfd18a60e580dd0639049e09385208b6735a43f0450d864a0a1c3c844518fca20ac4ee89cd08a2276a282cbed17c21c44645412788a6049a276c4ed05d20bac43044ed91620bb442744cd82ca0d7a244c0c302ba37cc15b43ab82fa1222164c55d099907de14882e9019e0aaa093ce130a0a143409387a0832f175c47741278a42112c09341798e3e1ffc42b81f71135049e3f981270f8e0b242d881970bbe05e43f981cd059205e43f986610bc213b44ae42c982f21fcc0e682c909f21fcc0bc850d194a1c2429f88a90bc616cc40883ab1246250c3ac87c500e20c3411988f704463012164c17905921fcc0e683aa859305e43f981cd0fe605e42f082c90cc213b618384ec8593143433088d9039a0c1c16444ed89f20c8c25983cd09b638e427682850b9b18a41a542c989f21c2429f8ca51ace22a42e683770b2a0c8c2d882b5057a0f342c0828f019a0134210877b0d1a1e8c317866903ae1f7419886b50592038436541799c1e384c0bc81ad0fe612cc33085b109f214345d385d713de16cc4778c710cca1a544128d69106b10fc4e4482586ee0dec20a898482f3384c3f984f9194a1c2429f850d104a13e4384853f0b9e32941bb86610b622e9c2eb89ef0b6623bc14882ab019a05e470f48258a1a1cec3ac85b1174e175c42089850ff601c4067800490330a441b9481785260dca357ce3d019e1aba3f9c5d70fe625a428689fe8fe7141c28589728347068c68a47e998a6222a3eec10f1a0d1f3e2d8845885970e2c20a417582ea054210cc21f05960862190c11d064119862ef86608f8f16c4621479f88fe35b2330c6610a42175c503850508a625ca330c6610f3d1f065d38e4b1c21073e1438366838715046af4027839e070c013471583ce1c520f2c78b03c91ef670e8d7907fd122624484a48f6b05ec08d47b185fa0cfc07882da8a6710f40438e6089171044245417782ee0d7a0d4c1a90a651e8e27480bb08dd102e2c485bf0816160a170c11702060b823d0c5d7140d1e7e29085478f36142c2d884530a8d1246145836283d70cf40f583630b5609941338490853f0a7c71b479d8bbe178c49d479b8bbe373a3ccc33f013d0dce20280cf06e5063e0c785268f230c4c71c478f880e25346e04681865a0204242814c8c2b176c4ae45478bae151a2d4ce13183d151e4b485a912e5134e2a3809e82f30ae47114157836a134a04ec32d0c29025604a809d02ba055c340817907d2399a37fc15d19390cae20286fe86370cac18d41678516) (ReplayFast.packedGroup 6 0xbdc12a876b00020a8c1d2872d0e4a115427586df0055014e1ca877b163900ae2d880cd069a01740298395034a00ac31288bb0df212f40dd85c317220b145b741bb99ae08f4680402b84ba00ac5d940a383820c1c19180a3037638e40e28458838f09bc04f41c58e8a1cb40a141bb839a06ec14580a30002116425b83950b520ff418741bb81460734314830700020c8c3a2872d08aa16ec12a85730aea15c429b82b7019a1f740e281bb06ea071c1ca41bb866206ea0e2c00108aa0c8c31480a30e8a095429b81fd060e16ec01185710e5a07341878395038a071e29d86a481470c1c19182071c72028c22c41bb879222ec12885d911fe1f444ab831f12b1028e00083230c52081c0dd81f5052e095429b84bf0046071c15c8083060e0d741d285b11c7213e40e081cd021e0c442c080c3158e028c1ca81c51639028e191830706ba07040e38ac7000212fc0e681ad069a0a8c1ba83c9078a028c12885d90619028e12e828901462d6a0e5c54f0a6106f6136822a83770c8c185836482e30c2c2dd85750ded0136026839a82170c2419182c706bd026e0ca810b058a128204cc309064610bc2dd81110aea0c42000c00108aa026a000c45902e20c1c00086e70e4a02620cac4df172105c6000817108aa1e4a0b8c32302e20c1c15e800108b21c942d0873882e300041918207060e38e44f6409b80021e4a04cc7390d861b82000c00101320c2419183a3061216c4191820501b9026618480010646026c37b8b33053202641e6821f04360a140f640dd9c72116204cc0010b62184c0008099098a0c24191809b057a037437b857b16660a8c3e78e3909b61104132840d04d609140fd81cb092e0d341a5836f07560f3c0b88b8f16e22e6c1628259172d05c6696822f05de05c41628c6d005e065453381ba82e3332401780590c06181c31c8637037a05c4224422f8cda19bc31a860702e2149a0e5c2651cae0d2a04dc1cd0135042e17784a10cda18d4335835902e2372c649409b800216c42d6809a81af09e432b8d990c7e2a7204dc1c7039600041e68127013228e418485b106460d342c582a308b2125c71c84db14e60b1c15980d701362ba40e285af1a4e0afc177866d0cde18d430382dc81370c8c2d88459079a049c04c858b1c2628e42a4830f013615141ed8bb1076234d204cc5b1079a1472000c34d00020b941918099057a0444191834d00020b9404c8b330dee0a64085821f04360a140f6857f0aea328204cc1cd069a00041728323045e38e40f7834d0002063424b82a305ea19b431a810b01320e5c003854902e2331a1cbc4db02161b6c27842dd976219540b88bf4845f026422c410b86460d3400082e50be22ccc37b8299057a02641cb8511045e0b740858450845f18a419182e50dee0a6415e82850516084c0fd8287045e020c087834d05460bd433786070cda18d417286f70646116424b84db0912103423785c30caa00bc5ef8bf717f2275c5eb4397864602641cb834d000217c404c85f48c2706344f745f583f6147419182e516661bdc2bf857508b2136c1b784f68be3026410385cd86460e5e3c88458838b1e341b581c5073500ae2e1802b005e0e5a1b7c2730b990c364ab896912a233744ac42e18bb217944b042c7856e103408d428985ea19c414442b5805a00ac0024297852e169c1704099869a000417283230be216ec2ba82b5056e026410285f482870874315835c81330c8c1a6800105ca17c430985bb0aea0ad40e582b7028607043a280990e5a043c07e87dd0c560d34151800105ea19bc303805f069a00041a682a305ea19b431a866b06b21524172832309120c34163836f02d517c61a6800105ca10bc2f883a588aa0e922f8c099069a00042f8834d05460bd4337860700bd17c63968099069a0004172832305460bd433686350be21bdc59982bd0532043c07e87dd0c56030c32845f18cd60d64314832305720b942f880830546081c0fa836506ba043c0818d650912028c18646518f8a11ba04cc45501310c3e5ac830e8b870bd433787728a4f19545f9446f85ea19ac1ac8171058d1146322835c851f36bc1ae40a397322de45ca80a316c5026604c834d00020b9419182a30c520ae417a866b0cda19bc1ac86350cae181c14783030b76184c12a85730aea15c40418537056e043c08887dd06ca099422880730bee0dd2228cad90caa30741da8c1a851f0b94147842f864608341d1c11105790a3e19182b90c520b941a685f101060e94147820703f61bdc15e810f01fa1f7406183a3061a0b1c0b5813916f10a3e314832305720b942f88083069a0d941ae810f051205bc14743a586460ae420043a38caa01640d8839780622ff21b7c13916f90c365a88b5715ce2d4a147c96d11f239745ad40998e4a0e541a6800105ca0c8c151862905720c3417a8083073619ac336866f06da0dac1ac86350c0e026419185bb0ade15d415b81110fba1f241cb836f08ee0a3a1cbc655076630721b7c28f08de11a40ae8492851f12345d9409985ca0c8c04c8213022a0d9204cc725072a0e5c2e1847707c213e439286290736007c0128395061a0c8c15c80830e5a0b942c585b706de0a5c04c828e872f0c8c15c84010e4a18a41cd836b06460ae41ca830d01060fbc2e084f906da008c00f80250e5a0b942c585b706de0a5c04c84e9051f)) (q (ReplayFast.packedGroup 6 0x11f40c68167092a0acc252833d07ed067e12884950e4e134a0acc18d03ce1ec42d5829f05d204ac286810b0b7e0d6c0b381f7057a0acc1238a1b0b9e0cf40cf826f0a9a05644b243db8b56079c14f87b105c611540c6850d02160ba409583db03ef1ec40b382b3042a0cf40fb43db898a05c41ca81ad0c3e319411585a90eb21f8a1aac9a307522632185c81b104e109441e4307913213ec44941c7838e03ae49a80eb06150b8e03281e706aa1ec41458285060e153417143d192ea272c50484ff0eb10c2e185844513dd0eae193818107550c2e1ed840907a21794185840d8bb2279a1e8c40907b6042c1e889e51372220c4ae8913095210142ce837f0ac50f46204893507b627bc3a284f907a21e22204c73513e50c2e3d1830b0bb226f21e8c47106fe0f421edc9350e5a27ba1e8c5e50bb612a44b9871b13910c1e25d830683c7078c50443558a2a0d521e7c1e718d50a060858280879b177c197cc430ff6272440b891a8097012c0ea43078b56079c28a84d309dd0a06140866105121484229843f0bae16c45d383450b6206d42ef8c430b521d644e442e9864e38e4142818f013d09be22983f718f23562136c00d003e0e6c433407d8736013403e41618246383a094c9390247042c04ac0950a161494290409586ea0cbc1728095039e09b204ac37504da0c9c04a832f05ca08c40c0818f024605741e44095812a112c136409584da0cbc1728375087e05842298e1306ce08c40c48485064e0f2437f8095019a04a42ef826f0d9e1a3c1748306825337ec6a78165025109b6136832e879336841af42e98d1e0ba43118472878b15bc4a443ab81b201f2197c5b113de14345d5832f0d9e18741a2432f8bae16d42ca832f10190e9614383a3864e0c4c6dd43978b62042c35b43758216065c1cb83750a0e175c2f089f0873306d440c439786ea142c2924375821616c44f7844b03c90cbe0da8556860f21fc63e886e85ef1d0c19742eb8706107a15bc2b705d20e6215bc85d05d6212a0dcce0f03721482150c1e706e906e60bc84530f360c1c22582f70372143415b41b98a1a0a840dc42b782f20e542eb85df028a0d143fd8529056d0dd60328e72856f06d40388bfc8373143473881b9056d0bde18382f717550c1e0bc854708960c1a194c06506510c1e085830702f20dd4183836f05d214342ef88cb11861ee44048383019e06d462d876686eb177c3f4436f82162eaa183c17906ea0c1c2ef836e860f05e41ba850d0bbe175c4d489850ff621041c1830686eb042c44785df1ac221bc326886a86df267414b87ec865302ac1fe4323821607920c3c011030d0c7621584b881bb12fc06e4311862619a20c2ca47030905d664d8174861f042c368430d8eea1ba2185c5090849061e00e81868493165c124430982a202ec6c14307819e13d217ac383099d0bbe2048e4685bb0c9c17e8dba859f114c29041798a42114c0bc4123831211fc1938532817b02f409142c78b56144438a417982f20b3a0f2c5d70b620b1a0bcc1790b560792167c521087e175c2ef8a0713920ea44b942c78bbe2e9c62182970ff50a3e2e2828e857b0bf471c42b7831a0bec10a82cf02350ace0c68c2e8537041410a4299864e1c420fbc063013d05e60858179032f065c1748baa82f305e40cbc5df032d05e62d889ef03ee11fc2c381790a820a6414d8e0f07a218ec6af429b82f21c340fb4299853205e612c810b0b2a16d414d81f71c1e0c9c0c4847f0d9e177c33a81790cea197c62380cd029604746be8db11b8628341118840853714e40fb85870b7a1e7c707429983ee0cb41944297819e156460985b483ef148422982890216177c2eb89a9130a1fec477889b12e60dec0fb42898b621cca137c5d70b6a23bc174889a84db17842ef85e905d2220a135ce310ca9098e1e386a484bb26844c583a912a5096627c878b024d09562de856c84a312ec27b424f808e093a122c5e7116908be242874683c733dc4ba417182e2163a082c1df03c6041206dc0db130508ae5f38c23000907b6329809e839b12ec39e8e170a69070625f83d301b90656049854e8057097401581948377115449a40998132087a0b8c1bb0382267a085c10b02e2071e22a8e10838b087c131821a837b14ec58e81bd0a5d07061bd837f130106ee1be837f12f106962de8a9e82e324d4085c00108a6000422b89ee820b08ac0e540eb93de146c3a240dd878a2c7206dc383134d000606d843f0001036e4f784450001030e3b783b117ce001406181391851030e1d88c348137008c1cd400181860c1c04d800106460af41028dba8187036c000409582ca025204dc09b0001028e1b2810506b9026e0c080db0215000639a80008133139c10a405d81d623b2015c2c518fe0ec45b6400186460c1c000802b0745014e14383648057000410283070646026406e400181460bdc6b18299060e0c8c00085cd0e5a1142000c62901460bdc12a8d6305320a6c2bf830700020a2c1438dfd0136014c015821b02e216a422c84b709b6071c72b830e8057000431480a31ac60a6c14c82871bfa026c015851d0afe0c7417b810f01fa116426d80c300b9026e073877b15c501761438dfd096e125c0fd8307069a0a8c28885a900a637ec72b816504ba026c5d9402b81460c7407e810f03f60a1c314828b01060c1c6b182991bfa) (q (ReplayFast.packedGroup 6 0xb60168037187a01943038637017204d409e8c011b8e119467640b9827e0ffc24b816c80cb00dc6d38c3c805b00dc61e8c99016e04dc05c8b8d005a02ec31a86331b3236a402d812500ca1d5205dc037187a326409b8acc817339246764075806e30f41ea83dd16aa3002032c45b1aa500de6758037093633b201bc0b9075a33ac15b8ce719d2019409a807507aa0f74600803716420aca03ac2a119d501966748ceb027e01941ee843480cb01d45c68065017101d605c8ceb077a3004675813f043602ec64c83ff01720eb439586030c1a0adc673803707aa01d409c82cc84370a1410d810b0c3d086e02b821a856f33ac1dc80b9859a04fc0888b8d056e339c01882d3088a03f46378ceb0eaa016c300862719da0fec249854b02be116c64c80b9027233a41ee8c0085a7044418d8755056f0adc14288b706d633a215bc2b719d50b360878cb4856f0f6467442b382222e32142cceb050a11341fc42a1827e0ffa142c3d5084e339c0888b8d08321d54018805b0c061a0c1b4413f99d6029c0558c01171a195430386370c020d640568cb5014e30040578ce119da33a424d8285085610cc637867d027e3262142c49b07860b346728c9906a22cb2131ca7114de174a0f4c38f1b6d053e0a7822103d109562bc856f0aee15ec0e48c8d03c908a62c3826283db28242ec8a0483cb161c26e85c10b0507362a48271155e072a0d4c4d50729063604b884882c71eec06788cc81e3025c15b887b11a60b9c49840ed860e2232061c423073502c604b87e913f9018e14581811946030c18982850516060405883ad00c634b465180970dda05940b3406380c608c40fe40b183020c4c193828b050a02c41af806382ca1cc43ba806281871cdc03383468163030c05882e100ca2eb2061c18101620a2c65180ed018601a439b8cc28187030c1938181029a11e423f82e108861232061c0c300ce059a076c05f0c0e18dc09a8a5a818706041898327099902c60c08313064e01b42668166812b23b404a88dc80c701a403c83fe808f059c0f6402781e20cf417d810b08aa14340c68027003a00340368775069e07540238063035214ec0dc870680c70234036806b012e355c57f82a10a760ff4692404780da01ac0d58aff0351009e0c6850d01e20cfc19e82fb004e058c0d581a9013e018c0ca81cd0131009e0c680f1067e0bec01381670355009e0c680f1067e0cf417d81631c52091c07682d305b20b5407780f3004e1294083849508c6085404f8255008e02c2013c0ed01e20b6419f816308a6063417d82470b7a0b4c5ea80ef05aa0b746b5810b0a1a115419e809707ee1b241948e510796085427c82290816009c30f85dd03ca030a076c0f1067e058c229818d05f638a416e850d067a042c15983f70bee018c08d844b01da37cc39f83cb08d615f46a2835a8567129421f8495013e0f1c03180b11ce2046a0b1c0f1067e059a082c66103c903c617d88a705f20acc2e78163020a03c40b341638216025c034801d00d60034033806d01f20d3c29a81d502c607ec16b8c150ddd041617d8c511c4a1c8408242818502200218cc27b02650b862d482e908aa0b82176cc311b810ba62d4897308aa1852171c5171b550ad625985110d9605e2152c2b500b5078e04b84ec833f06d40cf41198b0e04620cfc10b10a5026e007809a823314fc6a34101871a05e2028ce6300a103ae010800f03a9025e085809701d6067c0f140eb812e078c17181190201025e04b81e3054a1cb407587810f09025e15281e3069e325404b854c854b078c176834f05d21dd40c682a5089638ec00d800d01be025c2a8806700d21c2c3ad83190dd50bb617481e301d61dfc2298749075210fc3b142e993de0a960f180eb0b4e19fc4b184450efe1d241d4876283c7042c0f141498b0e05220f1c2a508aa078c2868e10854b27bc08c81e301d60b8c22a850d03ef07dc3ce887483ef0bb44fe41e383ee383c0f141f785d210fc17482e503ee0d9c0bb816683ef0ba40f1838b03ee05e40d6844b0b621f042eb83cc83ef0ba41c582c703ee078c22585910b621f042eb85df18860cbc3c987fb140e27242028bdd054a18621c5c0eb0f36078a061c5a901860142165c083001e011c16541e385d210fc0f1845305d1078e17481e30715098e2de85390f3d078e22a82c70f9a17640f141f78a7e12d413181050f6207da1c5c2e908aa03ac0aa42ed91160bb449d435b820a1c5a174c2e913dd0526242814886ab0d7c081856686170e2c1c9876885d303ac08c8b9e85c703ac5cf42bd8ef60fba140c81f019e1eb2137c91d0bb224620f5c5db105d014e19280528357173c1b24177864e0cfc0bb41a18b7a0a740ef81a11c4206aa0e3c6a70ecd05661bf833481d703ac033801b001a0074034810b050213140e3815908aa1dd4286818d0dd639940ea8a3504a5056607581eb04de115c22281590bca17643be426f850203ac3ca80eb05021d4a0f5c0eb038e0a043968b2a838f24d422a810101d5067e22a810082b31e1c3b283a90e9503ae075843f05ca0a0439a80eb038e0564286845508a60a04085819f098a001c5d385a9061606d41e887591a15067e1aa895482b310fc0f387b1031a1154621815909f207ac0b38e0d013d056622a84c503ce1ec417185ab07b60564351819f183e0946358879283ef) (ReplayFast.packedGroup 6 0xcf42c385690aca1614199402b867a0b8451883b3168208440fd8b0d0b120cdc19e858508b208dc00e8a55014a0b842e485870b16025c0218c810106005c00782e700de185c25281f702060dd4015819e80df12746f04043846e007452a80a5067a0b8419b85870ad215942c2858b0ee2018c58f81f701e213dc1d482b2803f0ea40f1401d803a08dc130806f067a0b842e485870b12171c021805707660ec400f8b29072a0fbc1b5839b002233cc5a1401f84c2003419e85c90b0e172c2c485c7015e007c108808c803f007c597404380de0cf419b85850b12010c03e80dd08b2126c5a340dd815e0984006833d0b92161c2e585890b8e0844109808d851a0b7c06581fd1cae0be43168b2707e21ed41e9804c80fb2d041098a30808701bc19e82e10b92161c2c485c709f20ebc03e8b2914620e5404d848f00860af203ec33d05c20ebc27c806f066e17242c385690aca172c2c285890b16007c5158ab703f2116408884a309e62b3c53481511546138c09e865a803f0cf42c4848f1bf9007619e82e10b0e15a42b28585003a13e41d9801f03f20cca00fca23047a287a00ec06f003a007c04685850b0e162c03e8a010bb202c203ec08d01ba03a403e833d0b0e162404d85c90ad613a43898b411ba60b7a03ec5870b120cf41ca85c90b96171c0b883ef06d60e6c03e83ab030639da0b8c33d0b9215ac05786310db211a2074c5850b120cdc351833d05c2161412880e881bb172419e83370b8e161c2c4839506ee15a42e585850b16381c06e8535078e0134351817502e203a420d8693038e2e9a0b8c5870b0a16244cf89d30fde1172046c0970b0e01aa00ec33d05c20d0c1d7801c80d705843cd401f803e08f4578821115c1007e55f8211156100761a1833d05c20ec400e823d15e2084c511401d9d1a2afa006c33d0b0e16242c5801d00d6003400f8067073602340ea82bb02e20d0c5294171867a16242c385c70b9209b4170858502e2175c3ae837b0ead0d0e55b823d15c90aee0468589067a161c2e3806b0ad201b429a80f905c20cdc37d86fd0dea20e4379408d867a16242c385c70b9209b407c808d0b960aec1fe820716810cfe2c28152817f02fc59242c3858635c219ec4531cfd0cee2c2858b10021aec40943378b0a10fc4f7430993fa1fe4687837283330d0c6b4411d999a04740cc8c0c853f0c9c1848e6080c7018c1d141d183a20a7c0f641d188aa07444e0429f8bbe270212ac305053d023e73e808f124d046632f8dc1019a0c9c08c8e1f07be18ea05dc47d04aa02ea197c5d7120d0ca62d889ef087e177c33080971ae616d205ec58701790c762b48587074d0ba634d811f08c10a5e391811a839f176c0a041678bb205020a6c1b5196e319a0a5c10b08aa221a0a0c61b13b21154218411d999a139411e8cd2811f115414b40019232112c229808f00022e02047c81503120c9c23f89a7011e03346c6814b023a10fc22989c705d23a042028141029a36fc33b867b0d221a8465389831a9e270c0b3414d866211ec47683391421050603783e907ae260a047c9a7102a0624193814d04620b9448c808f1b821c74476865d13aa19cc0a08729142105360a6891882cf117c4ea414d829a2e042298000829b053422589a6829b023c1518331029a27546bd871d0d1a1a5c17286730cce2b5434381cf1a1e20fc4fe82230452282a0a6c331102a06241938141023a057434f82e50791050623f814d08da114c740408f831211fc3ca8097028210e44d3871d13aa122c6fa811d0d3e0cc40b3808e8283025c6e086650d2a1974339869b063a0ca44e383311b7e04740a08d3d13a90ca617d8230863b271c6fb89a68637020470f409d819a027218bc1270b690c1e1ee8dee82db16c408585e102d90bfe6c5836285e30cf43cc42e799b60ec45c542dd8a7a16f459e42a98552221a16cc59b063a272a16bc8270246208a042c083010a1d0c54842d5990a0ab2169c3e307f10b362ed89b8856f013c18742b383da025c09181e28563201c091880a854b1c7c0938b748543025c17f8a26852f179401d4285852216e2061c36d0185089e04b83368437025c1cb41878042061a104c297007507261438719039237c20e1c097082505b604b81230825056615881590e8223ca0acc4451212115c22781c311fa00ec2db851302da244434986a70a2e243c0ac89128387115c18b86e7122224241d488fc82db115c47e803b17b60b8c487416382c61f2c3f5416389fe140c3f6415f877a14720a7ca37027f0ec4597413b82c6214a09cc5870d1504b62cc840519dd04960858ba6805b053421e80a7005903b6233812c8177161c0e140b9812e1b9204ec485065a02040a7809c8027009400981d480eb13f40764065844e00bc325403b9d06266a016c3e9041237ba00acce9002a32d467580750059005609f8015180233ac1ee80b8806f116c1784015822a00540378b8d0856049401b8c3d0eaa0a94300835900ca33b200ac125022a1d5401b8125187a005464c813b022a2e34673803b16420f5405d4015802a33b2092c125077233aa092cceb07b200b45368cb4817704fc67580b989460ffa03ac3dd00ea300430786110be618dc05d80b9193102ee01b8c3d027a2b4419d40b9806e30f4676815f08ca1254215806588663454637402d827e00b45c683bf07f9)))) (q (q (ReplayFast.packedGroup 6 0xf4006803f005e00740498273006a100201fc00d000e08640868301042900be01785870b0a00fc0218b47157a14740ff84e10bfe2b5a021c16506260d2201fc007048e2c440b28348807b00bc00680070b0e16142c582e5043e091c10a851d0172139c2f281c3006b126c5a4402b805e00740068a370056126c519402b8b0e161428e84e1143e001c2c48459085600ac50c8035042a28840898d93142a068c3204035800e16142c581ff048e289405c85e5038500ae003810901e6091c1a08214803b007451b83bd005600be081807c8057001c2e5836100dd007600e85690aca00ac01783ad077a13cc63a82710c0a18242f68b3b168e01b43a8803f155100be01a802b001a001c10f8117000e2c04591802f0b92172c2c285890b8e162c1b08aa906a2044c553808f04c604d40678b5f0c9d00d6015801d09c2003401e804300fa016424b811b03fe00d404181b10c02181c6d686371b262a6c0608aca8107001c57c8ac5016629e202cc07d0b0a16241fc845907aa046c21581ff006a10040178007014e0164300860306b236b430680831a2a29e2041cd9300ee291203ec5850b12127c251843708b1010e087800705c2044c04c83b1000e2c0c59885870b12162c1ca809b07ca174409a81b10c06183401787c3149e2d2c521403d8212172c003835d00dd00ae00685870b122afc1de82e107622adc1ca83d9157100760068e7f007a28dc55f802f1646128c554801d005500fe0038b0116461b1c5478af1046e27e2015c007160200ac02d86090bda2d3459d86c70d8a2bc201ec5850b0e057a00fc0dd145600f450f401d800e2c042e485870b9616242e38aa9167616941b583d914b21ad40728262801b15a42b285c7001a0074027801f041607c427986a5001a07c42b2820b0ad213cc2c2803f03da15242d18b4c807f003400e81f10aca082c2b4804f09e6007c01f81270a922d3201fc5690b8e1a9200ec01d001a16141898152806b044c0848a1514be29941ab8a5c803b0034170820b01190036006801d006a28ac01f82e1000e2bec2c585870b0a00ac0fa851d159e13840628e43048e2a8c31b80b906a62a0a01fc00d006a007401f83bd012e001c10e8019166100fe2c2851518ea2cbc07c8453007e27aa01ac035009e007c51640358b0e162401a83b9072900d62c3858b003a00d40098237000e16141ea83e5070e09ac1708a4b00fa07d428e80c5148a1384521835301ad00d602785870b120ee41cd401f8b0e16241b583d9073900760068a25161200740fa8b1507660ee4170401d801a2c2451280070b0e16242c5821d077606a463c83d5029e004c11b826a801b161c2c285890b1600d400e801f0019007600e8b16806b001c2e58e391cfd00761bb85c90b8e007401a804310ce00fa00ec007003a087451283b1077a0b82021c5870b0a16242c58035003f07dc0c6837f07ea0b8200ec3770b0a07d400e8067007e007c59d80830085007e7408453181100760fa8007003a007c036852b007e028c57b8a25162a2934570823b0aa60282051c5870b0a16242c581f7031a0dfc021c15305c100fe00385cb014500d600385cb001a38e43de401f800e172c2e3862d04b500362c385850b12162c006401d86ee17242c385cb0b0a16242e3858b07e22cec0418b0b05c2114c3de800d83ee06341c18226800f003400384f900850036003803f003a0cf417085870b12162c0fc81ef0106287c1ca809b14620f541f281fd0946284c24b8a1d006a352406981350ba22852003c00703f6001c01f81f9146d001e01f801d067a0b8419b85870b0a162c003800d146e083c58a8097003e0a1c16b83a9056620ca00fc33d05c20cdc2c2858b003e03c2006c33d0b0e161428e4007800e00fc00e800d0b0e1614065821104262894510809701ea0a1c14582b1058a0b0450c8af5145103d604b803f067a0b842c385850b12162c05c81f7031a0dfc515809b0bbe091404b803f066e0b141608a190e4628a2065c5690aca13ca003c0cb067a161c2c2800701ea084c5a640f5807e28ea065c33d0aca161463a81fb063901be2c28e10807f04fc0fd8211040e007419e82e1066e161c2c285890b8e162c1d8803f15762ca45868ad3005e0e5404d809708b20f54135849714aa1694382806f01ea2a0416280cb0e06043c0c181f714d60dd409d40cb80ae16242c58aa50236032c50b406f892e162c586809700ae17242c4817b154a12943bb806f019704d439f403f867a0b841d8813f0422081c27c801d001a09d42c385850b12162c16f80cb1cae0f54135803f050e053c0fb80b9031a15546f286c0829f2c241f28a4c827f007419e82e10b0e1624015839507aa04fc5a083e504d6296209fc33d01d30ecc170402b80ae020c09f401d867a0b842c385890b1608dc00e8013040a31e4103808c803b08dc00e803f00550376018802f156d00fe01f80af001a0cf417085870b96162406e821105be099c065872f03fa05f472b835f092e153459381650236070402680e914260ec452940e98b0e162472b81c1009a0b846c7813514660ec455b87771545037603e86bd011b053c041c3af076628aa03eca590766284a01fc33d0b0e15a42b28585042607e4279807d007e001c52c403f807e0c1a03ec5650ad213cc19e85870b0a001c59d402b8056084c0fc8b410087) (q (ReplayFast.packedGroup 6 0x3041b7816106521b3c34e86750cbe1b3405f800d0036027400a80b90956175c69987f6802b0dbc0b083290d9e197c00d8675017e027400680150876177c3f0816106de0ca43678675023e36fc19880bf087636d42f18098802b058419486cf0cbe0dbc00d8dc1019a005434782cf05c2003463e84c50bae263c18080f300d6046a00dc01b0bc2112c0ac40158222005200dc16106521b3c34782cf05c2003463e832e802b006c0b082cf06de030400a8023017e1314007839b045e0a8c082401b82c20054007801b00420b3c19486d30d121b3c33080bf0a86030c2078377022a390460c81ad060203bc260812f02ba0b6c0fc820100c1005602b801506ee058416782e106521b4c3448661076d00560b083290d9e1a3c16782e1001a31f4060836f0cbe1aac33080bf0a8600540d68041037e2dd46db80c31205005605f803f010204c405f8161057e198419486cf0cbe0dbc16782e10182020418080c500fe1a3c0068c7d0a8616c400a8269042e016414e8301098a041c1e7851c80b3088400682a306521b3c33a80c300b100560b082cf060202fc03d808100fe0ca4367868f05c231f41b7865f0d56198415f8543046e02140658201002a066c05a8cfd1882327c1bc8381016d02d651e8d950ef218f425683810c9217bc1128dc1024202d40838c5e81970c046258cad042e079c0ef8115018632f409b86f0818b07e4109801519b2348c6258cad033606dc1bc80b7816e190a01fc36f0546058433080c5090a11f4240803e818b02fc16780c10a8630dc0b083290d9e1a3c170800d18fa16c449b83891255030e240886702b501662eb8058818316c40608e1080c3120418082e1043e015c030811102b60ddc1db40c18b7a02fc032852081070c9c2428082817f0d1470781230cc2025c19486cf0c3a0dba05cc59305dd02ce28082a480d710fc0358661012e02cc21d810b007d02ce2d8818102fd02c61bd82e0807b00f41938e10807b0b9404b8e11005b060c22983c9046211fc0b2815d007a00b440a40658a8611f403240ab8e86017a03bc0c300ed028e0b182e081431f7c3db82850f49026649780a108aa0262050c5e5125902766db8dc1035a027204cc92f0bbe24c2003c007056d025600381a0811b001c6c44083800e069203ec0070f3d01de003830e80eb001c0c2406f800e397a036c00715d101960038d5e80bf001c2e9405b800e160a021ce0f00d6010c01a810b064e05e4242853f04b216c42eb85df174e27bc0a483c51a9a353c6b0891b0af607942da81190d9d016643987db188a241a021c06b02f2096401a810b0b62010c1c88519019a239c2da86cf0cbe175c2ef8ba7188e23ba021c06b04b200d4191403f8b6217845b4820916d500f6003879f06ce0c9c118818905320a7c1e4862f0dfe12940888318806b042c0cb4033889604a2017c007031235dc192854306360904040868119ea367c10182348057092c0e540258a060b8200fc44705c100761bf82e0801b059c006401987060b24175400d803200344ea401988aa073c4e7400d8bae0502003c01f000e045401a400b81561002003c01d000e0c4c0154007804a001c006802f003a0b8400c8215043a13e428a82e100be002c00385cb0f2239fa005c6070cde06b42c385850b16179c58681f703c637e435986670066010c1798291055a0a442c585850b0e07dc2c4808f0656002a019c58b0b0a21942ec821a804b00940198035800e091c037403386260074015c33f05c1009608b85850b162e04003800d005e0074170803d0032161c10a821d035a13e428a80250172005402f86090bda09fc13e82370bc627f40f6803f0952064c0a681d8804b2c342c2858b1702001c2c38589012e02c404a812307460acc148879705a900760068a31001a00741d88b28803b003400c8ad3075a17242c385850b12171c2c5839501360ecc5a0851d09c200ac63c804f004a0dac00983ef02d209342e88aeb003a29aa015c5870b0a00345a0851d09c2006456985ff1575007632c822d1b4d006600e800d000e161c2c2858b005e2bf402c8b4100ea00ac00c82e5006a00cc0da823913fa2bac13b8aaf05f624f2019c007001a00bc00e8059168200640f885cb0b8e00cc02d82568033003400e802f00b2001c10f8b0d012e006202cc00715fa161c2e585850b8e14740ff81f5075a2c3455d8605012e182455785ed15d6095c11c8279069a016202dc301155d00ce2c38585005600ca02cc5870b0a162c0fb833b0087114c0b6403f8b0a161c4fe85c90b12171c2c58deb12ca2c241f980da803307c40ce81f5003a001c2e58585003218ac0a18e0f017d0076006801d1682139c5a1403d801a001c57e401d801a001c57e84f9001a001c2c385890b1600bc1d982e10782078400e821f1bd608dc02f86030c1a2cd41b585a50bba17ac52a401d85ca003427c83b305c20f0400385870b96171c0f880350c0a180c59a860d06d6169452a825f00ee1f0c1ea8135168a007464b4035957607c4586402f801a28c2015c5690b8e198409381cd01ed00760dc851f09f2161c2b285850b12162c032823f050200cc2968a62801b007427c800d000e087c00fc31300dd0076006801d00560eb41dc83bd003e2cbc51b805b0c021a14017842b0dae138436f8b4c805f00ac00e83c3077a2d1a015c01d0056) (ReplayFast.packedGroup 6 0x336a020c03d00120c9c1af8365007e003e007832706be0364063403f814a021c711800f008a00bc1fc803f012e017201fc001088a0a5a01ec45700010026000845700021214193835f007a1bfc088815d1cc211540398063007e0f7c004403f80021214193835f007a1bfc088815d1cc21154039806302662b241f68008807b00f419383c8807b000419383650e8a07ec103817706be099403c8069008d00d639680008067000417185170ae21052017c455000100b60a58000804f17643d740238fda1ecc0ab87be803719141b140198e9e0fe200ac0db1769003669d8bb301ae34c2004cbb301b634c2000c733024a02640008e1113de00542ec850d012e010c0068051087e002402440158002176400682a3188627bc028808d1c7a199434a843f1bee006a006ce11074a38441938001001a27bc189843f08a6176402480d3013a0b1c016400d801a27bc00a8e11064e0004014803d06260abc229802d0cc6032c01386a716ea1e4a006c0f1002900064f7800118863844014847d02162e0400c80bb0a7e0194020800d04520c9c0a481891a9a353c3c983c50af6022411180230f1e0bb41bb833104060792011c32705ca025c016400d9c22042c5c08c4300d6003404b8e11006a310c02f843f00b1003629f80410176019423e80291b821974339802300fe00bc02780bf01821e4c190800c805f101c174402380522f9200cc00102163844621843f0082006403f8b81052614340594019802a2e04014802f064e00f40c4808300ca023c0208793044607a460782ec8003042c70889ef0a1a38444f7806d0abe15745c080190052310c03d8001035a0ab4332869501de107a000cb811c22000404e84af0f2608a40738475011600fa000ce1106262e040c88e4d0e12173c0c780230066388c2298001007f1cec01f406d970227bc0368e1100be01ec621843f005201fc22980b1025901b61498040803338444f78029188601ec00a808500da042c5c0808f0032316c1cf406d9c2214344f7404f896a16f40618ae3037a1a940d380a6800f0c0c26a804f0a26001a027c04f0216150c22784a6800f0c0c26a804f012e0c1451385a7000e15fc0364007860a025c18184d5144e001c02785a700ed001e003830303ea02e40df878d0d49001e18184d503ea025c1828a270b4e03442c0800703760c9405b80b481a30c0c26a804f012e0c1451385a700db113c03640ab9a5603a45ce40a7817e04e200cc383055a316c3328695003102360538b8480fb2d8c0748c5680c303440d3823280bb347c06d8b9c807f01ec035808d03e60192019c16505e237ec1d183310066030402e805101320c7c03e40338662017401f80330092112c004403f8052112c01f8c4280b3026419c8029007f02ac00d8405083a1a3436e85d4801302ac0308059170a0a542028e110052042c229803f083a0dcc3468697036a06cc0d786730d3217e4333842d188e038c06980dd058600246f484b080fb10e4621402988aa042c5d3802900fa033c02840a7807e033c019407d8896310a014c0cd1c3e11fc0c48063094a01f421f802880fb09ec31d4029819a387c23f818900c6129405383a5026a0d3424b807d07d238bc043802901ee025c17d8177061a32fc0b98ba081ef033470f847f0312018c25283a500fa0fa471781dc81eb33140748b8281e73044686823f19a903c60da8d8681df114c05840e5876e0b8206ec3a105c1036e1d882e081af0ed417040d387520b82065c50905c1031622d812e801b11ac00640c3878e0032060c487001902fe208800c811316fc006406780ce022205cc5a704a902de19286e281130b2c04440b585fa0d5200ac01502a9017600a805c816700541844001802a0002055c01505b1027600a81ec81330054137408f802a343a046c0150f2d021600a80da81030054179407f802a271a03dc015130501ae00a87f880cb005441f4061802a210a02fc0151421016600a891c809300544e54043802a23c2020c015123100fe00a889c806b00544764033802a1ff2011c31305f1006e0248015851214842eb85df0046010c0d6836f003635844778c630cce1b5418b801512361f1c1b7801b1c1e08a43fd86af1069008e00a836f00360ca4367865f0bbe246c6db81ad02020ad41708a07087e0ea44e44015802a1e6a00fc5b30fb1006e04b8034802b005404b8160802b005405f803f0372007c1d2801a803f00cc011401b8046005401f81b9090602fc19683290d9e1aac046801b004630ec290876d003d00fe0d6803f017e008c16e81ad0036008c1ba866106521b3c35584cf06fa0b8422383750cc20ca436786ab0996157c32f810b055100fe085812702c20ca436786ab0cbe02ca011c1610f8e0ca436786ab0cc2005405f8e0f00360bd40d683a50371006e0a28015802a11dc2df80bf0a8602ac011801b0182177c4e240238036005423b85bf06de0a8c0b083290d9e1ae43558661017e150c2558b75035a13242f1805f064a0bdc04c401b8bae005405f801b0b7e178c2f0815900ca23ea00dc16106521b3c34782cf05c22f6c2c9801508ee16fc1b7865f0d561b3433080bf0a860a4c6e080cd003612ac3bc85e30bf20ddc201849900be0c94047401b82c20ca436782cf05c21a3c5ed801508ee030405f85430b7e16c42f1805f064a023c2258932802b))) (q (ReplayFast.packedGroup 6 0x2e0008007001200b428b82e30ae2002c1bb800d00261fec47780291309004e0008445002300d401785e513ce034c4de400d800200d400583770a2e000c08a80070e6a0f5445481c5035a00342f2802a801b00bc1ea83f90006043c08a801300f9002e0008517088a001c0178009005a00fc00881ad0162003407d841680070004222801500060ddc00580b1003a005c2ed801113fd005e2f28014802300040038009005a145c019803f0fa625ec46381ad1031002e39a802f13e5000e39a802f13e6000400a8445006a002400185e50851000e0008015000611140038035005a03ec14885e511c6034c46840038002014c22280070e6a00d4004802d0216002c00185170cb600442108d69003e0a9c05040118d261a9c06987e1066a1f7a001c001001606b40178035001200b42dd857100060a9c21080210d26004434480570222039401b80a28007001c01a873500320714001848f00b9002e0d6802d019e002c00c80170042004200bc001005a033c00582ab0ac21c3c34b86670ab61a3400a8053000e00d428b85e500622372005c001005a1c3c3498689019e0094011858d0b760b8c27c81ad01ca015c0058017000631fa00bc0fd0006313a005c00100a6111400380350012042c39a834d0136148c2e8801b02360a2c0fd8e030e46005c0054025800200b406781ad005e00d407080270b7615c40088111004a00de26c803f0f160b4c2a48c58804b0004016870f0d261a9c00a8053088a00d401280368023001c01a8009023600440e2403783a2074c19a8038804f0004070802d0e1e1a4c2fe8689035a00540298445000e00d400484f90a2e039402b811b0022006c13a80250aaa074a012c68d000e00bc01a802d080a2e7c2f2803080470004016870f0d1a1a6400a8445004617940e94023880a10b2010c0fd020e009a00ac00100a6008428b802f0e6a00ec0078007006a00240118027002207140d6802b06ee02c401983f912fa25fc012801480570004004802f0fce1cd401d8445000e00d401680fb05220242010c001005e1cd401d8445006a0082013c00300f9008e00084450222000401787350076014c01a80270a2e00860108022804f015c0178035004e00ac3d04027805e1cd401d800f084210741bb801d080a009c4d9402b805e1cd401d800f006a1a4c344840d004a315c07283f906ee00740698033136500a6148853f18d203ea013c0010b7615c401f84d7040a06aa011c007005e0024016873500761f9c46c89df13720e6441840218bb2279c4f089bd003a066200cc0030012014c3d48107022200d41a68c49197231ec608800f027a05ac31a85f31a2a176c06987f4800f0004004834d057e025c3a2875f000600640108027000e32e40118107042608343d48c7b182203cc305402399722e7408d86bf0e99001e00080070ebe000c04b8022804f0004003875f0006025c0298023822a0172003c0010ebe000c04b8b0f0cfe002439a839500460c943238053050e150c15c80ff022a001c12f4023804600842f2800e804700043af8097088a00d41bb80210e8a13e433f8009005a042c39a825d019e008c3d54021800200643af8003012e312200cc0010ebe000c33f80970012042c39a873f009a000422b811100b9004e004802d0e6a26a406787fa801f00a4004802d0e6a00ec06787e68007000c0568620800700bc001800e8017094c5f785051c8a0b04320866f0101000e00083f900060b4c1f0885b07b20f940398009012e169c3a2800b0542191c0fe83630032143c268830b0d4a016c0b78013019204aa00cc36300121cd404d852302562b1c00c40138012042c39a801909aa134408e80bd0cf2004a00cc00902161cd404d85230ba2396c33c811d0025000e00580010e5a000400185a7001f100405782fe8007000c0fe8e288007000c0fe81aa80070004004805307f200cc2dd84f9003201cc1f88401007a024c057819509220a3c1a58097001e030c0308021042a04740eb82d103be000c261805b017e046c066802b004e07aa015c02d0e6a203c4108be51051009e2ec824910750086029800902161cd4075861f00421c04009c0270f55003e1a5809706ca0a3c029810b005601bc0078041002600da020c09700a600240858095009600843f387010bb61eba007c00100a616ec0048215023a000c08d80cd0082176c007882a808300b439a880f0e3a2082015c57d06e200dc015829a80330fe41f383e91812006201ec0c501da030c03a40218456036c3b7401182161cd4008802101bd00c60da883b18e62022007c0010e6a00ec01687a71062033c396851b105a0074263400983020022006c2930522228a004c009007a00bc1fc8001064e0d9401e8031040a00241278041001e111404b8287040e018c18880d5026a003439a834d11521e3407a8bad01d217ec60e4041864e0d94018803d040a081c0554031864e0d941438009064e0d7c1b28265006238bc0548111028e0154034809e807f000414185ba8063000401e87350e5a00c428b867f038a123c0c34031808200f4004802f07f20c9c1af8365007e1cd41ca805d00021114017872d026a00b41a68097062203f4021804500622a9c5f98cb103b606d45cf4045812e2d6c5c58b6d170612f40b58aed0c6a08f43368b9501022abc1628b9080870d345d48cc1070a) (q (ReplayFast.packedGroup 2 0x19c005810f088a001c017802d0022176c00787e711b220c4002829100e20dcc4bf81ad0d95004601782cc801b0004222802f001a090c006800b080a176c003802f006a00b400789df11b2279420e8c730d1900362ec800b800211140088001001611140038035005a23bc50389ff13920a442cf801d07d5) (ReplayFast.packedGroup 1 0x303760002001c001062a000422b802f0e6a27cc00585d90002003417185710a2e0724001818b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21310 : (runProg 6 (evenMask 217) (s21310,get4 s21310 0) p21310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h35 h39 h64 h76 h84 h93 h99 h108 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u103 := (R u39 Z1977 39)
  have u40 := (R u39 (R u35 (R u7 Z1984 7) 35) 39)
  have u37 := (R u39 (R u35 (R u7 Z1990 7) 35) 39)
  have u47 := (R u39 (R u35 (R u7 Z1995 7) 35) 39)
  have u55 := (R u39 (R u35 (R u7 Z1996 7) 35) 39)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s21310 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5206,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1006 84),(R Z5862 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6961,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3351⟩,⟨⟨Z293,Z5399,Z293,Z293⟩,⟨(R u84 Z1209 84),(R Z6214 u40 40),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2391 126),(R Z7269 u47 47),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3620⟩,⟨⟨(R u76 Z578 76),(R Z5544 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6526,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2671,(R Z7649 u47 47),Z2671,Z2671⟩,Z4248⟩,⟨⟨(R u76 Z796 76),Z5741,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1728,(R Z6787 u37 37),Z1728,Z1728⟩,(R u121 Z2963 121),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5276 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5978,Z1023,Z1023⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7054,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u71 Z361 71),(R Z5429 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1282 u93 93),Z6316,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2491 108),Z7334,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3739⟩,⟨⟨Z618,Z5596,Z618,Z618⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6592 u47 47),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R (R Z2740 u37 37) u54 54) u55 55) u61 61),(R Z7745 u47 47),(R (R (R (R Z2740 u37 37) u54 54) u55 55) u61 61),(R (R (R (R Z2740 u37 37) u54 54) u55 55) u61 61)⟩,(R Z4360 u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z5780 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 Z1767 35),(R Z6847 u55 55),(R u35 Z1767 35),(R u35 Z1767 35)⟩,(R u57 Z3034 57),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5311 u120 120) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6032,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2276 108),Z7108,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3503⟩,⟨⟨(R u65 Z424 65),Z5452,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R Z6400 u55 55),Z1346,Z1346⟩,⟨(R u121 Z2551 121),(R Z7463 u40 40),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3827⟩,⟨⟨Z686,Z5645,Z686,Z686⟩,⟨(R Z1600 u93 93),(R Z6682 u40 40),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u126 Z2816 126),(R Z4466 u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z5808 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1867 u99 99),Z6889,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u126 Z3197 126),(R (R Z4978 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5347,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u71 Z1158 71),Z6120,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2320 u37 37) u46 46) u61 61),(R Z7183 u40 40),(R (R (R Z2320 u37 37) u46 46) u61 61),(R (R (R Z2320 u37 37) u46 46) u61 61)⟩,Z3566⟩,⟨⟨Z493,(R Z5498 u127 127),Z493,Z493⟩,⟨Z1391,Z6454,Z1391,Z1391⟩,⟨Z2613,Z7578,Z2613,Z2613⟩,Z4056⟩,⟨⟨(R u71 Z748 71),(R Z5692 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u128 128),Z6733,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u57 Z2947 57),Z4596⟩,⟨⟨(R u84 Z947 84),(R Z5842 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1961,Z6919,Z1961,Z1961⟩,(R u64 (R u62 Z3276 62) 64),(R Z5026 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5219 u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1010 84),(R Z5868 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2095 57),Z6974,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨Z297,Z5403,Z297,Z297⟩,⟨Z1222,(R Z6232 u55 55),Z1222,Z1222⟩,⟨Z2431,Z7293,Z2431,Z2431⟩,Z3656⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5552 u93 93),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u76 Z1432 76),Z6538,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2678,(R Z7662 u40 40),Z2678,Z2678⟩,Z4306⟩,⟨⟨Z800,Z5754,Z800,Z800⟩,⟨Z1743,(R Z6800 u37 37),Z1743,Z1743⟩,(R u126 (R u121 Z2997 121) 126),Z4704⟩⟩,⟨⟨⟨Z35,(R Z5284 u127 127),Z35,Z35⟩,⟨(R (R Z1049 u5 5) u23 23),Z5994,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2187,Z7060,Z2187,Z2187⟩,Z3443⟩,⟨⟨(R u71 Z366 71),Z5433,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6342,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2509 57),(R Z7357 u40 40),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨Z629,Z5615,Z629,Z629⟩,⟨(R u126 Z1544 126),(R Z6610 u40 40),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2758,(R (R Z7760 u40 40) u47 47),Z2758,Z2758⟩,(R Z4372 u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R Z5787 u120 120) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u35 Z1773 35),(R Z6858 u40 40),(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u121 Z3058 121),Z4932⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5317,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z6056,Z1105,Z1105⟩,⟨(R u108 Z2280 108),(R Z7132 u40 40),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3519⟩,⟨⟨(R u65 Z431 65),Z5464,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1367,Z6412,Z1367,Z1367⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7496 u40 40),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3840⟩,⟨⟨Z700,(R (R Z5651 u120 120) u127 127),Z700,Z700⟩,⟨(R Z1604 u127 127),(R (R Z6706 u47 47) u55 55),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z2872 u103 103) u120 120) u127 127),Z4492⟩,⟨⟨(R u84 Z903 84),(R (R Z5815 u120 120) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1914,Z6893,Z1914,Z1914⟩,(R u126 Z3205 126),Z4992⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5361,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z6138,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2342,(R Z7210 u40 40),Z2342,Z2342⟩,Z3572⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5503 u120 120),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1398,(R Z6472 u37 37),Z1398,Z1398⟩,⟨Z2652,(R Z7591 u37 37),Z2652,Z2652⟩,Z4108⟩,⟨⟨Z758,(R Z5697 u127 127),Z758,Z758⟩,⟨(R u35 (R u1 Z1663 1) 35),Z6756,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,(R u121 Z2951 121),Z4644⟩,⟨⟨Z958,(R Z5847 u120 120),Z958,Z958⟩,⟨Z1966,Z6932,Z1966,Z1966⟩,(R u64 (R u62 Z3280 62) 64),(R Z5041 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5244 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1014 84),(R (R Z5872 u120 120) u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u121 Z2121 121),(R Z6996 u40 40),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3376⟩,⟨⟨(R u71 Z320 71),(R Z5409 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z6260,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2451 u103 103) u127 127),Z7299,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3710⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5567 u93 93),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u76 Z1436 76),(R Z6558 u47 47),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u84 Z2696 84),(R Z7696 u55 55),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4316 u93 93)⟩,⟨⟨Z808,(R Z5765 u120 120),Z808,Z808⟩,⟨Z1755,(R Z6813 u40 40),Z1755,Z1755⟩,(R u57 Z3020 57),(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5295 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1073 u93 93),(R Z6010 u40 40),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u108 Z2221 108),Z7072,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3469⟩,⟨⟨Z386,Z5438,Z386,Z386⟩,⟨Z1319,Z6362,Z1319,Z1319⟩,⟨Z2530,(R Z7406 u40 40),Z2530,Z2530⟩,Z3782⟩,⟨⟨(R Z650 u93 93),Z5623,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1553,(R Z6626 u55 55),Z1553,Z1553⟩,⟨Z2767,(R (R Z7809 u40 40) u47 47),Z2767,Z2767⟩,(R Z4416 u93 93)⟩,⟨⟨Z873,Z5794,Z873,Z873⟩,⟨(R u35 Z1822 35),(R Z6872 u37 37),(R u35 Z1822 35),(R u35 Z1822 35)⟩,Z3071,Z4947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5324 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,Z6068,Z1119,Z1119⟩,⟨(R u108 Z2285 108),(R Z7149 u47 47),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3531⟩,⟨⟨(R Z461 u12 12),(R Z5478 u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1378,(R Z6428 u37 37),Z1378,Z1378⟩,⟨Z2589,(R Z7511 u55 55),Z2589,Z2589⟩,Z3861⟩,⟨⟨Z704,(R Z5662 u127 127),Z704,Z704⟩,⟨Z1614,Z6714,Z1614,Z1614⟩,(R (R Z2877 u103 103) u127 127),(R Z4512 u127 127)⟩,⟨⟨Z908,(R Z5822 u127 127),Z908,Z908⟩,⟨Z1922,Z6899,Z1922,Z1922⟩,(R u126 Z3209 126),(R Z5001 u127 127)⟩⟩,⟨⟨⟨Z267,Z5380,Z267,Z267⟩,⟨(R u71 Z1174 71),Z6164,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2347,(R Z7222 u40 40),Z2347,Z2347⟩,Z3586⟩,⟨⟨(R u76 Z525 76),(R Z5508 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1416 u20 20),Z6486,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R Z2662 u99 99),(R Z7607 u40 40),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z4204⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5705 u120 120),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R u65 Z1703 65),(R Z6763 u55 55),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2955 121),Z4660⟩,⟨⟨(R u84 Z998 84),(R (R Z5851 u120 120) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1975,Z6938,Z1975,Z1975⟩,Z3320,(R Z5048 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5255 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1019 84),Z5962,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2136,Z7001,Z2136,Z2136⟩,Z3415⟩,⟨⟨(R u71 Z327 71),(R Z5415 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),Z6294,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2481 108),Z7322,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3716⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5584 u93 93) u120 120),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6568 u55 55),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u84 Z2708 84),(R Z7736 u40 40),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z4340⟩,⟨⟨(R u1 Z823 1),(R Z5771 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z6834 u40 40),Z1761,Z1761⟩,(R u57 Z3030 57),(R (R Z4728 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5302 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,Z6024,Z1077,Z1077⟩,⟨(R u108 Z2269 108),(R Z7081 u55 55),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3489⟩,⟨⟨(R u1 Z398 1),Z5444,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R Z6378 u37 37),Z1338,Z1338⟩,⟨(R u121 Z2542 121),(R Z7448 u40 40),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩,⟨⟨Z654,(R Z5637 u127 127),Z654,Z654⟩,⟨Z1566,(R (R Z6664 u37 37) u47 47),Z1566,Z1566⟩,⟨(R u126 Z2803 126),(R (R Z7842 u37 37) u55 55),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4452⟩,⟨⟨(R Z887 u20 20),(R Z5799 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1855 108),Z6885,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u108 Z3117 108),(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z5341,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1125,Z6094,Z1125,Z1125⟩,⟨(R u108 Z2289 108),(R (R Z7166 u40 40) u55 55),(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3548⟩,⟨⟨(R u76 Z477 76),(R Z5491 u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1386,(R Z6440 u47 47),Z1386,Z1386⟩,⟨Z2608,Z7529,Z2608,Z2608⟩,Z3868⟩,⟨⟨(R u71 Z740 71),(R Z5686 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,(R Z6725 u37 37),Z1638,Z1638⟩,(R u57 Z2940 57),Z4564⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5837 u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1951,Z6905,Z1951,Z1951⟩,(R u64 (R u62 Z3266 62) 64),(R Z5018 u120 120)⟩⟩,⟨⟨⟨Z288,(R Z5387 u120 120),Z288,Z288⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z6190,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u126 Z2384 126),(R Z7245 u47 47),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3594⟩,⟨⟨(R u76 Z574 76),(R Z5519 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1422 84),Z6498,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2666,Z7634,Z2666,Z2666⟩,Z4228⟩,⟨⟨Z788,Z5715,Z788,Z788⟩,⟨Z1715,(R Z6774 u40 40),Z1715,Z1715⟩,(R u121 Z2959 121),Z4668⟩,⟨⟨(R u84 Z1002 84),Z5855,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6947,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3325,(R Z5054 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5212,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),(R Z5863 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2083,(R Z6968 u47 47),Z2083,Z2083⟩,Z3352⟩,⟨⟨Z294,(R Z5400 u120 120),Z294,Z294⟩,⟨Z1210,(R Z6216 u40 40),Z1210,Z1210⟩,⟨(R u126 Z2393 126),(R (R Z7278 u37 37) u40 40),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3633⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5547 u93 93),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u84 Z1429 84),(R Z6530 u55 55),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2672,Z7650,Z2672,Z2672⟩,(R Z4250 u127 127)⟩,⟨⟨(R u76 Z797 76),(R Z5750 u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1729,(R Z6788 u40 40),Z1729,Z1729⟩,(R u121 Z2964 121),Z4686⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5279,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z5982,Z1032,Z1032⟩,⟨(R u108 Z2164 108),Z7055,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3427⟩,⟨⟨(R u71 Z362 71),(R (R Z5430 u93 93) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1288,Z6318,Z1288,Z1288⟩,⟨(R u108 Z2498 108),Z7341,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3756⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5605 u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u126 Z1539 126),Z6594,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7746,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z4364⟩,⟨⟨(R u65 Z847 65),Z5781,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u35 Z1768 35),(R Z6850 u37 37),(R u35 Z1768 35),(R u35 Z1768 35)⟩,(R u121 Z3046 121),Z4924⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5312 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6042,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z7113 u40 40),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3505⟩,⟨⟨(R u65 Z427 65),(R Z5461 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z6404,Z1347,Z1347⟩,⟨Z2556,(R (R Z7478 u37 37) u55 55),Z2556,Z2556⟩,Z3829⟩,⟨⟨Z689,(R Z5647 u120 120),Z689,Z689⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6686 u40 40) u55 55),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u126 Z2818 126),(R Z4468 u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z5810 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1902,Z6890,Z1902,Z1902⟩,(R u126 Z3198 126),Z4979⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5349 u120 120),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u71 Z1161 71),Z6122,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2332,(R Z7185 u47 47),Z2332,Z2332⟩,Z3568⟩,⟨⟨Z509,(R Z5500 u120 120),Z509,Z509⟩,⟨Z1392,Z6460,Z1392,Z1392⟩,⟨(R u35 Z2623 35),(R Z7585 u47 47),(R u35 Z2623 35),(R u35 Z2623 35)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u71 Z749 71),Z5693,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u128 128),(R Z6743 u40 40),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4600⟩,⟨⟨(R u84 Z948 84),Z5843,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1962,Z6922,Z1962,Z1962⟩,(R u64 (R u62 Z3277 62) 64),Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5220,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1011 84),(R Z5869 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u121 Z2115 121),(R Z6981 u55 55),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372⟩,⟨⟨Z298,(R Z5405 u120 120),Z298,Z298⟩,⟨(R u84 Z1225 84),Z6244,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2440,Z7294,Z2440,Z2440⟩,Z3675⟩,⟨⟨(R u76 Z583 76),(R (R Z5556 u93 93) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1433,(R Z6546 u37 37),Z1433,Z1433⟩,⟨Z2680,Z7688,Z2680,Z2680⟩,Z4308⟩,⟨⟨(R u76 Z801 76),(R Z5758 u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1744,(R Z6801 u40 40),Z1744,Z1744⟩,(R u126 (R u121 Z2998 121) 126),(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5292,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u93 93),Z5998,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2189,(R Z7067 u55 55),Z2189,Z2189⟩,Z3445⟩,⟨⟨(R u71 Z367 71),Z5434,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6348 u55 55),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2512 57),(R Z7359 u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨(R Z646 u93 93),(R Z5616 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1545 126),(R Z6612 u40 40),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2761,(R Z7761 u40 40),Z2761,Z2761⟩,(R Z4376 u93 93)⟩,⟨⟨Z859,(R Z5788 u127 127),Z859,Z859⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z6860 u47 47),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,(R u121 Z3059 121),(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5318,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z6058,Z1107,Z1107⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7135,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3521⟩,⟨⟨Z436,(R Z5470 u120 120),Z436,Z436⟩,⟨Z1372,Z6414,Z1372,Z1372⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7498 u47 47),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3854⟩,⟨⟨Z701,(R Z5652 u127 127),Z701,Z701⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6708 u47 47) u55 55),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R Z2874 u103 103) u120 120),(R Z4504 u120 120)⟩,⟨⟨(R u84 Z904 84),(R Z5816 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1919 u103 103),(R Z6895 u37 37),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u126 Z3206 126),Z4997⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5370 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6150 u40 40),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2344,(R Z7212 u47 47),Z2344,Z2344⟩,Z3581⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5505 u127 127),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1401,(R Z6474 u40 40),Z1401,Z1401⟩,⟨Z2657,(R Z7592 u40 40),Z2657,Z2657⟩,Z4116⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5699 u120 120),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u65 Z1692 65),(R Z6758 u37 37),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2952 121),(R Z4648 u127 127)⟩,⟨⟨Z961,Z5848,Z961,Z961⟩,⟨Z1968,Z6933,Z1968,Z1968⟩,Z3317,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5245,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1015 84),Z5954,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2125 121),(R Z6998 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378⟩,⟨⟨(R u71 Z321 71),Z5410,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),Z6264,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z7302 u40 40),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3712⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5569 u93 93) u120 120),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6560 u47 47),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u84 Z2701 84),(R Z7699 u37 37),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4320⟩,⟨⟨Z811,Z5766,Z811,Z811⟩,⟨Z1757,(R Z6823 u37 37),Z1757,Z1757⟩,(R u57 Z3021 57),(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5298,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u93 93),(R Z6018 u47 47),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u108 Z2222 108),Z7073,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3470⟩,⟨⟨Z387,(R Z5440 u120 120),Z387,Z387⟩,⟨Z1322,Z6366,Z1322,Z1322⟩,⟨(R u121 Z2535 121),Z7411,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨(R Z651 u93 93),Z5634,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1554,(R Z6628 u55 55),Z1554,Z1554⟩,⟨Z2769,(R Z7810 u40 40),Z2769,Z2769⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z881,Z5796,Z881,Z881⟩,⟨(R u35 Z1828 35),(R (R Z6875 u40 40) u47 47),(R u35 Z1828 35),(R u35 Z1828 35)⟩,(R u64 Z3089 64),(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5325,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,Z6070,Z1121,Z1121⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z7160 u37 37) u47 47),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3545⟩,⟨⟨(R Z462 u12 12),Z5479,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1379,(R Z6430 u40 40),Z1379,Z1379⟩,⟨Z2598,Z7512,Z2598,Z2598⟩,Z3862⟩,⟨⟨(R u71 Z733 71),(R Z5669 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1623,Z6715,Z1623,Z1623⟩,(R u64 Z2896 64),Z4528⟩,⟨⟨Z909,Z5826,Z909,Z909⟩,⟨(R Z1923 u103 103),(R Z6900 u55 55),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R (R u126 Z3210 126) u128 128),(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5381 u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u71 Z1175 71),(R Z6168 u55 55),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2377 126),(R Z7235 u47 47),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3589⟩,⟨⟨(R u76 Z529 76),(R Z5514 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z6490 u55 55),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R Z2663 u99 99),(R (R Z7622 u37 37) u55 55),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z4216⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R (R Z5706 u120 120) u127 127),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u65 Z1704 65),Z6764,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2956 121),(R Z4662 u120 120)⟩,⟨⟨(R u84 Z999 84),(R Z5852 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1976,(R Z6941 u40 40),Z1976,Z1976⟩,Z3322,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5256,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1020 84),Z5964,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7011 u40 40),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3417⟩,⟨⟨(R u71 Z328 71),(R (R Z5416 u120 120) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),Z6298,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2485 108),(R Z7329 u47 47),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3733⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1461,Z6572,Z1461,Z1461⟩,⟨(R u84 Z2712 84),(R Z7738 u47 47),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4344⟩,⟨⟨(R u1 Z825 1),(R Z5773 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,(R Z6842 u37 37),Z1762,Z1762⟩,(R u57 Z3031 57),(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5304 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z6026 u55 55),Z1079,Z1079⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7090 u40 40),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3498⟩,⟨⟨(R u65 Z418 65),Z5445,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R Z6382 u40 40),Z1339,Z1339⟩,⟨(R u121 Z2544 121),(R Z7450 u47 47),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3805⟩,⟨⟨Z657,(R Z5640 u120 120),Z657,Z657⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z6666 u37 37),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u126 Z2806 126),(R (R Z7846 u40 40) u47 47),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4456⟩,⟨⟨(R Z888 u20 20),Z5800,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1856,Z6886,Z1856,Z1856⟩,(R Z3119 u128 128),Z4964⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z5342,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1126,(R Z6100 u55 55),Z1126,Z1126⟩,⟨Z2295,(R Z7170 u47 47),Z2295,Z2295⟩,Z3550⟩,⟨⟨(R u76 Z478 76),Z5492,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1388,(R Z6446 u55 55),Z1388,Z1388⟩,⟨Z2610,(R Z7541 u40 40),Z2610,Z2610⟩,Z3875⟩,⟨⟨(R u71 Z742 71),Z5689,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,(R Z6726 u40 40),Z1640,Z1640⟩,(R u57 Z2941 57),Z4584⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5838,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1953,(R Z6912 u40 40),Z1953,Z1953⟩,(R u64 (R u62 Z3267 62) 64),(R Z5020 u127 127)⟩⟩,⟨⟨⟨Z289,Z5388,Z289,Z289⟩,⟨(R (R Z1204 u20 20) u23 23),Z6198,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u126 Z2386 126),(R Z7252 u40 40),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3595⟩,⟨⟨(R u76 Z575 76),(R (R Z5520 u93 93) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1425 84),Z6502,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2667,(R Z7642 u55 55),Z2667,Z2667⟩,Z4232⟩,⟨⟨(R u76 Z791 76),(R Z5724 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1723,(R Z6776 u47 47),Z1723,Z1723⟩,(R u121 Z2960 121),(R Z4670 u127 127)⟩,⟨⟨(R u84 Z1003 84),(R Z5857 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2078 u103 103),Z6949,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3326,(R (R Z5055 u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5214,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1008 84),(R Z5866 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2086 57),Z6972,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353⟩,⟨⟨Z295,Z5401,Z295,Z295⟩,⟨(R u84 Z1213 84),Z6226,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2394 126),(R (R Z7284 u40 40) u47 47),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3642⟩,⟨⟨(R u76 Z580 76),(R (R Z5548 u93 93) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),(R Z6532 u55 55),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2674,(R Z7651 u55 55),Z2674,Z2674⟩,(R Z4252 u127 127)⟩,⟨⟨Z798,(R (R Z5751 u120 120) u127 127),Z798,Z798⟩,⟨Z1734,(R Z6790 u47 47),Z1734,Z1734⟩,(R u126 (R u121 Z2992 121) 126),Z4688⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5282 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1044 u5 5) u23 23),Z5990,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u108 Z2173 108),Z7058,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3428⟩,⟨⟨(R u71 Z363 71),Z5431,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1290,(R Z6330 u40 40),Z1290,Z1290⟩,⟨(R Z2504 u128 128),(R Z7342 u55 55),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3763⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5606,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u126 Z1541 126),(R Z6598 u55 55),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2744 u37 37) u54 54) u61 61),(R (R Z7754 u37 37) u40 40),(R (R (R Z2744 u37 37) u54 54) u61 61),(R (R (R Z2744 u37 37) u54 54) u61 61)⟩,(R Z4366 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5783 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u39 (R u35 Z1770 35) 39),(R Z6855 u55 55),(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,(R u121 Z3047 121),Z4928⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5315,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6050,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7123 u40 40),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3506⟩,⟨⟨(R u65 Z428 65),Z5462,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z6406,Z1349,Z1349⟩,⟨Z2560,(R Z7481 u40 40),Z2560,Z2560⟩,Z3830⟩,⟨⟨Z692,Z5648,Z692,Z692⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z6688 u40 40) u55 55),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R Z2821 u120 120),Z4486⟩,⟨⟨Z899,(R Z5811 u120 120),Z899,Z899⟩,⟨Z1903,Z6891,Z1903,Z1903⟩,(R u126 Z3199 126),(R Z4988 u120 120)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5350,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u71 Z1163 71),Z6134,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2336,(R Z7197 u40 40),Z2336,Z2336⟩,Z3569⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5501,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1394,Z6462,Z1394,Z1394⟩,⟨(R Z2635 u55 55),Z7588,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z4072⟩,⟨⟨(R u71 Z751 71),(R Z5695 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u128 128),(R Z6745 u47 47),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 Z2949 121),(R Z4612 u120 120)⟩,⟨⟨(R u84 Z950 84),(R Z5844 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1963,Z6923,Z1963,Z1963⟩,(R u64 (R u62 Z3278 62) 64),Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5221 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1012 84),(R (R Z5870 u120 120) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2117 121),Z6982,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373⟩,⟨⟨(R u71 Z318 71),Z5406,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1232 u120 120),Z6246,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2448 u103 103) u127 127),Z7297,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3707⟩,⟨⟨(R u76 Z584 76),(R Z5557 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6550 u40 40),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2683,(R Z7692 u40 40),Z2683,Z2683⟩,(R Z4310 u127 127)⟩,⟨⟨(R u76 Z803 76),Z5759,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1750,Z6808,Z1750,Z1750⟩,Z3018,(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5293,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1071 u93 93),(R Z6006 u37 37),(R Z1071 u93 93),(R Z1071 u93 93)⟩,⟨(R (R Z2212 u44 44) u47 47),Z7068,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3446⟩,⟨⟨(R u71 Z369 71),Z5436,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6350,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2515 57),Z7360,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3778⟩,⟨⟨Z647,Z5618,Z647,Z647⟩,⟨(R u126 Z1546 126),(R Z6620 u47 47),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2764,(R (R Z7762 u40 40) u55 55),Z2764,Z2764⟩,(R Z4396 u93 93)⟩,⟨⟨Z864,Z5789,Z864,Z864⟩,⟨Z1818,(R (R Z6869 u37 37) u40 40),Z1818,Z1818⟩,(R u121 Z3060 121),Z4935⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5320,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z6062,Z1108,Z1108⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z7140 u40 40),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3524⟩,⟨⟨Z440,Z5471,Z440,Z440⟩,⟨Z1373,Z6416,Z1373,Z1373⟩,⟨(R (R Z2585 u54 54) u58 58),Z7502,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z702,(R Z5660 u120 120),Z702,Z702⟩,⟨Z1606,(R Z6710 u55 55),Z1606,Z1606⟩,(R (R (R Z2875 u103 103) u120 120) u127 127),Z4508⟩,⟨⟨(R u84 Z905 84),Z5817,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u103 103),(R Z6896 u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u126 Z3207 126),(R Z4999 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5371,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6152 u40 40),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2345,(R Z7214 u55 55),Z2345,Z2345⟩,Z3583⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5506 u120 120),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1407,(R Z6476 u40 40),Z1407,Z1407⟩,⟨(R Z2660 u99 99),(R Z7594 u47 47),(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R Z4120 u127 127)⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z5700,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R u65 Z1694 65),(R Z6759 u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2953 121),Z4652⟩,⟨⟨Z969,(R Z5849 u127 127),Z969,Z969⟩,⟨Z1969,Z6936,Z1969,Z1969⟩,Z3318,(R Z5044 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5246 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),Z5958,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2126 121),Z6999,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨(R u71 Z324 71),(R Z5412 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z6272 u37 37),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2453 u103 103) u127 127),Z7318,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3713⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5570 u93 93),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u84 Z1438 84),Z6562,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u84 Z2702 84),(R Z7707 u40 40),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4322⟩,⟨⟨(R u1 Z814 1),Z5768,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,(R Z6824 u40 40),Z1759,Z1759⟩,(R u57 Z3022 57),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5300 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1075 u93 93),(R Z6020 u47 47),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2234,Z7074,Z2234,Z2234⟩,Z3471⟩,⟨⟨(R u1 Z389 1),Z5441,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,Z6368,Z1336,Z1336⟩,⟨(R u121 Z2538 121),Z7413,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3787⟩,⟨⟨Z652,(R Z5635 u120 120),Z652,Z652⟩,⟨Z1557,(R (R Z6654 u37 37) u40 40),Z1557,Z1557⟩,⟨Z2770,(R Z7817 u55 55),Z2770,Z2770⟩,Z4424⟩,⟨⟨Z882,Z5797,Z882,Z882⟩,⟨Z1834,(R Z6876 u40 40),Z1834,Z1834⟩,(R (R Z3095 u44 44) u58 58),Z4954⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5326 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1123,(R Z6082 u40 40),Z1123,Z1123⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z7164 u40 40) u47 47),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3546⟩,⟨⟨(R u76 Z467 76),(R Z5480 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1384,(R Z6432 u40 40),Z1384,Z1384⟩,⟨Z2602,(R Z7526 u40 40),Z2602,Z2602⟩,Z3864⟩,⟨⟨(R u71 Z736 71),Z5670,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1634,Z6716,Z1634,Z1634⟩,(R (R (R Z2901 u40 40) u54 54) u55 55),Z4548⟩,⟨⟨Z915,(R Z5835 u120 120),Z915,Z915⟩,⟨Z1924,Z6901,Z1924,Z1924⟩,(R (R (R Z3237 u47 47) u55 55) u61 61),Z5012⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5383,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1182,Z6178,Z1182,Z1182⟩,⟨(R u126 Z2380 126),Z7238,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3591⟩,⟨⟨Z545,(R Z5515 u93 93),Z545,Z545⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z6492 u55 55),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R Z2664 u99 99),(R (R Z7624 u40 40) u47 47),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z4220⟩,⟨⟨(R u76 Z785 76),(R Z5707 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1706 u99 99),Z6770,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u121 Z2957 121),(R Z4664 u120 120)⟩,⟨⟨(R u84 Z1000 84),Z5853,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2067,Z6944,Z2067,Z2067⟩,Z3323,(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5270,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1021 84),Z5970,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7029 u40 40),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u71 Z330 71),(R Z5417 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z6300,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2487 108),Z7332,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3735⟩,⟨⟨Z599,(R (R Z5586 u93 93) u127 127),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6580 u37 37),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2713 u120 120),Z7739,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4350⟩,⟨⟨(R u65 Z840 65),(R Z5776 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R Z6843 u40 40),Z1763,Z1763⟩,(R u57 Z3032 57),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5305,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z6028 u55 55),Z1082,Z1082⟩,⟨(R u108 Z2274 108),Z7097,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3500⟩,⟨⟨(R u65 Z421 65),Z5446,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R Z6390 u47 47),Z1340,Z1340⟩,⟨(R u121 Z2548 121),Z7451,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806⟩,⟨⟨Z663,Z5641,Z663,Z663⟩,⟨Z1584,(R (R Z6672 u37 37) u55 55),Z1584,Z1584⟩,(R u126 Z2807 126),(R Z4460 u120 120)⟩,⟨⟨(R Z890 u20 20),(R Z5801 u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u108 Z1861 108),Z6887,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z5343,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1127,Z6102,Z1127,Z1127⟩,⟨(R (R (R (R Z2316 u37 37) u46 46) u47 47) u61 61),Z7176,(R (R (R (R Z2316 u37 37) u46 46) u47 47) u61 61),(R (R (R (R Z2316 u37 37) u46 46) u47 47) u61 61)⟩,Z3563⟩,⟨⟨(R u76 Z480 76),(R Z5496 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1389,(R Z6448 u55 55),Z1389,Z1389⟩,⟨Z2611,(R Z7575 u47 47),Z2611,Z2611⟩,Z3880⟩,⟨⟨(R u71 Z745 71),(R Z5690 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u128 128),(R Z6728 u47 47),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z2945 57),(R Z4588 u127 127)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5839,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1954,(R Z6914 u47 47),Z1954,Z1954⟩,(R u64 (R u62 Z3268 62) 64),Z5022⟩⟩,⟨⟨⟨Z291,(R Z5389 u127 127),Z291,Z291⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z6202,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u126 Z2388 126),(R Z7262 u47 47),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3609⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5525 u93 93),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u76 Z1426 76),(R Z6514 u40 40),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2668,Z7644,Z2668,Z2668⟩,Z4240⟩,⟨⟨Z794,Z5733,Z794,Z794⟩,⟨Z1724,(R Z6778 u55 55),Z1724,Z1724⟩,(R u121 Z2961 121),(R Z4672 u127 127)⟩,⟨⟨(R u84 Z1004 84),(R Z5860 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6951,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3335,(R Z5056 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5216,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1009 84),(R (R Z5867 u120 120) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u57 Z2089 57),Z6973,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355⟩,⟨⟨Z296,(R Z5402 u127 127),Z296,Z296⟩,⟨(R u84 Z1219 84),(R Z6230 u55 55),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2428,(R Z7285 u40 40),Z2428,Z2428⟩,Z3651⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5550 u93 93) u127 127),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u84 Z1431 84),Z6536,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2677,(R Z7659 u55 55),Z2677,Z2677⟩,(R Z4260 u93 93)⟩,⟨⟨Z799,(R Z5752 u127 127),Z799,Z799⟩,⟨Z1739,Z6798,Z1739,Z1739⟩,(R u126 (R u121 Z2996 121) 126),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5283,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1046 u5 5) u23 23),Z5992,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u108 Z2177 108),Z7059,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3441⟩,⟨⟨(R u71 Z364 71),Z5432,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1302,(R Z6340 u47 47),Z1302,Z1302⟩,⟨Z2507,Z7353,Z2507,Z2507⟩,Z3773⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5614 u120 120),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u126 Z1542 126),(R Z6600 u55 55),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2757,(R Z7757 u37 37),Z2757,Z2757⟩,(R Z4368 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5786 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u39 (R u35 Z1771 35) 39),(R Z6857 u37 37),(R u39 (R u35 Z1771 35) 39),(R u39 (R u35 Z1771 35) 39)⟩,(R u121 Z3048 121),Z4930⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5316,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z6052,Z1103,Z1103⟩,⟨(R u108 Z2279 108),Z7128,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3517⟩,⟨⟨(R u65 Z430 65),(R Z5463 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z6408,Z1358,Z1358⟩,⟨Z2576,(R Z7488 u55 55),Z2576,Z2576⟩,Z3833⟩,⟨⟨Z699,(R Z5650 u120 120),Z699,Z699⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6702 u47 47),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2864,Z4488⟩,⟨⟨(R u84 Z901 84),(R Z5814 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1905,Z6892,Z1905,Z1905⟩,(R u126 Z3204 126),Z4989⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5351 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z6136,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2339,(R Z7199 u47 47),Z2339,Z2339⟩,Z3570⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5502 u127 127),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1395,Z6464,Z1395,Z1395⟩,⟨Z2646,Z7589,Z2646,Z2646⟩,Z4096⟩,⟨⟨Z754,Z5696,Z754,Z754⟩,⟨Z1659,Z6749,Z1659,Z1659⟩,(R u121 Z2950 121),(R Z4618 u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z5846 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1965,Z6924,Z1965,Z1965⟩,(R u64 (R u62 Z3279 62) 64),(R Z5039 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5234 u93 93) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),(R Z5871 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2119 121),Z6992,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375⟩,⟨⟨(R u71 Z319 71),(R Z5407 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,Z6248,Z1235,Z1235⟩,⟨(R Z2449 u103 103),Z7298,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3708⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5566 u93 93),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u84 Z1435 84),(R Z6552 u40 40),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2694,(R Z7694 u47 47),Z2694,Z2694⟩,(R Z4312 u127 127)⟩,⟨⟨Z804,(R Z5760 u127 127),Z804,Z804⟩,⟨Z1752,(R Z6812 u37 37),Z1752,Z1752⟩,(R u57 Z3019 57),Z4716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5294,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z6008 u37 37),Z1072,Z1072⟩,⟨(R u108 Z2216 108),Z7069,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3447⟩,⟨⟨(R u71 Z370 71),Z5437,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6352,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z7398,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨(R Z649 u93 93),(R Z5622 u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1547 u93 93),Z6622,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2766,(R Z7768 u55 55),Z2766,Z2766⟩,(R (R Z4412 u93 93) u120 120)⟩,⟨⟨Z869,(R Z5793 u120 120),Z869,Z869⟩,⟨(R u35 Z1821 35),(R (R Z6871 u37 37) u47 47),(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R Z3069 u127 127),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5322,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z6066,Z1114,Z1114⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7147 u40 40),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3527⟩,⟨⟨Z459,Z5474,Z459,Z459⟩,⟨Z1375,Z6418,Z1375,Z1375⟩,⟨(R (R Z2586 u54 54) u58 58),Z7503,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3859⟩,⟨⟨Z703,Z5661,Z703,Z703⟩,⟨Z1612,Z6713,Z1612,Z1612⟩,(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z4510 u127 127)⟩,⟨⟨(R u84 Z906 84),(R Z5820 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u103 103),(R Z6898 u47 47),(R Z1921 u103 103),(R Z1921 u103 103)⟩,(R u126 Z3208 126),Z5000⟩⟩,⟨⟨⟨Z247,(R Z5379 u120 120),Z247,Z247⟩,⟨(R u71 Z1172 71),Z6162,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2346,Z7217,Z2346,Z2346⟩,Z3585⟩,⟨⟨(R u76 Z522 76),(R (R Z5507 u120 120) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z6484 u47 47),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2661,(R Z7602 u47 47),Z2661,Z2661⟩,(R Z4200 u93 93)⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5702 u120 120),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R u65 Z1695 65),(R Z6761 u47 47),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2954 121),Z4654⟩,⟨⟨(R u84 Z997 84),(R Z5850 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1974,Z6937,Z1974,Z1974⟩,Z3319,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5251,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1018 84),Z5960,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u121 Z2128 121),(R Z7000 u55 55),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨(R u71 Z325 71),Z5413,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1265 121),(R Z6292 u55 55),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2454,Z7320,Z2454,Z2454⟩,Z3715⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5576 u93 93) u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u76 Z1439 76),(R Z6566 u55 55),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u84 Z2707 84),(R Z7735 u37 37),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4334⟩,⟨⟨(R u1 Z817 1),Z5770,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z6828 u55 55),Z1760,Z1760⟩,(R u57 Z3029 57),(R (R Z4726 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5301,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z6022,Z1076,Z1076⟩,⟨(R Z2241 u99 99),(R Z7077 u40 40),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3472⟩,⟨⟨(R u1 Z392 1),(R Z5442 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,Z6370,Z1337,Z1337⟩,⟨(R u121 Z2541 121),Z7444,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩,⟨⟨Z653,Z5636,Z653,Z653⟩,⟨Z1560,(R (R Z6656 u37 37) u40 40),Z1560,Z1560⟩,⟨Z2771,(R (R (R Z7841 u37 37) u47 47) u55 55),Z2771,Z2771⟩,Z4442⟩,⟨⟨Z884,Z5798,Z884,Z884⟩,⟨(R (R Z1844 u40 40) u44 44),Z6884,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R u108 Z3105 108),Z4957⟩⟩,⟨⟨⟨Z141,(R (R Z5337 u93 93) u120 120),Z141,Z141⟩,⟨Z1124,(R Z6092 u47 47),Z1124,Z1124⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z7165 u40 40),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3547⟩,⟨⟨(R u76 Z469 76),Z5489,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1385,(R Z6438 u47 47),Z1385,Z1385⟩,⟨Z2607,(R Z7528 u47 47),Z2607,Z2607⟩,Z3866⟩,⟨⟨(R u71 Z739 71),(R Z5671 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z6718,Z1637,Z1637⟩,(R u57 Z2939 57),(R Z4552 u127 127)⟩,⟨⟨Z917,(R (R Z5836 u120 120) u127 127),Z917,Z917⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6903,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u64 (R u62 Z3265 62) 64),Z5016⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5384,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1197,Z6182,Z1197,Z1197⟩,⟨(R u126 Z2382 126),(R Z7243 u40 40),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3593⟩,⟨⟨(R u76 Z573 76),(R (R Z5518 u93 93) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1421,Z6494,Z1421,Z1421⟩,⟨(R Z2665 u99 99),Z7633,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4224⟩,⟨⟨Z787,(R Z5714 u120 120),Z787,Z787⟩,⟨Z1712,(R Z6773 u37 37),Z1712,Z1712⟩,(R u121 Z2958 121),Z4666⟩,⟨⟨(R u84 Z1001 84),(R Z5854 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2071,Z6946,Z2071,Z2071⟩,Z3324,(R Z5053 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5275,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1022 84),Z5974,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7048 u40 40),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5425 u93 93),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u121 Z1277 121),Z6304,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2489,Z7333,Z2489,Z2489⟩,Z3737⟩,⟨⟨Z609,(R Z5595 u120 120),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6584 u40 40),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2719,(R Z7743 u40 40),Z2719,Z2719⟩,Z4352⟩,⟨⟨(R u65 Z843 65),Z5777,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,(R Z6845 u47 47),Z1764,Z1764⟩,(R u57 Z3033 57),Z4922⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5310 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z6030,Z1088,Z1088⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7102 u40 40),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3501⟩,⟨⟨(R u65 Z422 65),Z5447,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z6394,Z1341,Z1341⟩,⟨(R u121 Z2550 121),(R Z7452 u55 55),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3823⟩,⟨⟨Z684,(R Z5642 u127 127),Z684,Z684⟩,⟨Z1585,(R (R Z6680 u40 40) u47 47),Z1585,Z1585⟩,(R u126 Z2815 126),Z4464⟩,⟨⟨(R u84 Z891 84),(R Z5806 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1862 108),Z6888,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4976 u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z5345,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1128,Z6118,Z1128,Z1128⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7178,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3564⟩,⟨⟨Z491,Z5497,Z491,Z491⟩,⟨Z1390,Z6452,Z1390,Z1390⟩,⟨Z2612,(R Z7577 u55 55),Z2612,Z2612⟩,Z3881⟩,⟨⟨(R u71 Z746 71),Z5691,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u128 128),Z6732,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u57 Z2946 57),Z4594⟩,⟨⟨(R u84 Z945 84),(R Z5840 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1957,Z6918,Z1957,Z1957⟩,(R u64 (R u62 Z3275 62) 64),Z5023⟩⟩,⟨⟨⟨Z292,(R Z5394 u120 120),Z292,Z292⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z6212 u37 37),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u126 Z2390 126),(R Z7267 u40 40),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3613⟩,⟨⟨(R u76 Z577 76),(R (R Z5531 u93 93) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1427,(R Z6524 u47 47),Z1427,Z1427⟩,⟨Z2669,(R Z7647 u40 40),Z2669,Z2669⟩,Z4246⟩,⟨⟨(R u76 Z795 76),(R Z5735 u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1726,Z6780,Z1726,Z1726⟩,(R u121 Z2962 121),Z4676⟩,⟨⟨(R u84 Z1005 84),(R (R Z5861 u120 120) u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6954 u40 40),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3337,(R Z5205 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21310 ok21310)
