import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s41933 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 7674638258362913259556) (lf 90117)) (node (lf 10773348921001831055364) (lf 116558702215192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7449862223) (lf 1117012565899018330) (lf 7449862223) (lf 7449862223)) (node (lf 136355549880550) (lf 134703462531134) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1269899) (lf 3383707) (lf 127555698294832) (lf 1269899)) (node (lf 3288719403) (lf 1053965465221333016) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 1117015865776078944) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9372026984762365821102) (lf 127555697999884) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013707411) (lf 116557292929064) (lf 1071984269562069086) (lf 12013707411)) (node (lf 1107986675685179542) (lf 131951865233480) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305045) (lf 8855473099850629562452) (lf 15101305045) (lf 15101305045)) (node (lf 25233924214) (lf 891813891221798932) (lf 25233924214) (lf 25233924214))) (node (node (lf 720662262378037388) (lf 131950724382792) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1468216364308684866) (lf 136347495497768) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 15504023779) (lf 1103472078591655956) (lf 15504023779) (lf 15504023779)) (node (lf 3277083) (lf 891795194289569814) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3375457) (lf 1044949473765752868) (lf 1204359)) (node (lf 56628540137507) (lf 131948911853592) (lf 56628540137507) (lf 56628540137507)) (node (lf 53331750363153) (lf 1117021361992040554) (lf 53331750363153) (lf 53331750363153)) (node (lf 1071986469458690250) (lf 1103512763877933126) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385041) (lf 100064618266648) (lf 972885284000301124) (lf 385041)) (node (lf 1450033) (lf 10469572648) (lf 1450033) (lf 1450033)) (node (lf 1108007568621060294) (lf 1053958868151468104) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 132507057856689) (lf 6493929535256949604372) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954848892909928580) (lf 119858311258202) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216672799) (lf 1117012564825276506) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195727) (lf 8855473103149164445786) (lf 123710025195727) (lf 123710025195727)) (node (lf 1720444884563640414) (lf 7674737328758622568468) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805829787) (lf 1117009263874179083) (lf 10805829787) (lf 10805829787)) (node (lf 5973286981) (lf 1144039658134208552) (lf 5973286981) (lf 5973286981)) (node (lf 195719848296484) (lf 1103490770423824406) (lf 195719848296484) (lf 195719848296484)) (node (lf 3522857) (lf 1044953870872805398) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483134469) (lf 3506535) (lf 972878685722574886) (lf 2483134469)) (node (lf 3288670245) (lf 100060390408216) (lf 3288670245) (lf 3288670245)) (node (lf 5704933443) (lf 1116992771199664182) (lf 5704933443) (lf 5704933443)) (node (lf 62129856929895) (lf 6124985642184786214924) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 136348770959384) (lf 130857454469230) (lf 1433735)) (node (lf 1080969475564880044) (lf 125355869569124) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426767385) (lf 1053967664244621384) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007267) (lf 7231844334202947633172) (lf 2007267) (lf 2007267))) (node (node (lf 819742003734659206) (lf 105565330522123) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5570650179) (lf 1144040759659315302) (lf 5570650179) (lf 5570650179)) (node (lf 1843297) (lf 9150639026026098540640) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 7674539171474529533974) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454623) (lf 1117015861950873696) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027415749) (lf 1116992774689718326) (lf 14027415749) (lf 14027415749)) (node (lf 61029808136231) (lf 134702523777060) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522869) (lf 7305658338692754096160) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4899151877) (lf 3506545) (lf 7969930279830390702118) (lf 4899151877)) (node (lf 97318390292645) (lf 136347495497752) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 981901279884951636) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090831) (lf 7674521151578461880332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219409) (lf 125354795368459) (lf 8191327254005001420868) (lf 5436219409)) (node (lf 34638307680279) (lf 12886179912) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765570287405265141786) (lf 8634058127770183745620) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8121147447) (lf 6494001592850987663380) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 131954281152523) (lf 10537361555) (lf 10537361555)) (node (lf 55531042021381) (lf 131952938975272) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709890961617) (lf 9372026979807314968678) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211535) (lf 7231871356900223533078) (lf 3211535) (lf 3211535))) (node (node (lf 6644097059) (lf 1080992562489983082) (lf 6644097059) (lf 6644097059)) (node (lf 1062970472298791108) (lf 128654404042824) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 131407143297191) (lf 1103512761730449446) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 8191237162221244547104) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 882806693040783396) (lf 155659)) (node (lf 125355869642914) (lf 126454307012632) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730831) (lf 1053965469650600032) (lf 16040730831) (lf 16040730831)) (node (lf 61030076801067) (lf 134706147213374) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1206973497100812292) (lf 3506559) (lf 7674728336952530599984) (lf 1206973497100812292)) (node (lf 3154468903) (lf 1053967664244621336) (lf 3154468903) (lf 3154468903)) (node (lf 14967054535) (lf 1117018064799334500) (lf 14967054535) (lf 14967054535)) (node (lf 62129856716849) (lf 7453376395475658784780) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 128651921014824) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 1008922875233304660) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 9150639019429028773972) (lf 14832803997) (lf 14832803997)) (node (lf 136905775456441) (lf 1071957876316946452) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990879889489035404) (lf 139646433034251) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1468229558850871362) (lf 1080980466318344232) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 15772475619) (lf 1103489670777962516) (lf 15772475619) (lf 15772475619)) (node (lf 3211553) (lf 7969876227838769135638) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3490145) (lf 8781650068370359042084) (lf 1335435)) (node (lf 10847144912193109426215) (lf 12886310936) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 101553901350691461298454544) (lf 105565330669622) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1071985919098699946) (lf 1103500669920936016) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647199) (lf 116557292929048) (lf 936857586492899398) (lf 647199)) (node (lf 11216124826914795094032) (lf 125354795368488) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568620961942) (lf 1026940568519524424) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1085498367919587504) (lf 7674521155976508391444) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 116558702747780) (lf 125355869397092) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732696719070564040734) (lf 1053965468576858208) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114603743) (lf 9371999951612480929882) (lf 17114603743) (lf 17114603743)) (node (lf 140204243271902) (lf 8781541973183208931348) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966579355) (lf 1026940568519524363) (lf 14966579355) (lf 14966579355)) (node (lf 12175256455500754599946) (lf 1080992560946429992) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 125909316706469) (lf 1103512760656707606) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260715) (lf 7674728324857902694426) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 891803990382592038) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 116561118134296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470404363979179180050) (lf 9150620988537844842550) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 69826572574799) (lf 666609714825691148) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695919) (lf 11544002571) (lf 972886377069330494) (lf 1695919)) (node (lf 1080969475564863632) (lf 136350985846904) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885013) (lf 1053968763756265544) (lf 16711885013) (lf 16711885013)) (node (lf 2023635) (lf 8191075026037589147668) (lf 2023635) (lf 2023635))) (node (node (lf 2214797335) (lf 1053942375476805643) (lf 2214797335) (lf 2214797335)) (node (lf 15235326147) (lf 1117024659453182064) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 9372063005305799114848) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 7674566193072293806102) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454609) (lf 1053967664244621323) (lf 123708011454609) (lf 123708011454609)) (node (lf 14832722117) (lf 119859653738586) (lf 14832722117) (lf 14832722117)) (node (lf 131407277777123) (lf 1103500666968145956) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244351) (lf 7231916398394055458848) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4899282969) (lf 3506547) (lf 8781623047872106397734) (lf 4899282969)) (node (lf 130303739125925) (lf 1035944469373550616) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531270608053633044) (lf 1053958873923010644) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203907735759) (lf 7305604284502109274124) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879587985) (lf 136349911933048) (lf 1071984267817238596) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 125357211746404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 8412724220483030745172) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114800375) (lf 7453232284685629177876) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698111123) (lf 116557561364552) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910847266820) (lf 1026920777309929512) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1013431976714764496) (lf 9372063014101892137072) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326223) (lf 8191102048734865047574) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 1144042957273284714) (lf 12013838499) (lf 12013838499)) (node (lf 1062970471896088716) (lf 981901278542774356) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8781695141208057757862) (lf 1103490772168654896) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457353) (lf 1044943975939096608) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 7305793448880598712356) (lf 548883)) (node (lf 125355869642884) (lf 139648446742552) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972615) (lf 1053967668673855588) (lf 14966972615) (lf 14966972615)) (node (lf 1630363545429098538) (lf 1103503967650562116) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10537279629) (lf 100064618266635) (lf 7969885249331675054128) (lf 10537279629)) (node (lf 7449468967) (lf 1117019159478976536) (lf 7449468967) (lf 7449468967)) (node (lf 14564253847) (lf 1080992566315188330) (lf 14564253847) (lf 14564253847)) (node (lf 1657386792661942320) (lf 1044943974596919308) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1677893651) (lf 136348502523944) (lf 1677893651) (lf 1677893651)) (node (lf 16644571321) (lf 1080980469271363668) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701915) (lf 9372062998708729348180) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121531563521933496) (lf 7305793440084505690132) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4228128799) (lf 1008922871206674443) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 1117012562409111592) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 134705744871444) (lf 15772442787) (lf 15772442787)) (node (lf 3309861) (lf 7674737329858134196246) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3424613) (lf 7674638259462424887334) (lf 1597603)) (node (lf 819750800901554310) (lf 123156845821976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132506252353743) (lf 1035933479626129462) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906726061) (lf 134705745428568) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187975) (lf 123151744958475) (lf 1071965575314260038) (lf 1187975)) (node (lf 106114751783085) (lf 136349911810088) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 1144034160575987784) (lf 66526963769429) (lf 66526963769429)) (node (lf 974947) (lf 6125012668180596998164) (lf 974947) (lf 974947))) (node (node (lf 10256632915856673923090) (lf 128654404042763) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12953518256) (lf 1035953269090599012) (lf 12953518256) (lf 12953518256)) (node (lf 14967070927) (lf 8486529217773582450784) (lf 14967070927) (lf 14967070927)) (node (lf 140204243271902) (lf 8191291198819703324692) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 53328528744465) (lf 1080983764853276683) (lf 53328528744465) (lf 53328528744465)) (node (lf 14698537163) (lf 1144050653250650152) (lf 14698537163) (lf 14698537163)) (node (lf 9003074085041039229124) (lf 1103472079396962336) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211569) (lf 6125057710773940551712) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3260783) (lf 7969876236634862157862) (lf 13221666949)) (node (lf 129204361732267) (lf 136352327729176) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916691) (lf 119859653066824) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324303) (lf 7674512144379207122956) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731789) (lf 10470121544) (lf 7674737355146901635140) (lf 2214731789)) (node (lf 12282388643) (lf 954863187030343734) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1080992560946430024) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 828752501322055700) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 12886007880) (lf 5972893717) (lf 5972893717)) (node (lf 14161633475) (lf 12886310952) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 9371981942711529554020) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326217) (lf 738672806421889046) (lf 3326217) (lf 3326217))) (node (node (lf 8265006124671624773776) (lf 1144039658134208523) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15906463885) (lf 131954281644144) (lf 15906463885) (lf 15906463885)) (node (lf 131407277777095) (lf 1103475378334548006) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 936849888300892192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989886728962052) (lf 3424633) (lf 891813892698193962) (lf 1188989886728962052)) (node (lf 130304007577741) (lf 1144030862041055256) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 1008926176184107098) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407411994799) (lf 7674584201973245181964) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 11543052299) (lf 8191327255104513048646) (lf 1204243)) (node (lf 135802102669479) (lf 136352328024184) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253867210) (lf 9150593983432754987092) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17114783975) (lf 1044926382947483668) (lf 17114783975) (lf 17114783975))) (node (node (lf 121506840682651) (lf 123151745351691) (lf 121506840682651) (lf 121506840682651)) (node (lf 15369674949) (lf 119859653066792) (lf 15369674949) (lf 15369674949)) (node (lf 1013430876934635680) (lf 134699570151436) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211543) (lf 7305703369191469744150) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 1144046255204073483) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 1053958872580833364) (lf 5436465223) (lf 5436465223)) (node (lf 132506789404901) (lf 16443179070) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293515) (lf 828753601907441700) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 7969885242734605287460) (lf 1138821)) (node (lf 30239724216359) (lf 116553870016536) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 1053968768185483366) (lf 1712209) (lf 1712209)) (node (lf 130307900137643) (lf 1103496271203270726) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11611119757) (lf 10469179403) (lf 114361557975102) (lf 11611119757)) (node (lf 16040468655) (lf 1144050653250650136) (lf 16040468655) (lf 16040468655)) (node (lf 14161600663) (lf 1144050657679884408) (lf 14161600663) (lf 14161600663)) (node (lf 132507192074449) (lf 8781650055176219508748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981044251920580612) (lf 12886310923) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1392794) (lf 1026940572277702746) (lf 1392794) (lf 1392794)) (node (lf 69825364451359) (lf 9150593986731289870426) (lf 69825364451359) (lf 69825364451359)) (node (lf 1941725) (lf 8191237155624174780436) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 1053958870097805396) (lf 6375596059) (lf 6375596059)) (node (lf 5436416071) (lf 1080987063388209192) (lf 5436416071) (lf 5436416071)) (node (lf 195719848542276) (lf 1103478675795738646) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260711) (lf 7674755344256643710998) (lf 3260711) (lf 3260711)))) (node (node (node (lf 172037) (lf 3359079) (lf 882806693175001126) (lf 172037)) (node (lf 8486322024707295297670) (lf 131952938975256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353681) (lf 1144019870683217974) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941733) (lf 5534689831825006821388) (lf 1941733) (lf 1941733))) (node (node (lf 1302667) (lf 128651921014808) (lf 999913478834339920) (lf 1302667)) (node (lf 132504104607917) (lf 11544002632) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865689) (lf 1080987063388209224) (lf 66526426865689) (lf 66526426865689)) (node (lf 811059) (lf 6051252713483388846100) (lf 811059) (lf 811059))) (node (node (lf 1252030385236402194) (lf 136350985551883) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1597507) (lf 1144039660147687524) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 9371972933313251541088) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227907) (lf 1044957169273520148) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884619280) (lf 1144034160575987723) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15772377291) (lf 981884785868357686) (lf 15772377291) (lf 15772377291)) (node (lf 1892455) (lf 1103500666699710496) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 1044925284241145888) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3375473) (lf 7453376409769309945894) (lf 1368199)) (node (lf 11745452195) (lf 123151745351704) (lf 11745452195) (lf 11745452195)) (node (lf 14698569923) (lf 128655746220104) (lf 14698569923) (lf 14698569923)) (node (lf 110621361578709332299202606) (lf 8781316788803793485836) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 401425) (lf 119857237147659) (lf 7969903274725300846660) (lf 401425)) (node (lf 417829) (lf 1053942378832674870) (lf 417829) (lf 417829)) (node (lf 1558297154224275530) (lf 1144046255204073544) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007253) (lf 7969732111551181389844) (lf 2007253) (lf 2007253))) (node (node (lf 10404368998033136959498) (lf 119859653066763) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734143692867) (lf 123156845821992) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025212065) (lf 8855491124144743727206) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260685) (lf 7969732112650693017622) (lf 3260685) (lf 3260685))) (node (node (lf 2617548835) (lf 1117019160485757030) (lf 2617548835) (lf 2617548835)) (node (lf 14832771213) (lf 119858310889544) (lf 14832771213) (lf 14832771213)) (node (lf 128108608413863) (lf 1103490771497566246) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 127554086748192) (lf 3227973) (lf 3227973)))) (node (node (node (lf 221195) (lf 3187075) (lf 891813893100847152) (lf 221195)) (node (lf 1062946280693907596) (lf 1117012562409111576) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406084) (lf 1117012567241195610) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452463) (lf 7674593209172499939340) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422740499) (lf 12886007848) (lf 1044953874765119568) (lf 3422740499)) (node (lf 828762948696850582) (lf 123155772080200) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305051) (lf 8855464092651374805076) (lf 15101305051) (lf 15101305051)) (node (lf 16577781943) (lf 7674638249566820237332) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 126450682888203) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 136352327729192) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778806339) (lf 1103503963892465676) (lf 6778806339) (lf 6778806339)) (node (lf 3326231) (lf 882806692101259286) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 11544002584) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1008926174841929818) (lf 6375989323) (lf 6375989323)) (node (lf 1117024664621465828) (lf 134704671424600) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244369) (lf 8191102056431446442020) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 7969786163542802956324) (lf 155653)) (node (lf 125905692565667) (lf 119857237147672) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 1144034163663290458) (lf 14027448523) (lf 14027448523)) (node (lf 136355549880548) (lf 134704133701694) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1400971) (lf 3408255) (lf 1071957878195994672) (lf 1400971)) (node (lf 3288719399) (lf 1080987063388209176) (lf 3288719399) (lf 3288719399)) (node (lf 14967054547) (lf 1144037463540351072) (lf 14967054547) (lf 14967054547)) (node (lf 9372026984762097385646) (lf 7305793435686459179020) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161191059) (lf 123154362794024) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 136349911810120) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843421) (lf 9150621005030519259220) (lf 1843421) (lf 1843421)) (node (lf 206716307161176) (lf 936849887495585812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 990879889489084564) (lf 136348502523976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106405347394) (lf 139646433034280) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15772459235) (lf 1103473178103300116) (lf 15772459235) (lf 15772459235)) (node (lf 3293467) (lf 7305793441184017317910) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335431) (lf 3408225) (lf 8781587017975575740452) (lf 1335431)) (node (lf 56628540203047) (lf 136347495235608) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396644407632502259728) (lf 1144042959756312682) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1071986469458690218) (lf 1103496271471706186) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647185) (lf 12886007832) (lf 127556503666756) (lf 647185)) (node (lf 62125695688745) (lf 116558702215208) (lf 62125695688745) (lf 62125695688745)) (node (lf 999917878626533526) (lf 1080980466318344264) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 132507057660081) (lf 828744804740546580) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 116558702747794) (lf 119858310889483) (lf 116558702747794) (lf 116558702747794)) (node (lf 1432179319744348190) (lf 1144034162589548634) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 140202833862875) (lf 9150621008329054142554) (lf 140202833862875) (lf 140202833862875)) (node (lf 1720444884563640382) (lf 7969885233938512265236) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805829783) (lf 1144030862645379156) (lf 10805829783) (lf 10805829783)) (node (lf 5973352521) (lf 1053968763756265512) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132963) (lf 1103496267982045206) (lf 130307766132963) (lf 130307766132963)) (node (lf 3162411) (lf 1044957169407737878) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 999900283486847014) (lf 4630618117)) (node (lf 1333091880732508196) (lf 1026920777309929496) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5704933395) (lf 1144014369366540342) (lf 5704933395) (lf 5704933395)) (node (lf 69826572574827) (lf 6272559594774731063308) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695879) (lf 139647037456408) (lf 891820483057057854) (lf 1695879)) (node (lf 1080961229026328720) (lf 126455381196902) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691792317210304249880) (lf 1080989262411497544) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2007251) (lf 7305631310497920057364) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768341) (lf 100064618414134) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 1080992563899269226) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 9371999954911015813216) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 828750302432985110) (lf 3514795) (lf 3514795))) (node (node (lf 106113677893777) (lf 1117015860944044043) (lf 106113677893777) (lf 106113677893777)) (node (lf 14832771275) (lf 1144014372453990454) (lf 14832771275) (lf 14832771275)) (node (lf 65427854647335) (lf 134701180764196) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359031) (lf 7674593220167616217120) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2751668241) (lf 3359091) (lf 1044949473899970598) (lf 2751668241)) (node (lf 97318390292621) (lf 139646433034264) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522516036) (lf 1008922877649223764) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507192090799) (lf 5903651734897633214476) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715085) (lf 126454307012619) (lf 1044953873959813188) (lf 10805715085)) (node (lf 34638307581975) (lf 116561118724180) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 8855419056655101018196) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800679) (lf 828753600833699860) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698127515) (lf 136352327729163) (lf 14698127515) (lf 14698127515)) (node (lf 11953868501719538221060) (lf 136350985551912) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123709890961569) (lf 9372063008604333998182) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244303) (lf 7305658333195195957270) (lf 3244303) (lf 3244303))) (node (node (lf 3422904355) (lf 1080992560946429963) (lf 3422904355) (lf 3422904355)) (node (lf 990906280788394124) (lf 131952938975304) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 135805189808295) (lf 134702523826218) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260743) (lf 1044942876427452448) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3539285) (lf 936849888569327652) (lf 286731)) (node (lf 1026915284114751620) (lf 128653330300952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 1080987067414872160) (lf 13893198023) (lf 13893198023)) (node (lf 61030076604459) (lf 1103490773510832196) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1206973497100812292) (lf 9059893259) (lf 7969876242132420296752) (lf 1206973497100812292)) (node (lf 4228243499) (lf 1080989262411497496) (lf 4228243499) (lf 4228243499)) (node (lf 16577716441) (lf 1144039662563606628) (lf 16577716441) (lf 16577716441)) (node (lf 202317723713616) (lf 7674737324360576057356) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 128652189450280) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 1026937273742819412) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810589) (lf 9371999948313946046548) (lf 1810589) (lf 1810589)) (node (lf 136905775325369) (lf 891794094777942036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302559) (lf 981901273039798283) (lf 1302559) (lf 1302559)) (node (lf 15503777987) (lf 1117009263874179112) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 1103490770289606676) (lf 15504007363) (lf 15504007363)) (node (lf 3244321) (lf 8191237156723686408214) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3514795) (lf 828755801064947750) (lf 1597579)) (node (lf 10847144912193109418018) (lf 11543314456) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12396716473473078722576) (lf 954868686333313078) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177963) (lf 1103503968455868496) (lf 16175177963) (lf 16175177963))) (node (node (lf 647215) (lf 119855827861528) (lf 972886383511928902) (lf 647215)) (node (lf 1369155862660497424) (lf 126454307012648) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1108007568218308758) (lf 1035947767908483144) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1085498367919390896) (lf 7969669061156398088212) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 125355869110283) (lf 1237015) (lf 1237015)) (node (lf 11732696719070564040734) (lf 1080987066341130336) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321375) (lf 9150666044325327929434) (lf 15101321375) (lf 15101321375)) (node (lf 17114775790) (lf 7674755343157132083220) (lf 17114775790) (lf 17114775790))) (node (node (lf 14966579351) (lf 1035947767908483083) (lf 14966579351) (lf 14966579351)) (node (lf 12175328513094792527882) (lf 1144042956669141032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130307766132933) (lf 1103475377529241626) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309867) (lf 1044943975536443418) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 972868784883220518) (lf 11074117765)) (node (lf 1342130966160039946) (lf 123158187999256) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1745107) (lf 9371981917422762115126) (lf 1745107) (lf 1745107)) (node (lf 69826572574767) (lf 7231790286609372577804) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574581133446) (lf 12886179975) (lf 127556636950590) (lf 7600842271574581133446)) (node (lf 1466419) (lf 139649520730238) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 1080990361923141704) (lf 16711950553) (lf 16711950553)) (node (lf 2023603) (lf 1044923084412551188) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233367) (lf 1080963975187660854) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624729795) (lf 1144046257217454192) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 8634112179761805312100) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227913) (lf 7969714098252183502870) (lf 3227913) (lf 3227913))) (node (node (lf 864779649745649808) (lf 1080989263955099748) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15906463941) (lf 123158188621920) (lf 15906463941) (lf 15906463941)) (node (lf 128108608643271) (lf 1103503965503078436) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277119) (lf 1044931881311010848) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1188972293469110276) (lf 3252619) (lf 1044957170481479718) (lf 1188972293469110276)) (node (lf 130303739125901) (lf 1053958868151468056) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522401300) (lf 1080980471687282772) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140203907735727) (lf 7674539165976971395084) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14027071633) (lf 136349911810059) (lf 7969930297422576746566) (lf 14027071633)) (node (lf 101717107957927) (lf 126456723374182) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 8486511196778003169364) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130791) (lf 7674593213570546450452) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043492070650799079562) (lf 119855827861576) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295802051) (lf 1080963973643681832) (lf 14295802051) (lf 14295802051)) (node (lf 1013431976714764448) (lf 1103463281961631756) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195157) (lf 1044926383081701398) (lf 3195157) (lf 3195157))) (node (node (lf 15235063971) (lf 1144042956669141003) (lf 15235063971) (lf 15235063971)) (node (lf 1062970472298741900) (lf 1008922876307046484) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 9076843046387410583718) (lf 1103496269726875696) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162443) (lf 7969930276531855818784) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 7674728330355460833316) (lf 548899)) (node (lf 1368103) (lf 11543052312) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 1080989266438127716) (lf 16040714439) (lf 16040714439)) (node (lf 1630363545428901930) (lf 134705745264708) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11611021453) (lf 9060286475) (lf 1044943977012838448) (lf 11611021453)) (node (lf 7449600047) (lf 1117021358502264856) (lf 7449600047) (lf 7449600047)) (node (lf 16577667223) (lf 1117021363334217834) (lf 16577667223) (lf 16577667223)) (node (lf 202317723467824) (lf 1044949472155140108) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5704425491) (lf 136347495235595) (lf 5704425491) (lf 5704425491)) (node (lf 12013887643) (lf 1117009266290393172) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701903) (lf 8412724223781565628506) (lf 69825498701903) (lf 69825498701903)) (node (lf 1121531563521802424) (lf 7453367392674450538516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375612447) (lf 1008922874092453972) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 1144034160575987752) (lf 48933166964805) (lf 48933166964805)) (node (lf 8634112179769926238370) (lf 1103512760522489876) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162407) (lf 7969885235038023893014) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7969786164642314584102) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 125355869110296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16175079633) (lf 1053947878135644214) (lf 16175079633) (lf 16175079633)) (node (lf 16175177957) (lf 1103512765085892696) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302673) (lf 125353386082328) (lf 936859785516154954) (lf 1302673)) (node (lf 132503030849709) (lf 139648446742568) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287332377) (lf 1026943867054456904) (lf 53332287332377) (lf 53332287332377)) (node (lf 974931) (lf 7231817312605183361044) (lf 974931) (lf 974931))) (node (node (lf 1252017190694215698) (lf 128654404313194) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12953518240) (lf 1053967667600113764) (lf 12953518240) (lf 12953518240)) (node (lf 17114587355) (lf 8634103170363527299168) (lf 17114587355) (lf 17114587355)) (node (lf 3162371) (lf 1044949472692011028) (lf 3162371) (lf 3162371))) (node (node (lf 1297054836638023696) (lf 1117012563415990362) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15772278987) (lf 105565331488822) (lf 15772278987) (lf 15772278987)) (node (lf 9003074085041039229092) (lf 134702523744288) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244337) (lf 738678303980027936) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 8191237165519779430438) (lf 13221798021)) (node (lf 11611234467) (lf 139650862661656) (lf 11611234467) (lf 11611234467)) (node (lf 1794259) (lf 123158187999304) (lf 1794259) (lf 1794259)) (node (lf 69826438291535) (lf 7969660049559096819724) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473613) (lf 116558702633044) (lf 7969885260326791331908) (lf 3288473613)) (node (lf 12282388627) (lf 981884784794615862) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905995) (lf 1117021358502264904) (lf 52232909905995) (lf 52232909905995)) (node (lf 1108019663920054450) (lf 738671706910261268) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972959257) (lf 12885491723) (lf 5972959257) (lf 5972959257)) (node (lf 15235375299) (lf 11543314472) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401054597152) (lf 8855491123045232099428) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178765) (lf 7231862349700968775702) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079184) (lf 1053968763756265483) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14832771269) (lf 136352328155256) (lf 14832771269) (lf 14832771269)) (node (lf 131407277777063) (lf 1103478676869480486) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 972878685319921696) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728962064) (lf 3449251) (lf 7305793452179133595690) (lf 1188989886728962064)) (node (lf 130303739076749) (lf 1026940568519524376) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 1026940574693621850) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203773485263) (lf 8781388846397831544844) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1543675923) (lf 11543863336) (lf 1044953874094030918) (lf 1543675923)) (node (lf 135802102669463) (lf 139650862907518) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253867162) (lf 9371954912317672259668) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2089207) (lf 7231916391796985692180) (lf 2089207) (lf 2089207))) (node (node (lf 86322065875085) (lf 125353386082376) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295801989) (lf 125357211287592) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 1103490769752735756) (lf 1859683) (lf 1859683)) (node (lf 3227927) (lf 7674638250666331865110) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 1144050653854679160) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 1080980470345105492) (lf 6376005711) (lf 6376005711)) (node (lf 136904835916005) (lf 134703329247300) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342667) (lf 7305658340891777351716) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1044943976207532068) (lf 1204357)) (node (lf 56628003282983) (lf 123151745089560) (lf 56628003282983) (lf 56628003282983)) (node (lf 53331750412361) (lf 1117019162968784998) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407411962059) (lf 1103500669249847366) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6346382602072256233604) (lf 10470121496) (lf 118759604551742) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 11544002600) (lf 11745452199) (lf 11745452199)) (node (lf 16577716423) (lf 1008922871206674504) (lf 16577716423) (lf 16577716423)) (node (lf 132507192074417) (lf 5903633724897170210836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525670547) (lf 11543830600) (lf 117108525670547) (lf 117108525670547)) (node (lf 11946770586) (lf 1035947771532460122) (lf 11946770586) (lf 11946770586)) (node (lf 12913153249393756454942) (lf 9371954915616207143002) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 16376496348) (lf 1044942875622146068) (lf 16376496348) (lf 16376496348))) (node (node (lf 4228112407) (lf 1053958868151468043) (lf 4228112407) (lf 4228112407)) (node (lf 5973286983) (lf 1117015860944044072) (lf 5973286983) (lf 5973286983)) (node (lf 195719848542244) (lf 134702523662358) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309863) (lf 7969930271034297679894) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3408231) (lf 891813892429758502) (lf 303109)) (node (lf 26940786663461) (lf 136350985551896) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080987069898670224) (lf 1008906378532159542) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 15906676909) (lf 5682263784414951669772) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 131950455947288) (lf 127557308973136) (lf 1433739)) (node (lf 132503030833297) (lf 116559776546900) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769417) (lf 1117015860944044104) (lf 66526963769417) (lf 66526963769417)) (node (lf 679987) (lf 6125039689778361270292) (lf 679987) (lf 679987))) (node (node (lf 100615985488019) (lf 139649520558206) (lf 100615985488019) (lf 100615985488019)) (node (lf 4765294659) (lf 1053968767111741542) (lf 4765294659) (lf 4765294659)) (node (lf 17114587343) (lf 8855473106447699329120) (lf 17114587343) (lf 17114587343)) (node (lf 3260675) (lf 1071984264596013076) (lf 3260675) (lf 3260675))) (node (node (lf 1297089471455625232) (lf 1035951068658057312) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 129207314800843) (lf 1008906383632629814) (lf 129207314800843) (lf 129207314800843)) (node (lf 61029808365639) (lf 134705744969760) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424565) (lf 8781388857392947822624) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3408241) (lf 7674737338654227218470) (lf 1630343)) (node (lf 15772016811) (lf 125351037042712) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 131954281152584) (lf 1744981) (lf 1744981)) (node (lf 110621361574202983892762670) (lf 828744804203675660) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 663569) (lf 119857237549146) (lf 7969930296323065118788) (lf 663569)) (node (lf 303125) (lf 1080963976596946998) (lf 303125) (lf 303125)) (node (lf 1558297154224275482) (lf 1144050653250650184) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2023543) (lf 8191093040436098662420) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 123158187999243) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042021443) (lf 125355869110312) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179345) (lf 9150639029324633423974) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293453) (lf 8191093041535610290198) (lf 3293453) (lf 3293453))) (node (node (lf 2885984291) (lf 1117019159478976523) (lf 2885984291) (lf 2885984291)) (node (lf 15906513037) (lf 123156845822024) (lf 15906513037) (lf 15906513037)) (node (lf 131407143526567) (lf 1103496269055787046) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342661) (lf 7305793446681575456800) (lf 3342661) (lf 3342661)))) (node (node (node (lf 352267) (lf 3219847) (lf 909828291610361904) (lf 352267)) (node (lf 1062944631225090188) (lf 1144034160575987736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 1144034165005467738) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017742) (lf 7305703363693911605260) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5570224147) (lf 12885229579) (lf 8781650092559614853200) (lf 5570224147)) (node (lf 1107986675685277862) (lf 125354795368520) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853205) (lf 9150611997831264501844) (lf 14832853205) (lf 14832853205)) (node (lf 2023607) (lf 7969786154746709934100) (lf 2023607) (lf 2023607))) (node (node (lf 121506840682645) (lf 128651921014856) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 123151745351720) (lf 1630279) (lf 1630279)) (node (lf 6778806307) (lf 134705744805900) (lf 6778806307) (lf 6778806307)) (node (lf 3162395) (lf 891813891356016662) (lf 3162395) (lf 3162395))) (node (node (lf 2751766563) (lf 100066027552792) (lf 2751766563) (lf 2751766563)) (node (lf 7449731147) (lf 1026940573351444570) (lf 7449731147) (lf 7449731147)) (node (lf 1117024664621465828) (lf 134705074077790) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293521) (lf 1044926384021225508) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 8191147092427720228900) (lf 286725)) (node (lf 125905692565637) (lf 123155772080152) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 1026943871886327904) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 134704670638142) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 3441023) (lf 891809487940730928) (lf 1663115)) (node (lf 4228259887) (lf 1117015860944044056) (lf 4228259887) (lf 4228259887)) (node (lf 14564352199) (lf 1053967670016032868) (lf 14564352199) (lf 14564352199)) (node (lf 9372022478413690945710) (lf 7674728317161321299980) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 126452897726504) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 139648446742600) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 9371981933915436531796) (lf 15101304989) (lf 15101304989)) (node (lf 25233924184) (lf 972878684514615316) (lf 25233924184) (lf 25233924184))) (node (node (lf 990879889489084556) (lf 136348770959432) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1468229558448218178) (lf 1008922871206674472) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15369789635) (lf 1103478675661520916) (lf 15369789635) (lf 15369789635)) (node (lf 3326235) (lf 7453367393773962166294) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597575) (lf 3440993) (lf 1044953871812329508) (lf 1597575)) (node (lf 10846928735012546469922) (lf 139646432772120) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12396716465226540187664) (lf 1117024660526923888) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1071986469458493610) (lf 1103500669518282826) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647179) (lf 9060286488) (lf 1071964475802632260) (lf 647179)) (node (lf 62125695639569) (lf 119857237147688) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568621060246) (lf 1117009263874179144) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 132506789224625) (lf 7231799298206673846292) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 116558232961156) (lf 123156846141536) (lf 116558232961156) (lf 116558232961156)) (node (lf 1432213954964668462) (lf 1026943870812586080) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123710025195679) (lf 8855491117547673960538) (lf 123710025195679) (lf 123710025195679)) (node (lf 1720444884563509310) (lf 8191246162823429537812) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966595743) (lf 1144030862041055243) (lf 14966595743) (lf 14966595743)) (node (lf 12101460473106039095364) (lf 1080990361923141672) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 128108474425541) (lf 1103500666028621846) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195179) (lf 828753601236353050) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 127555698212902) (lf 4630683653)) (node (lf 1400875) (lf 1116992771199516696) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 9150566945342316298294) (lf 6107586627) (lf 6107586627)) (node (lf 69826572574823) (lf 6493920523659648335884) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433759) (lf 139646432641035) (lf 999906875724562494) (lf 1433759)) (node (lf 8855301943827497320592) (lf 128654404452458) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691900403601361141784) (lf 1117018059967332424) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2007219) (lf 7674566191972782178324) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 981884780365135883) (lf 1677910037) (lf 1677910037)) (node (lf 13624713411) (lf 1117021360918298730) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 9150666047623862812768) (lf 53332690018337) (lf 53332690018337)) (node (lf 3383707) (lf 7231844335302459260950) (lf 3383707) (lf 3383707))) (node (node (lf 123705863938193) (lf 1144037459715145824) (lf 123705863938193) (lf 123705863938193)) (node (lf 15906513099) (lf 12886310984) (lf 15906513099) (lf 15906513099)) (node (lf 13208400242012121219110) (lf 1103490771363348516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162431) (lf 7969741125347505913888) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4899151889) (lf 3391859) (lf 8781587019075087368230) (lf 4899151889)) (node (lf 130304007577771) (lf 1008922871206674456) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522515988) (lf 1026937276158738516) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203907735783) (lf 6272586616372495335436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11879456909) (lf 128653330300939) (lf 8781623064364780814404) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 119859653607514) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350171) (lf 9150566961834990714964) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800631) (lf 7231871355800711905300) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 139650862661643) (lf 10671579283) (lf 10671579283)) (node (lf 11953940559313576148996) (lf 139649520484392) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709890896033) (lf 9150666053121420951658) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260687) (lf 7674593214670058078230) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 1117021359509012586) (lf 11208532131) (lf 11208532131)) (node (lf 1062963874826322060) (lf 136350985551944) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9076870068535266394310) (lf 134705745051690) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293511) (lf 7674737335355692335136) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3178841) (lf 127555698196516) (lf 548875)) (node (lf 125355399856260) (lf 131951865233432) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 1117015864433901664) (lf 14966972619) (lf 14966972619)) (node (lf 58830516477995) (lf 1103496271069052996) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 147335631970314) (lf 10470088715) (lf 1044942877501194288) (lf 147335631970314)) (node (lf 7449468971) (lf 1117018059967332376) (lf 7449468971) (lf 7449468971)) (node (lf 14967054487) (lf 1080990367291932774) (lf 14967054487) (lf 14967054487)) (node (lf 202317723713584) (lf 7969885229540465754124) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7748434236364146507923) (lf 131950455947304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 1035944472997576788) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 9150666041026793046100) (lf 1826911) (lf 1826911)) (node (lf 136904835801273) (lf 972858889278570516) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846491) (lf 981901276328181844) (lf 2214846491) (lf 2214846491)) (node (lf 15503843527) (lf 1144030862041055272) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 1103496267847827476) (lf 15504007331) (lf 15504007331)) (node (lf 3277089) (lf 1044942875756363798) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3375461) (lf 828759099599880230) (lf 1335443)) (node (lf 127005338427555) (lf 116559775957016) (lf 127005338427555) (lf 127005338427555)) (node (lf 15101206735) (lf 981890284097585206) (lf 15101206735) (lf 15101206735)) (node (lf 15906726117) (lf 134705745363024) (lf 15906726117) (lf 15906726117))) (node (node (lf 9961593105864873607178) (lf 119856096296984) (lf 999907981276201030) (lf 9961593105864873607178)) (node (lf 11216124826914795094032) (lf 128653330300968) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 1053962166686400584) (lf 1777753) (lf 1777753)) (node (lf 1085498367650955440) (lf 8191029990041315360788) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 30238247673875) (lf 125355869429860) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115288670369) (lf 1117015863360159840) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862863) (lf 9372026973210245202010) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114775774) (lf 8191264177221939052564) (lf 17114775774) (lf 17114775774))) (node (node (lf 1318945) (lf 1053962168632688730) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 1117024657037197352) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307766132901) (lf 134702523695130) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326251) (lf 1044949473094664218) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 7305793449980110340134) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 125357211287576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698586323) (lf 9371999931821271629878) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324327) (lf 7305577262904345001996) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 12886179851) (lf 1071971067906097214) (lf 1187857)) (node (lf 450611) (lf 105565331357750) (lf 450611) (lf 450611)) (node (lf 136904298930389) (lf 1117019159478976584) (lf 136904298930389) (lf 136904298930389)) (node (lf 1859795) (lf 6125057704176870785044) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 1116992772206690358) (lf 5972893719) (lf 5972893719)) (node (lf 14161600707) (lf 1144050655263965304) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 8855473108646722584676) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260681) (lf 1044923084546768918) (lf 3260681) (lf 3260681))) (node (node (lf 1008894837821505680) (lf 1080989262411497483) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624713357) (lf 125357211877476) (lf 13624713357) (lf 13624713357)) (node (lf 128108608643239) (lf 134705745002532) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309887) (lf 882806692772347936) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1188989885655154692) (lf 3375481) (lf 1071984265803972646) (lf 1188989885655154692)) (node (lf 97318390243469) (lf 1080980466318344216) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 1117009268706312276) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485287) (lf 8191048000041778364428) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14027202705) (lf 136349911965816) (lf 8191291226307494019142) (lf 14027202705)) (node (lf 101717107957911) (lf 128655746629738) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 8634085149367948017748) (lf 122610245001371) (lf 122610245001371)) (node (lf 2040055) (lf 7969741118750436147220) (lf 2040055) (lf 2040055))) (node (node (lf 88521223397525) (lf 119852807815179) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543875) (lf 12885491752) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976714698912) (lf 1103469879031496716) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227925) (lf 828759098526138390) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 1117024658043895920) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1026937274816561236) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266164902) (lf 1103500667773452336) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195211) (lf 1044949473497317408) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 9518817198302440800260) (lf 3440987) (lf 8191237164420267802660) (lf 9518817198302440800260)) (node (lf 30239321546787) (lf 12885229592) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040845519) (lf 1117018063457157220) (lf 16040845519) (lf 16040845519)) (node (lf 1630361895557480490) (lf 1103512763743715396) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10537246853) (lf 126452897726475) (lf 7969930285327948841008) (lf 10537246853)) (node (lf 11879702699) (lf 1117024657037197336) (lf 11879702699) (lf 11879702699)) (node (lf 14967005383) (lf 1144042961098489962) (lf 14967005383) (lf 14967005383)) (node (lf 132507192107241) (lf 1044953870201716748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5704458261) (lf 139646432772107) (lf 5704458261) (lf 5704458261)) (node (lf 1458346) (lf 1144030864054665300) (lf 1458346) (lf 1458346)) (node (lf 69825498701855) (lf 8634085152666482901082) (lf 69825498701855) (lf 69825498701855)) (node (lf 2007277) (lf 7674728321559367811092) (lf 2007277) (lf 2007277))) (node (node (lf 2080595991) (lf 1026937269984591883) (lf 2080595991) (lf 2080595991)) (node (lf 4899528773) (lf 1026943867054456872) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 1103469879702585366) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8191246163922941165590) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3506533) (lf 1044931881713664038) (lf 1089541)) (node (lf 1035927981061849222) (lf 126455380754456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101206673) (lf 1080969475899916342) (lf 15101206673) (lf 15101206673)) (node (lf 1974509) (lf 134705745477726) (lf 1974509) (lf 1974509))) (node (node (lf 1433745) (lf 126452897726488) (lf 972888582535184458) (lf 1433745)) (node (lf 132504104607919) (lf 100067102130230) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426865737) (lf 1035951066443415624) (lf 66526426865737) (lf 66526426865737)) (node (lf 974899) (lf 7674539170375017906196) (lf 974899) (lf 974899))) (node (node (lf 1252030384833749010) (lf 131952938975243) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12953452704) (lf 1080989265364385892) (lf 12953452704) (lf 12953452704)) (node (lf 14967070879) (lf 8855464099248444571744) (lf 14967070879) (lf 14967070879)) (node (lf 3187075) (lf 8191327227616722354196) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164884619280) (lf 1117012562409111563) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14698504387) (lf 100067101442102) (lf 14698504387) (lf 14698504387)) (node (lf 9003074083391570215076) (lf 1103490771094913056) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 7231862355198526914592) (lf 3309873) (lf 3309873)))) (node (node (node (lf 882795696851353733) (lf 3309935) (lf 1044942876830105638) (lf 882795696851353733)) (node (lf 129204227498147) (lf 116553870278680) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728707) (lf 125357211287624) (lf 1728707) (lf 1728707)) (node (lf 110620845065368920025317422) (lf 8191020978444014092300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 116558702215179) (lf 8191246189211708604484) (lf 5435957261)) (node (lf 1466531) (lf 1008906382558887990) (lf 1466531) (lf 1466531)) (node (lf 52232909905947) (lf 1144042956669141064) (lf 52232909905947) (lf 52232909905947)) (node (lf 2040053) (lf 7305649324896429572116) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 116561118134283) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 116559775957032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212121) (lf 9371999957110039068772) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195149) (lf 7305649325995941199894) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453062800) (lf 1080990363466727526) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15906513093) (lf 139650863038590) (lf 15906513093) (lf 15906513093)) (node (lf 135805324288199) (lf 134702523793446) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 999900283084193824) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3473785) (lf 1044953872214982698) (lf 1138699)) (node (lf 792728653582860428) (lf 1053962166686400536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237781) (lf 1053962172457893978) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773485231) (lf 828753600296828940) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812111379) (lf 100064618266664) (lf 1044957172628963398) (lf 1812111379)) (node (lf 100617327796375) (lf 116558702215240) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253801626) (lf 8486529211176512684116) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17114783927) (lf 7305703368091958116372) (lf 17114783927) (lf 17114783927))) (node (node (lf 121506572230805) (lf 125353654517832) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369543813) (lf 128655746220072) (lf 15369543813) (lf 15369543813)) (node (lf 6913040483) (lf 1103496267310956556) (lf 6913040483) (lf 6913040483)) (node (lf 3277079) (lf 7969786155846221561878) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 1144050653250650123) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 1117009267364134996) (lf 7449747535) (lf 7449747535)) (node (lf 136905372803303) (lf 134703463465030) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178833) (lf 7674593222366639472676) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 7969930278730879074340) (lf 1335429)) (node (lf 56628540153895) (lf 125351036780568) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192783) (lf 1144040760733057126) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411962027) (lf 1103503967784779846) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 139275) (lf 9060024344) (lf 891820490707484740) (lf 139275)) (node (lf 16040452267) (lf 100066027552808) (lf 16040452267) (lf 16040452267)) (node (lf 14966907031) (lf 1026937269984591944) (lf 14966907031) (lf 14966907031)) (node (lf 132507191877809) (lf 6051207677487115059220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670533) (lf 116559776374868) (lf 117108525670533) (lf 117108525670533)) (node (lf 11946770586) (lf 1053962170041974874) (lf 11946770586) (lf 11946770586)) (node (lf 12913288357932668928030) (lf 8486529214475047567450) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 2089087) (lf 8781532965983954173972) (lf 2089087) (lf 2089087))) (node (node (lf 6375596055) (lf 1080980466318344203) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 1053967664244621352) (lf 48933703852101) (lf 48933703852101)) (node (lf 1603336999258325028) (lf 134700241240086) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326247) (lf 1044949472826228758) (lf 3326247) (lf 3326247)))) (node (node (node (lf 565253) (lf 3424615) (lf 909828290939273254) (lf 565253)) (node (lf 2751782949) (lf 139649520484376) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 1026920777310076982) (lf 1728595) (lf 1728595)) (node (lf 1941677) (lf 5903624713299868942348) (lf 1941677) (lf 1941677))) (node (node (lf 1695883) (lf 136348502523928) (lf 127557845844056) (lf 1695883)) (node (lf 132504104607889) (lf 119858311430234) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287234073) (lf 1144037459110920264) (lf 53332287234073) (lf 53332287234073)) (node (lf 1666396739890462770) (lf 6493974571253223391252) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12282159251) (lf 139649520484363) (lf 12282159251) (lf 12282159251)) (node (lf 5033730115) (lf 1080990364876013670) (lf 5033730115) (lf 5033730115)) (node (lf 17114587295) (lf 9150621011627589025888) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 7231817313704694988822) (lf 3318163) (lf 3318163))) (node (node (lf 106113677910173) (lf 1035951066443415563) (lf 106113677910173) (lf 106113677910173)) (node (lf 129207314768067) (lf 1026920782142144566) (lf 129207314768067) (lf 129207314768067)) (node (lf 56631493189671) (lf 1103473179177041956) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473717) (lf 828753601639006240) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2751602693) (lf 3457393) (lf 7969885243834116915238) (lf 2751602693)) (node (lf 15771984035) (lf 126450682888216) (lf 15771984035) (lf 15771984035)) (node (lf 48933972369429) (lf 136352327729224) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192090855) (lf 7231799293808627335180) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288604689) (lf 123155772080139) (lf 8191291225207982391364) (lf 3288604689)) (node (lf 169328146415636) (lf 1116992773615976502) (lf 169328146415636) (lf 169328146415636)) (node (lf 1558297154224209946) (lf 8412697198885266473044) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 8523817079) (lf 1044925283435839508) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671595675) (lf 125357211287563) (lf 10671595675) (lf 10671595675)) (node (lf 55531042054213) (lf 126455380754472) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025179297) (lf 9371999958209550696550) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326221) (lf 8781388851895389683734) (lf 3326221) (lf 3326221))) (node (node (lf 2886000675) (lf 1117019160754192486) (lf 2886000675) (lf 2886000675)) (node (lf 14832672909) (lf 125355869110344) (lf 14832672909) (lf 14832672909)) (node (lf 127008828350631) (lf 1103500667102363686) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162439) (lf 7674728328156437577760) (lf 3162439) (lf 3162439)))) (node (node (node (lf 614411) (lf 3416479) (lf 972878686393663536) (lf 614411)) (node (lf 1062946280693858444) (lf 1026943867054456856) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 1026943873228505184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372026984762366017710) (lf 891813890684928012) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 9060286504) (lf 1044957173836922968) (lf 10134659219)) (node (lf 1107986675685277846) (lf 126454307012680) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810651) (lf 9371972926716181774420) (lf 1810651) (lf 1810651)) (node (lf 2039929) (lf 1044931880505704468) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 128652189450312) (lf 121506840682637) (lf 121506840682637)) (node (lf 56629748359235) (lf 128649974579240) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181492323) (lf 1103512759985618956) (lf 7181492323) (lf 7181492323)) (node (lf 3195163) (lf 936849887629803542) (lf 3195163) (lf 3195163))) (node (node (lf 6778298403) (lf 12886179864) (lf 6778298403) (lf 6778298403)) (node (lf 6375989319) (lf 1053962171115716698) (lf 6375989319) (lf 6375989319)) (node (lf 131957033582820) (lf 16443572408) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342673) (lf 828759099465662500) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 1044931881579446308) (lf 548869)) (node (lf 94569074278532) (lf 125354795368472) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 1035951071141085280) (lf 14966989007) (lf 14966989007)) (node (lf 61030076801099) (lf 16443572286) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 3473791) (lf 7305793455477668479024) (lf 1155085)) (node (lf 7449485359) (lf 1035953265466703896) (lf 7449485359) (lf 7449485359)) (node (lf 14564352151) (lf 1080989267780304996) (lf 14564352151) (lf 14564352151)) (node (lf 1974385) (lf 7969876222341210996748) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 126453166161960) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 981901277469032532) (lf 12886417590) (lf 12886417590)) (node (lf 1810645) (lf 8855491114249139077204) (lf 1810645) (lf 1810645)) (node (lf 136905775456473) (lf 127555698065428) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 990878240020267148) (lf 139647037456456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1468229558850879559) (lf 1053958868151468072) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 15369789603) (lf 134702523645972) (lf 15369789603) (lf 15369789603)) (node (lf 3178785) (lf 7674728322658879438870) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3473761) (lf 1044957170347261988) (lf 1204363)) (node (lf 10847144907794660253730) (lf 100067101294616) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12396716473473078771728) (lf 1144050656337707128) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1062978719843958954) (lf 134705745313866) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385055) (lf 9328721944) (lf 909835988728627270) (lf 385055)) (node (lf 1369121227842846736) (lf 123155772080168) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1108004269683425430) (lf 1144030862041055304) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1085498367919587536) (lf 7305586274501646270484) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954848892909928580) (lf 123156846174304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1432213954964602910) (lf 1035951070067343456) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15101321423) (lf 9150639022727563657306) (lf 15101321423) (lf 15101321423)) (node (lf 140204310388959) (lf 1044943975133790228) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10671579287) (lf 1008926169741606923) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 1117019159478976552) (lf 1663051) (lf 1663051)) (node (lf 128108474425509) (lf 134705744887830) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244331) (lf 7305793443383040573466) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3441003) (lf 1071957877524906022) (lf 4630814725)) (node (lf 1342097980609806346) (lf 12885491736) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6107586579) (lf 9371972910223507357750) (lf 6107586579) (lf 6107586579)) (node (lf 62129856897103) (lf 828743704692031500) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695903) (lf 10470088744) (lf 936857579513495614) (lf 1695903)) (node (lf 1080969475564880016) (lf 131952939335792) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101272277) (lf 1144039658134208584) (lf 15101272277) (lf 15101272277)) (node (lf 2023651) (lf 7969714097152671875092) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346069) (lf 1008906381149601846) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161584323) (lf 1144042958682570858) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 9372026976508780085344) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178761) (lf 7305631311597431685142) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454621) (lf 1035953265466703883) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027415693) (lf 116561118855252) (lf 14027415693) (lf 14027415693)) (node (lf 13208400238163494748198) (lf 1103496268921569316) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211583) (lf 1044926383752790048) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4899282961) (lf 3424627) (lf 1044953871946547238) (lf 4899282961)) (node (lf 95119232770189) (lf 1026937269984591896) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 1035944475413495892) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507192058031) (lf 7231817308207136849932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940557) (lf 131951865233419) (lf 1044957172494745668) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 123158188490848) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733373595) (lf 9371927890719907987540) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798647) (lf 7305658332095684329492) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698143899) (lf 116557292929096) (lf 14698143899) (lf 14698143899)) (node (lf 97926681115941660810297348) (lf 105565330522152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 9372063010803357253738) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293455) (lf 7969741119849947774998) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 1117021358502264843) (lf 11476967587) (lf 11476967587)) (node (lf 1062970472298791052) (lf 139649520484424) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 9076870068535266394278) (lf 1103489672657010736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 7969885240535582031904) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 891802890870964260) (lf 286739)) (node (lf 1026915284114751620) (lf 136349911810072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 1144037462198173792) (lf 16040714443) (lf 16040714443)) (node (lf 1630363545429098570) (lf 1103500669115629636) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293082253) (lf 9060024331) (lf 7674737344151785357360) (lf 95118293082253)) (node (lf 4228243495) (lf 1144039658134208536) (lf 4228243495) (lf 4228243495)) (node (lf 16577667271) (lf 1117019164310962278) (lf 16577667271) (lf 16577667271)) (node (lf 1657386792661942320) (lf 8191246158425383026700) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1220629) (lf 131950724382760) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1053958871507091540) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034767) (lf 9372026969911710318676) (lf 53332690034767) (lf 53332690034767)) (node (lf 1121531563521933528) (lf 127553281441812) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214846487) (lf 1008922873824018516) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 1080983764853276712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772442819) (lf 1103500665894404116) (lf 15772442819) (lf 15772442819)) (node (lf 3195173) (lf 7453376400973216923670) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3391845) (lf 7305703377987562766374) (lf 1597587)) (node (lf 127005875298467) (lf 119858310889496) (lf 127005875298467) (lf 127005875298467)) (node (lf 16174948559) (lf 1026926280371372086) (lf 16174948559) (lf 16174948559)) (node (lf 1941739) (lf 1103503968992739416) (lf 1941739) (lf 1941739))) (node (node (lf 1187979) (lf 123154362794008) (lf 127556637884486) (lf 1187979)) (node (lf 1369155862660448272) (lf 131951865233448) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53332287332425) (lf 1117012562409111624) (lf 53332287332425) (lf 53332287332425)) (node (lf 1085497268139327664) (lf 1044917586854330388) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 30238650343447) (lf 126455380754443) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115221553312) (lf 1144037461124431968) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202833862815) (lf 9372063002007264231514) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114710238) (lf 7969930269934786052116) (lf 17114710238) (lf 17114710238))) (node (node (lf 53328528793625) (lf 1053962166686400523) (lf 53328528793625) (lf 53328528793625)) (node (lf 13893198019) (lf 1144046255204073512) (lf 13893198019) (lf 13893198019)) (node (lf 128108474179749) (lf 1103492969715548186) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178801) (lf 1044953871141240858) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 7674728331454972461094) (lf 11074183301)) (node (lf 11745468587) (lf 128655746220056) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 116561118134344) (lf 14295916739) (lf 14295916739)) (node (lf 61030076833839) (lf 7453151215494289850380) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 139277) (lf 10470088776) (lf 127557845057598) (lf 139277)) (node (lf 1499315) (lf 100066027700278) (lf 1499315) (lf 1499315)) (node (lf 136354476007636) (lf 1144040757645852744) (lf 136354476007636) (lf 136354476007636)) (node (lf 1859763) (lf 6493992585651732906004) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 1144014369366392843) (lf 2214797333) (lf 2214797333)) (node (lf 15235342531) (lf 100067101294632) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 9150621013826612281444) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293449) (lf 828752501456273430) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453079196) (lf 1117018059967332363) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14832722061) (lf 128655746760810) (lf 14832722061) (lf 14832722061)) (node (lf 135805726957799) (lf 1103512761596231716) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326271) (lf 891813892027105312) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1188989886728896516) (lf 3408249) (lf 828759099868315690) (lf 1188989886728896516)) (node (lf 130304007577765) (lf 1117009263874179096) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 1144030866470584404) (lf 119311307530389) (lf 119311307530389)) (node (lf 131407411994831) (lf 8781343810401557757964) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 936845490254913676) (lf 139648446742539) (lf 1044949476047454278) (lf 936845490254913676)) (node (lf 101717107859607) (lf 131954281513072) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 8855446078252865290324) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130743) (lf 8191102047635353419796) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397517) (lf 123154362794056) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 116561118134312) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976446263456) (lf 134702523580428) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162391) (lf 7231916392896497319958) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 1117024657037197323) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 1035944474071318612) (lf 5436465227) (lf 5436465227)) (node (lf 9076870067985174806694) (lf 134705745100848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244363) (lf 1044953871543894048) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 7674737337554715590692) (lf 1106053)) (node (lf 56627600613411) (lf 4832165912) (lf 56627600613411) (lf 56627600613411)) (node (lf 8781650092566125297862) (lf 1144039661221429348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13355938164155175485482) (lf 1103492972668338246) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 11610988677) (lf 10470088728) (lf 108863999754302) (lf 11610988677)) (node (lf 11879702695) (lf 1144046255204073496) (lf 11879702695) (lf 11879702695)) (node (lf 14967005335) (lf 1144046259633373296) (lf 14967005335) (lf 14967005335)) (node (lf 132507192107185) (lf 1044957168736649228) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5704425477) (lf 12886311047) (lf 5704425477) (lf 5704425477)) (node (lf 1458330) (lf 1008926173768187994) (lf 1458330) (lf 1458330)) (node (lf 69825364451407) (lf 8855446081551400173658) (lf 69825364451407) (lf 69825364451407)) (node (lf 2007261) (lf 7969876226739257507860) (lf 2007261) (lf 2007261))) (node (node (lf 4228112411) (lf 1035944469373550603) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 1053965465221333032) (lf 48933703852103) (lf 48933703852103)) (node (lf 55531981545509) (lf 1103473178237517846) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227943) (lf 1044943975268007958) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106501) (lf 3539301) (lf 101166210334758) (lf 106501)) (node (lf 1035927981531652230) (lf 128654404042776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16174948497) (lf 1116998272918945846) (lf 16174948497) (lf 16174948497)) (node (lf 16175177901) (lf 134706148212846) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695889) (lf 126450682494987) (lf 972891881070067792) (lf 1695889)) (node (lf 106114751766673) (lf 12886311068) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972287513) (lf 1053965465221333064) (lf 48933972287513) (lf 48933972287513)) (node (lf 811091) (lf 8191048004439824875540) (lf 811091) (lf 811091))) (node (node (lf 1252030385236410391) (lf 136350985674872) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 106115221553312) (lf 1117018062383415396) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202699612367) (lf 9150612004428334268512) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195139) (lf 1044953870738587668) (lf 3195139) (lf 3195139))) (node (node (lf 1297089471455674384) (lf 1144034161180262490) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15772246211) (lf 954863188104085558) (lf 15772246211) (lf 15772246211)) (node (lf 9003074085041038983332) (lf 1103496268653133856) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375413) (lf 7969732118148251156512) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3342703) (lf 8781532975879558823974) (lf 1237127)) (node (lf 15772000427) (lf 119852807815192) (lf 15772000427) (lf 15772000427)) (node (lf 1728659) (lf 126456722931784) (lf 1728659) (lf 1728659)) (node (lf 110621361578709332567638062) (lf 1044916486805815308) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 270353) (lf 116558702665812) (lf 1044943978355015748) (lf 270353)) (node (lf 1466515) (lf 1035927980323160118) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 1117024657037197384) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007269) (lf 7674584206371291693076) (lf 2007269) (lf 2007269))) (node (node (lf 1270031589404983306) (lf 116561118584916) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1613893) (lf 119858310889512) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 9372026978707803340900) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244301) (lf 7674584207470803320854) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 1080990361923141643) (lf 1335331) (lf 1335331)) (node (lf 14027366541) (lf 116559775957064) (lf 14027366541) (lf 14027366541)) (node (lf 135805324288167) (lf 1103489671985922086) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 891800691847708704) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106507) (lf 3506553) (lf 882806693846089776) (lf 106507)) (node (lf 1062946280693907620) (lf 1080983764853276696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 1080983770222166106) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773452495) (lf 7305658327697637818380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812127763) (lf 100059182333963) (lf 1044953874362466378) (lf 1812127763)) (node (lf 135801968320663) (lf 119857237147720) (lf 135801968320663) (lf 135801968320663)) (node (lf 990912328639266970) (lf 8634103163766457532500) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2023655) (lf 7453277320681902964756) (lf 2023655) (lf 2023655))) (node (node (lf 121506572230797) (lf 126452897726536) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 131954281152552) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 1103500665357533196) (lf 7181475939) (lf 7181475939)) (node (lf 3293463) (lf 1044931880639922198) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 10469310488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 1144030865128407124) (lf 5302214727) (lf 5302214727)) (node (lf 136905372803301) (lf 134704134553680) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211601) (lf 7969741127546529169444) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 8191291207615796346916) (lf 1597573)) (node (lf 30239724199971) (lf 128649974317080) (lf 30239724199971) (lf 30239724199971)) (node (lf 62128917192777) (lf 1080992564973011050) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411765419) (lf 134705745281094) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 11543830552) (lf 936856486981271620) (lf 253969)) (node (lf 16040452263) (lf 12886179880) (lf 16040452263) (lf 16040452263)) (node (lf 16577716375) (lf 1035944469373550664) (lf 16577716375) (lf 16577716375)) (node (lf 132507057856721) (lf 6124994653782087483412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85771907383428) (lf 116559775957003) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216672815) (lf 1080983767806247002) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321435) (lf 8634103167064992415834) (lf 15101321435) (lf 15101321435)) (node (lf 69826438225983) (lf 7453376399873705295892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375858207) (lf 1117009264881107028) (lf 6375858207) (lf 6375858207)) (node (lf 5436416069) (lf 1080989262411497512) (lf 5436416069) (lf 5436416069)) (node (lf 1603336999258325028) (lf 1103489670912180246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457321) (lf 8781587010278994346006) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 936849888703545382) (lf 1409392645)) (node (lf 3288670247) (lf 105565330522136) (lf 3288670247) (lf 3288670247)) (node (lf 6107603027) (lf 1035927976699035702) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 136347495104523) (lf 1071975470918910040) (lf 1302663)) (node (lf 864788446912544912) (lf 123156846313568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769369) (lf 1035953265466703944) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023669) (lf 828750302298767380) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 139649520590974) (lf 12282224791) (lf 12282224791)) (node (lf 5033746499) (lf 1117019161895043174) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 9371981940512506298464) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3350935) (lf 7305604289999667413014) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954589) (lf 1053965465221333003) (lf 123705863954589) (lf 123705863954589)) (node (lf 8634058124478159274122) (lf 1053942379906416694) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 65428391780423) (lf 1103478676735262756) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506485) (lf 7231871362397781671968) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2751668229) (lf 3482023) (lf 1044943976341749798) (lf 2751668229)) (node (lf 8633859947400709554314) (lf 128649974579224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734814781461) (lf 139650862661704) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735787) (lf 7305586270103599759372) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436088337) (lf 125354795655268) (lf 1044949475913236548) (lf 5436088337)) (node (lf 1499191) (lf 1144014371380248630) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 8486484175180238897236) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8121147495) (lf 8781388850795878055956) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 128655746220043) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734143692805) (lf 128654404042792) (lf 46734143692805) (lf 46734143692805)) (node (lf 123710025113761) (lf 9150666050922397696102) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162383) (lf 828753600967917590) (lf 3162383) (lf 3162383))) (node (node (lf 3422871587) (lf 1144040757645852683) (lf 3422871587) (lf 3422871587)) (node (lf 15906414733) (lf 126455380754504) (lf 15906414733) (lf 15906414733)) (node (lf 135805726941351) (lf 134705745018918) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211591) (lf 7969876233336327274528) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155211) (lf 3359103) (lf 999900284157935664) (lf 1155211)) (node (lf 1433647) (lf 1035951066443415576) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1053965470992777312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8855513644349823500462) (lf 936849886958714892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 9328721960) (lf 1071984269159415896) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 128653330301000) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 8634112170965712289876) (lf 14832853149) (lf 14832853149)) (node (lf 206716307161176) (lf 882806691967041556) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 121506572181645) (lf 131950455947336) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630151028807) (lf 131948912115752) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181459491) (lf 1103469879568367636) (lf 7181459491) (lf 7181459491)) (node (lf 3244315) (lf 972878684648833046) (lf 3244315) (lf 3244315))) (node (node (lf 6778331173) (lf 10469572632) (lf 6778331173) (lf 6778331173)) (node (lf 7449731143) (lf 1080983768879988826) (lf 7449731143) (lf 7449731143)) (node (lf 136355080093924) (lf 134706147819630) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227987) (lf 7305703376888051138596) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p41933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a8fcc0e903991f8605691f902651d8e056875f0ec621e443587470fc24a860368ba9800e0e021dfc085077d2e965d28ba90c9a2eba94fc059052e032a94ec39f08454a6e91481b8a52f065c03c9296a5330b8c8ef529781ee0b8c912528da51a0efa94ac74b0f4d4a4e1f7833f25230e641c1528ba51602b2947c7f508494a3601280caa5171d8c944c74b00dd1da63b480aca50f11dc2675285829204ca896c54722594a0e3a587f8a49f052492752438ebe02b243ec5f104110846108822690cb21f443286bc8f37490c3cd52818d4a0b1a93fc23d007601aa93ec74b0f6549ee0a480d7047e0a0c8ef52798a8e10a293bc18b24e9477e902881d0f360894007800523bd48163a78777240947de8fb8228a4eb1c7c19447cb90a61f2a939c6a5058549c63b9877ea3cb005405691e50e6d1eae40e87aaa4df0a6434247d990d61f62936c1e704f149ae34d912ea4d30cd418847e78fa21f9a933c17922c51e0e3e6881d0f05484690880aca4cb012c133926383ce081a930c7610159479e05691e702ad44b60568429225a1d7a92fc2990d4d497691481b2a46b013c91a525b8dfa0c3292cc0cf011201b492bc74b0ead495607b8130a38f01648e35253887e118a123c07b048d494691e879f84861e7c43a524f81ae063c0d98131249b1dcc3c5524b90a61ea2924c2b9040d491e3fe87d10eb949163d59243903a1d6a90ec07f01ca09b490e473d8e7a1ff2505ca0b022a2c3a920c29704611e7e42f879ea36b10fc25c91b48e871d0c40451c7852e471a91fc4cb061948f636e8700902721f4409515d8a9a45bc381487190e621c23b3c7670159200e43e88028f471e8c8ae82a6a477071c19a51c981c6472243fc88110fe46b23b5c76b10f61d2291cc409019548de20a853ea46b079410352338eca1e640568653045548c605691e50f4948be43c87a2a45b07742e0822aa45721ac3cb52298f161d2e435874aa44308fc9105227829206ca912c0ad23f204e2911c34507d5488601c806a8eab21ec3aa51cda39a0aa290fd10b1059475e35e91d710594876025809aa43701ec0ee9209049248663ca921790f61e928fbd1f70f2d48560c69213815a022c908c75f10f21d4a8f9c0d305511e4e3218b408e7f1f9c39ec0ad0e7e1da239ac7930f361cd439e87470fca47ca907c763015947ce8f9806ea41b21ac3f0520b8f3620743f2520983ba089a903c33f0711481603580030261480e04482a724031d543d8c87b0f6147fe04291fd8806032a8fdd1f9015947d68fa80ac8ee721ac3b94a259442190c51251f98ee647de4358762a3eb1d948a981308f6b1cf43da51f3800e0e0a8e4c07f02f247223b7c8790edd47c601d80d7029247be03591cb815a472c3a351ed90a61e028afd15f054d476e8ed8792a3d7065409851e990f21e4a3bec87b0ef91f7643c87dca3cf1df48f2c87b0ec1478e3c381b4a3c303f40a047758eea214c3cc51df826201ac8eec76f23b721e43a351d990f61daa8ebc88110c5452e042914aa3ab1cf43cd51d39106211643e884484231e6c056873d0ecd0826104801d042147460ee8224a39f0a9c8e6c0ad0f5e472e43c875ea393012404d51c783ca08c242ec47702491d063a0885ca38b1b743a28722a387007c0188206a38312942538411224946fe2608a3ca21b1b7488651bd8cca1caa8ddc4bb083e45ca8dcc6d909921c4a8dbc1ef03e21b4a8dac4652367202438187438e8621da3a2c74510fd46c604883eaa35f1b7c37f51ad8dba1c928d5c86f0f7321f43dc47458e8a21b438151a98dde1b541828712a31f1b548c751a78dba1c0a8d2c1eb0065468e40284648f8722043e151a18a96467e401887d1045467621f8464a33713f438d5199859a0874172486790ce1af28cbc4370d5520164398804a32b1ba43955193900220464408810a3232044440886ca31f17d4387518d838e15c28c5c4db0d7a20544398866a3130c5c18c82d504bd1eee43987baa30f0cd48c2c2bd056a032a34ac6950e35460e016802f0b2546060fa829d04bd45fe3609118a2fb0a6c12f517b8a0e18e41b883e0a2f310fc2238363002a1f5443c8732a2ef18bc27e83b907c145d6390868b10fe220442c51738dfe45c62a5916f90e221cc412516d83d2079c18d51698a0245a28b5c50322d30cc40e751678202047a8b2c08508160d2c1df516381fa047a8b0c5cb0da5457e3c9915d90f21eba8adc0b3016e14fc37984a68f8b21e43e25159816e031c0e6515780b61bdc1c751558fc6454e4298774a2a30e3c8a7c5cb0baa1b4a8a6c0bd018600ca0f5c1e903d61b4a8a5c40d077d4526376870ea28f1c3426751458c6a18f460951438d4e1abc14c84150195450628183e6a27f1b1c36684a4a27b0fbc213513b8a22153a89cc1a30399075628183ea839f075405981cea26f18f438d51358abe44ce203843aa26303140e8512f81d20cb4163512d90f21fd2254c2990d05128e25486c9094515962b2871aa257155c38d5129834a07342ac871aa24f1014892c05b06860e3a891c405087544860d2855f223f101c29f511d8c7a446e36191198a161c6a88bc7010b364456437882f90fa20ba889c6c3222318f4887c5030e354436380872310da442e440887ea213042c0b5510789761c12882c6e10e05114622784510065440e0f6829b0471) (ReplayFast.packedGroup 6 0xcd29dac815276721c438153b1880e10e406553af80fa01ec319862b138e274c9d6c5770c294eae21f84dea7531f9490691d5241e002c11353a780fa0fec41553a580fe038c06553a38036081a9d0c4fd09ed4ab695685c4a73f1e240d9539d877e0d140ea539b809e08329ccc7550fbd4e5e1c192b100dd4ae60d280eb25714e5643d915502714e4e3b78752a7230a14191538f8dae08329c6c5890c414e2e14293898ece4e1e3e68322a70b034c0219212a70714140c45381807a0e541c1937fa56201b29bed08b21220e84843508b872a0e6c845537b810214b429180cb004205aa9bcc53108a613c29bbc63d07d14dd62759108a6e71bcc3955371834e05029b7c19124b94db60cd82e302614dae22984f90a3e13c29b4c0d50086022a98dc62d26354d9e2b0871aa5cb16449725365a39205e4024827102524d8e28393618db21c6a9afc5090e350d361a7834d0da54d7603d828b24621da4009935b8fce0e028f3c07b0516479a918c07b051648c29acc50307c14d5e17192550eea08929aac405071d4d4e3348728a6a30a6439551db83b249fc8ed8224a50303b4940534f87e620aa9a6c6f30a521cb29a5c037073e4d260369347a4ae022a9a2c7510ffa10a29a1c04f22c54d060d58140a66b0a6499a533f8c5e189a99ec5830b614cee14c869b05854b0602b92c0a6731a8c38d533784de1c6a99ac2c5266718d438d53318ace451a997c19702ad4cb6167831aa65718d488c53298d061a04993c5890c4d4c9619d8380a647198406553218c6209ea98fc1b50f13022c3aa8788a63b0d1c1bc531b8b06189a98cc76d0ead4c5e3158626a62b4a0c21153138ee604ca988c6870bf94c3e099930da2a60052921d30b01c6490a985c69f0e354c262d6871a975320ac3b487470fce2ea4037530787be1c6a982c6d50e3549360da924d0265478e41591e2a51f20ac947530388c20462980c13325ff49c40ac52fd8046081a139c2730e354bee283871aa4f3104c89247a7a4f21e9a97cc33b07054bde3798728a5eb1fd421152f38c5e1c6a978c5af06f14bbe07b818d25db1d4c3bd8156a5930d0c1bc52458082076c04592450499092603d81db04914af607581cca55f05f438d529d8a0607421a3c349068e1b4a94bc6f30a521ca2948c8290a954a16141823b240549ee09285090309480e0698041240549e691591d0a4b31c343005243a5c610ea3e3d2170f8d48ce37d82fa8f0303d43c042f985f21b2c180521ba4160e0a3d4c7a90f960c8a124c2810491480e03b9202a42701dc9095215852248ca8bcc0d1242911162229178a2a3016c8a8520787ee4aba8f8c18f23e11e061458780a2d7036c94e516987e649e28a4c28505592206147929690f70fe4903487980ee4962439c6d5229121ae285916a90d314248b44867831e4b22431c05b2579217e0c7928490af063c93d485587e24a42429c28924352136027820682af01e40ab415980f205621d5c07d07550ea603e83a8811701dc045408d80ee0232126c07b04990eb603e83ac849701ec125484990e6219a41ec873107920c64398830889321ac224473990d61ce23b6c86b0ed920ae43c92428e6721e439947eb90f221323e9c8790fd51f063e987c08f431f4c3d04829905620a240cc82b1031202641588089087217c424483f90be20fa3f4c85f0fd120ce42f88328e77220439d48399102210a40fc88110711f463e88856903b1f4440f47fd8fa21ff23edc7d10fb5206e40e88548f2320743c8480f90a6206a3ffc853101d1e36429878c8e6f21ec39b47d790f61f5a3c7c87b0f1d1af643486bc8e77218c35e44498ffe112200ac73b00291ce639c80148e6f1cdc00a47338e66005292ec0d724b947ae07b91eaa5cf0634973524180b249028dcc6ed237146060419180a2fb020c8be51458c7245128c7c04f22cd44d607591348b671b5c2d9423180b208c211cc059047108d602c823484670164119423780b208da12fc08304bd1c3e36a870e88f71b6423d438f80b60e3a0a0c0570281026e03f809a8b631b5c2d845b78dae16da2dac6d70b69120636c848088fb1b6423e44798db211e223fc6d908fd1c4636a87108e271b543895109810244220b5c08102d5440e375918e8f47016488142498f460922975c1530369497692e806aa5d3068c8f0c05723c14b9e03c80f502ad4b962c78032a443036491052e387b61592970c6390e354b7e02b81a302814b7631e82768f630a1406e82a68f0301ec0cb878102ad1e963d887a4a5b718f41f05255832e0b8c92a52d9804200bc1c752d78d324b562b3843aa5a706942ae81cca5a311d409447818f020932967c53f259b114c27b524b8c6209e23c0d24b0f011f3640e87cc8f2f1e5c43587c8a3bf066c8ef47f38fa21fca965c7530ef721e43bd408980ee034c0208088a59303cc0a18130a58f02040d492baa58b07fc88b52c380b2068c1778140a583068c06552bf83ca0832918d23104991d9614e8684815b1d9405652bd81da101406552bb81da4ae620380caa56f1a2421252b58c822eba959c07b24494ac63ee8746a55f01f439f9292a55b219441d4761815a1fb43b052aba49a06e28fbd1f70159474614491d0a55303b495252a78fbe1fb643d87eca54b020c14a80ca94f701a453d475f815a1d7c43c874700de001410852a38576)) (q (ReplayFast.packedGroup 6 0x14c2d7820ca893014c019544783b6091aa22c58b28871be43695441856e18f404982788f4b0a0415387a5048d50fe31c85b4a87b0a040ed824ca8771a2415649c78816271aa1cceab1d5a122475351fb831e47ec09b54318c22506e1228314a81f206444488171086190c30782c98d621c82160c2c9016a0b02a05c33302f61c6a9f9c2cf0629145e28b86510e414fbe285809903114fa6885872093b706b42a649d78aea166a4d5c5c5103e20b24cbc805110925e6280847891c7114c27941238252006c0914895912a238a45bc6430e4522564bc89d7135622544ed88b70992265a45bc4ad2826045445b49d7912a276c27f89d6a7bb113423c49df8c561c6a4e3c34b071d25e64bc89df138e141c4cb53db8c6e17f29e9c63b0e354f3e36a9136a79716649e2c831108d4efe31986aea75f18c438d4dab8bee4f4a4efc89513b6275e36a93bf0e35271e9f7807900fa271c9d589d6938f271c4ebc4fd1355271e4098823102a201425793cf13be1c6444a89db087e1444231854b06ae0d7420f89c713ae17dc2d886c70e1d274e288854c937b13ec226847a925f0ee49b54895912a21bc9e54895a816271c42288952782274a44ac845112a4ebc409807900fa24bc4de93dd0e361b64a0d93da925f211444a93af278a204c9e789df00f201f4a0689ab125e1c6c03c807b11c6095c0b18daaa78b204c9e789df00f201f49e2489590264f3c4ef807900fa22549ee89bd278b13f4a074895a816271c4eb8845102620bc44a93cf13be1b7437e8077286226f49f9899727d211fc23d8357095a166437f857310ea4f143a089790bf2107c345863f0c420f341e08e92a7e7502c4e38845112a4f3c4ef86dd09621bfc43b892f278a20a4a1b835727e550de401882f0b321adc231543190262254a18899727d2131c23d5431902601e403e93ab13560ee403e881300f24eac9b589aaa843113423f540ba79621bc422940b279e277c03e807b0c6618b4a1089d6a8174f2c4378813281626f49ee94278dae1c6aa05d40b06ae01f49e5886f102601e444a9431132e4eac4d58639096221dc41484fd125e4fce471809927e5502e03e93cb10de204c03c88952862265c9d589ab0c7212c4436910b108a200c9e789df00f6118c21e86b7284e502aa1ac4fd013250ce0b18186a84f13f436e8583077213c4a138620a8634f3c4ef807900fa4fa4a0689ab09f650be1b8847ea79725e49e789df0dba4f2c4de84bb0e0550b637d84aaa8571bec17e5429889611f2a13c63f0a1a1c829e5d3cf13be1b744bc93cb0e05508e4218614a797225425684b5132e14049e4c44b08f54f0e1b885b4912b238c9e493c3135622544de810f0a0a1c6c36c8997282612d44bc53c9a78626ac44a89bd2792275c4978719279e277c36e807900fa01ec31889d30c86184c423884b108a21c440c885b284613729e1d42727864f2aa13c895137a506ea0d88e2a84b095c18d53c3912a26f427c93cf13be1b7403e807b2786274c3218613108e210c4228871110e216c39094238a1a1a2c37f8419095a15a2a10c9d30c27190c309541f8b061882a0dc4f902c6505e18b93fd8d8a1c6a9f2c1c7066522569f289970962043c9fe810f112a4f944cb84b1282e504c4d5807d00f6152c286941b10de200c42284650d6e18544e9941d89fa0ee4278541ba79e277c9f28997283312c48d35417a826114c4d553e588964f92a01c8230a954f964718895279e277c36e8509116e12fc38188771052152c286851127fe26aa44ac895097e22da44ad403132e043c9e789df0dba225403a807900fa1bfc43788770f72204c422882927d24f9426e854d135606b447184fb023604740b1818509ee0c6418b82cb0d9e0b5416e803303f20ef41a2892f13a609ac9e085b5138d4f96a01899710264fa49e789df0a1a14444d584fb27ca13caa0ac5870065503e4d5940d8a2213729f4c07900fa10f422693e8a8071064087807d00f612c4a0989ab2806208c401884508ca11ac35b8357281d500e08784b1282626aca01940d11c5504e03c807d2756504621f91a3a3462052a07d1772815503627f81ad09624f3c4ef86dd02c606140248703021e225403a807d00f621bc401884508ca10f435b84f7062e040416a8033077a502e30a89d2a80712c42a693cf13be1444a0189aaa81321bc381540789fa501636b92e0a807114c28688e3280313fc9ffc16309e54ff64118825100621c423293fb8d661c0a9fcc11d08fd4fde2c3858500654fd6258846508c6043c1ab93f383120fac0d684190aa54fc622684f0a7df26f428288e2a7db01f403d8612a5470acc95153eb8d7e1c6a9f4c4df13554f9e33580ca838b07140df80caa7cb058c47153e390e244129f0c62d0e354f7e36192f2a7bb01e403e84f90a024f6e4d593ab132d4f6615c8334a7af095c31153cfa77e01e403e93cf13a64f5c38d86d90d8a1b5c4cb89c72782238c42583171032058c9d589aaa7af1bcc03c807d27ae212c40c84fd13561374286872ca7af4f3c4e986f300fa01ec30993d58c7e1caa9e9c5830b654f3e9e793bf0e361b1449793d184ae0c529e7c50b11c54f3615c86aaa797275c9e4c637125d4f1e0f3825ea78b18bc31c89d32782271a9e1c631125d4f0603e807b27594efe31e892ea77b1bfc9ddc871108d4ee615093b7835a) (q (ReplayFast.packedGroup 6 0x5c01186390c7a083a484c2e31fb124160a4814f1d51210602d80590cca17b2111d0990e1a53e411184c90f67227401080171202049408a8f32844753e406180b10876426438686352b2655bc3548665120a197c484857d0c7e1a1c47e822312050df6401846a844722740308065060a23d4373888f0e1a12b402d80570042005c420822304423dac7bb8f97055a0df43d98739099204440928eae9ed70c1447a889d0e1a008400b814505c613240928f0e9083016402b8f6b0b8a0524ac78840a9f342643869593060a1ba406180b100b2015cacb959b087655bc31a86a90c7e197c3328069128625dc4bd82cd043a1b9c2be8f6b206a17140a2824129f220eaacec50b0399566e00b80232b0e0834abc805900d2250c4bb821d20c5565e3748059002e008c45095972b0e0834abc90632b33087445a5597914a1b5406180b100b6016421d956f0c6a1aa433288b5043a417c1ca90552b2b0f4c38d559391f2254403488a29f9701647e5559184c20afaa94d529112d563e4148550925307fc494558d89fe1c6aac5c05900ae56261678302a493005c0119249060d561e02c9063047a408284cd1b92131561602d80571ef605247e7509980b2015cac282f921315616374871100b601640128017004617dc1bc820d2b0a42a481f909f20160e5411e88fcab0b1ba438894f523293ff611f823d1ff9560e47e9581928608744bb5099818602c402c805708763df481f909905c6228447a8069128555fe11f889caafb015c7be81491fa155ee45288af1166500c454557980b60164abbc5810bd555d602d823f20f155ce00b80230419500ea889402a9eb030c05894f4aae318f48cd556f8d3a4652950c74d0fc60e64950539183224e42ab6c283275155ae1418210aad31cd41135567821204040c1554b859e0c5a965c0d50332135c04592cb2a95559619d83930701558e0ec95618522089aaafc125023e142423c555d88464a2694487f8aab71f643f75559a29a0e3aaabc413071d55562ec94a49f973f2c11f8fc6aaa7031c05b81d2aaa319bc2c485e4aa9f0a6c0f6826522fa18ac161554d8f0e06caaa5c0f502b1552637a872aaa8f0a1c069920eaa8b46dc1185543a232026aaa0c19f052649d2a9fc19501ee04e2a9ec19d0ecd54ee071816f013554e622a83530da554de05880af068a01440195535851208aaa99c19b02714de627e83b126f14c060ca80f702864c02a98c1c9086a15b2a97d3a5273954b64218816aa57281c08a8b0aaa530454469552780b208cc01480caaa4b21bc4178598aa47112ca90c6fb0da5547e37785fd0e1d202e1ae846b100e202c41987c10b3e547635c82dcaa370d74a8cc5770b31545e282856caa2b1bd439651ab88a613c44e384aa8d6b1ad4419859b0d621ae438091ab05b91ad63de887505ba1ad4380540f8a22503c35b86b30c1e544e8e98720a81f1444a0795088f7f07fc16e87bd0f7e20cc404859b0d6e1192a88c4af2a1f0d74a1b445f8d6e117c2cf550d87720fa2a85c6fb09414f2e32185772796183aa84c51109b1541e2bb882d1072183aa82c6410afa183aa81c63d013209e2993c08501064c9aa80c2a10d1942968528395216153fe320857d255953f681c8395207553ee815903d0c16411aa7cc7b905b946f637891bca9ef1bac38854f58d3210eaa79c029046153c62658712a9af140ca6b54efa2161c8aa76c6bd29d7202423154e980fe009c00c8081024a061aa73c8090d79539628583e6a9af18d4a6b54e380fe00640418029041a09eaa70c07f010609e413a863b2975537e41987bca97f01fc04182b9297d534e03f808129a5537628084c72791536e32c881b0ecd536627c81cca9af021403f843307cd53562bb859aa9a714140e38184a9a312cc8ce54cd810a020427d94cc91af226c08a88d69e1b3c340a682e31dd93c360a68f0ca99f1f04405527b80fe009c00c808124f60602a66c44d09ed532e38c8184a99300640148206a98f00dc03554c58bee1c3aa61c5c90da5530603f8019010600a438d938f04f552fe31b8278a97b09eca5dc01900520832a5cc26f058552de28884daa59b021404092cca69300dc9a454b580fe020438c818525d2061a389c6ed0e2552ce39f8380a9630a6c0f68232a95f477409854ad852e5292a55c1f303ea1b4aa54c8230a99529e03d82810ecd52960f28232a947076439954a181d20cb415f549f87f60cfc2e08388a93b17041c3549b81ee1f82a4cc3bf292f13f4471549580fa0fe44155493851e067c9075491829a04da28ec5430a39523ea4785430a923f82a47d0e10a8e3f7aa46c6e30e45522e1e5871aa9131a9419682c0a90f03a4a42c1a50195520e850839f216d520614a825f058651fe3158620a8fb1d4c9b4487f90fe21b2a3dc43f09b551e62d09477a22a1c02a32c05728c94ffe22993fea8eb15dc2cf5473a7761842a38c68d28df1d0443a537fa6fe0e02a36ce53029a38e2a35c14502a23dd2a34c6ed0996519e1838712a8cb016c251546381d6038c728546187320e1aa2fc4d707511eb63e887aca89b03d40a2944ca8bb013c092545b816a074aa2cc19501ee055aa2bd28308494c0e0229302a8ab4594a29c62f0c4551461e08e4e8ed70e84230876b00d9513e07980f71c751dae3b58118a89b06540ab927102654a5694a8246a897) (ReplayFast.packedGroup 6 0x12f445e547d8c7a02641f5473f8e7e0e229ccc5b90c0121063788840a7034a9c1d45319867e0ea28f2c1952935475e05f80211edb44640b54f4f8de64a424a8c4fb0e35243643b81ad105215323d9c08b2632046202fc2230f66017c7a7870d12a23db426480c10162016c02c8025002e0e6481d924906f217dc48682c72ae93db638680bf0162074c45783992b09254602f89509e9f017c1118f4f017e02c40e98f6d12a13fbe0098005272d3db602d805707323e5c0a48fe893c318d431789e09e9f017c451441d8dd21c4202fc05f114a107402f87b30e1a088c20c8fef06b61abc15c889e883b1ecc264841d1fb123d615c833691270e7c7c1441d80be088c02d8025002e22941cc839f1fde17dc1bc909c86b718d47f7405f8f66016402b88f50e1a0be402f430180b60e641cf8f10825f015c75f405f8f66132411188f523ae0c043d9870d095a009400b8379270225bc4b389731286224c06d80c10162016c02b88fd043a086410a805f047e08f44bb85f512fe10749cc835b025a3dec7b68f4f070e0b0c3ee826d28fa396a096c12f025a47929cccf79286e0524a54538180b649261cc839f21390c06180890d1205475e3d988f50e1a016402b8021002e3d7c0a281251dc543d63a387dd070140c69cc808a9ed7009400b85ab06f123d647a8f0d8dde0c1438848f58f66088c47a8fd90732016c02c805700d2417c7b58f9691eb1ecc47a894292974f4c10648f580b2008400b86ed0992259c09281151de223f400b8023043a25dcabc8973041a07fc76e47b390e640c447a91a90f66252c111805900ae008400b88a512861c4c87a870906023d9c0a2957d1e1943d681888f51296016400b80230e26083487a956f1fee0cb41209032a1eb08f411f9599065a400a818c7b311f9275608a846a91eb25443d9c94b04461bb438789d52352016c02c805707323e4c82e87b3219201a417188f493ab02fc058805b00b2005c01181d307323fd482e889d1fde08f42fb89d48f673fbc88187b29feb016c02b83991f2605247f34fef915e107c45d490d8bee23f420f890c93ab083480c494b8dda4922480c6a10e350c062f985f70602240420f894b043a27527f5c2cd23ad263e19d938091f3016c02c8ff3048240ba410c0591fea090481843018be65602111c301044623e4410958f21e92086376889d018202c400b8023131e08f411f870f1042407484a820d0bee0b1a410c0c1002e008c9408821041a400a4c7c05920c2263cabd48f9817e0c0405881d3044623e47f58057029a054c7a488211e993faeac38feb10423fbaac3c05702923e6c4108fa0931f208438748f9860202fc05881d30dda088c00b8023041a561c4c79599047a23e2accc0571eb33d640a48fb6ab2f08fc0a88ece931f263cac7c6ed2521561e00b80212ade55f4a7c556f80b2015c7b381491f890c06376822300b2015c01080170e1e0c04ab790611ece2084abd81451dda55f694881249043030c0588820aaf7227402c80170046083445981ff1fed55be01080172522049487a94f980b2015c0a681511d3d475e2ba89d70dce475a180c2230dda0c04924d2492523016c02b844b094d49264c790f5915e22a425788a4931f263c25b84b312dd263e4c784bd12cd24064a3821d137520862fb843a86030c04182822300b6015c010801710423e6c37684a70e1e112c0928f2f028a1ecc2f9957a914305243d948218602088c4108305018602c402d80570042005c37684a70896049475588a10f66440c21d48a180ae053c7a5832d28d608fc08a890090430c1406180bf0162016c02b8021002e24a421d91030f6605140a486ed094e112c88d8125039a3b1a3d9c89d2b322282180c7130447088c18087b310413afe75f8149029e3a8a75fcebf028a3d0a85cc22b0eea04e27e5c021002e04923d9c0c3017e14fc264848b0daa42e487a870d22021ecc27e871b018218d4058863d058a015c0108017024a23e44828fcaa20324a48cd50f58daa030c05887112afa10ec27e930aa173030c05f853f0992122c36a80b10042005c0e981cd09fe1c6c49487b32172049478150b980ae41fe0a28f7c8f671c34182959b0f65208626488209f4711d438d4929818602c431a843a90431b5437689290e22208485c886b8162030c21d86a510d64c2a410c3010dda24a43888821018602c4abe843b0d4a0cdc47c823f20fd24a6180870d12513da60a281491d9124a60108017024a24a40a28f389253015c7d1482180b2015c01080171ed205140928eee8e0f41ac87a85c122010c0692489290e0e1c3411184ad00b2015c0128017099222bc46188a511521b8c2a5882122161c843228301117622842fb889d11660de410e835d20714926494870d095a22d42f991b92af542669f48820925324a47ecc6ed0e2124a64578223095a1c2c4948fd92b1622827ecc8c31fb21b9400b8023041a081cabc863b116a152c410910b0e4218fc32286a911753f6637282df00b601642a5882122161c8431f85ed116a492432288ba9b573ddc38d49298446230c457870b113a12b4ac38fd911460c1445086e512521c8494888889253016c02c863f0bda22d4322821d0c9a22ec45c86a3057236ac4948ffa9fb322bc02d805911460c1445086e50a96227c410910b0e4218fc2f688b50c8a22ec31b86a89eef)))) (q (q (ReplayFast.packedGroup 6 0x24440f085ed00b6016477380c3016210ec35289031de907861cc8395073636240f08f371e663c6c79c855b2b0d07861ca891103c23adc6c48eb2920708fc4814eb7872a0e6475b8f149daf22bc03489029d6f3adc2108ed69d6f01647758eb5847a240a0f0c39507360e640f04ead817e00840b583d7270507866c4805900ae53740f08f351e623bbc7568f190ace3fd47b58ec91ed20f0476d80d724fe222c9b58f2d007607643a491d7067e3adc07b873683c353746c4805900ae147c0f08ea91dd63c547978ff51ed6157476b91d71d8a3ad406b890501ee49fcad2d1dd10bd07866c480570ab6157c78b8eab1d8e3dac0a483d723ae06060c0889683bf07840ef873aab371bfc39d886c92231504488556b8fc648348a9920f001204ca984c70511794bee2c085b2a50f1b3436384a6a20311d498550bf889611e278ec0fb0e3504b630186010b0216d207dc0c101621a84301863b058503e614192610ece55ac39b91d50b8616f407c80fb044a1cec096886d0dfe22f2488c30100be016402b90bf22024bec4889287099e11d478e95a5072a566cad6904f26123e1aad6c6d92b4f030c0589574ab37017c26784750db24a1cad3930b1d0b02fc05880591fba413cacd81cd065a3a12ad3c0c3018202fc058805908763f74827912f039a3a160bc823d211256ac74255a580be133c23a80c3018202fc058805b00b25694ad3843b20b63f9411e912f039a05e48478e8b2b570a0c90155a780be133c23a86d92665569636c95a72616016c02c80572b49569e06180b100b6016402b843b2b4b416c7c89309847a052444e4f1da202244402f84cf08ea1b6497d830100463c741ca95a526124e6aad2c05f099e11d436c80c30162016caba90169e3b4404488805f099e11d494392fb06023c74880891100be42fc26786d925f6008c9cd85a7061a0b3ca914f1d8db2030c0589575202524461808f1d07363c4c488549b851e4a62488cf1d07360e5497d91010602017c06180b100b2008ca4d843b20c2436cad4901d047a2442a4dcf1d07360e5497d91010602017c02c80232b4e2764a4d90e52b4a56a62d7939aa1cb436ca7a90e4ab4f016401185f12736569648895a3ab4608f412090610d4a40caad1cff7203a08fc3529002a9370e6c1ca80590b823774830958720a13c7602f949b25f60c0402f80c30162016c02c90eb20ba10ec3528f1d212143f637b92909083030c05883950736438c87c90fd08760f0442090f6aae724a438d52fba2020c0497d805f2936016c87789291c3e017c87993819f46133a97dc30100be0e541cd938121c6384c86f892925f6133a9c0c39b00be4404943830121f20f4c4948e310e35440618091012ae60e546c48f332b0e3c6a420c33f07ee030c05f85b9108214fc2689381071155ce88085ed80b63c9a2f4c5ed0d8e17a2880c30100be030c058805b22023c8421d9573095a12ec257899f2b43141c9e4559f878e3932ab9c05900b63b9c79086a51dea3c7611f8f1ca2030c041ca839b1b123acc78a91012b3e55cc76b559f80b23bac11e805f1e39566e05f80b103a5440602c8eeb00be16bc76b823d1e3b2444789d1710e09362601280170db21b5c1bc8d889d67030c058843b0d4a53d402c956d1dca3c7477980d9047e3accacc8f129d670164772829107fe015c75280c3016210ec3438929017e008403e91cd0e3644040ca850b02d63acaaccc3c3261542fe18080c30162016c85f8f031e02361c21d83951dfe3c1cab6c3d3261542fe18090bf2ada0c0402d95991bf242ac85b839512525654850559980b60c041cd83a1215237d484e958792525652ac2d0bd073642baab6c05f00b6133c23b86d9287221ac85150bf80be015c85f84bd2b0a0e54ab684cf08ee3de4ac0c1491f9955b67bf81491fa542fe180805f018602c402d805900ae560445e84bb21563dfc82090b71fa60e540c7843b01ae428485e86990d4a0f0485f907d216a0ffc2e0823f067e55b41c455818602017c06180b100b6133c36c847708ea50e48519575a61610ea851d0a3072a42baa1cd0a925e30e5484f4ff5804a005c97849e1aada00341c449cb80b6016481d95750d4a42ba210c5af2ae50d6e38d940513950c061cf83a30732107c02f805b00ae0d6c18084211fea4a1c7c181491fb5108602f80bf016207340bd940508421b644f049eda18622047d3430186b60e7c1d18399083e017c05f80b100b6015ca1c956f039a0c040a28da11f263e5c4f68f8286030e641ad8057074650e4ab780bf016207341cf841f00be016c1808f271b163c8c4f6c4cf13da14242d5871aa873053c0a49438aadf016c02b8f47028a3b0a4f6c6d900be02fc05881cd0a12278638d89cb8c6a27844f689cb0aee5494382442180b6009400b84cf06f2434a1adc35b084143261ee871a8b3b13f48eb4421873e0e8c1cc8421083e017c02d88bd0e0a21bc43a886d10ee20bc41f910b105215342ce88b32ade50bc26790c921a550be2258507285d55be87990d706e2133a2cec8bb0b3a22d4ab7863f0cca230cabec6dd0e41167636f85750b8e1674abdc23d113955be02d80590dee17bc2b98598a9530ee4310435b873e0e8c02f88bd06b61c144378803021e11ac9b188a8a193015c02d8f93031e016482e85af203249fc3a3876f026e0b8c864549b8976) (q (ReplayFast.packedGroup 6 0x56f41ca806110ba159c1bf81491fc61c342198f189b13015c7c6870d1e3256c243dc28322f121761bf8399072a0184ade805710ba21ec6c481491f0e27147c64d89ab5e36247428fdd2026570c6d54d89ab5e24a44e28fe313c3570c38d49c5818602c44e2843a90bb016c02b94391be6428c7bc886b2b010dfe1cc839503020ff403095bd018602c402d805906fe067442e9439214640e46c4843b29ea1a9485290770b82036411f89e12af536261fe846690bb0604ade8061072a0e641bf819d07fa21746c484330443088478a4d898c6a21ecad78d8921be1c349c04d899116016c02c89c520aa55ec846869d0bd2570487449c5ab5e1c3488084ce90f7362478a8eb31e3521760c095bd00c20e541cc837f07fa030c058846708763c5403083950732030c05881812b7a0ff41bf84670876437c286885d24b1119e0ce84ad0a82132c26388bd11521c14437880308ce110c21f81330a3620743bc485d80b6015c37b84ab08de3f2a1bfc0c30162016402b8f791b3e3e1c7528f611f1a0dfc21d85410a06159c7a280d7032606d43c5874b0e3649fc7bb8f5286ff1c3402b8d9f0866133c23a95a686b705242b38fcc84433c8cade4061ab7a008400b885d2b723c2c110850300c256dc7994061ab7a2714386818106b63c2c1108ea9033a140c1fe95b9095a016478e837f10f60f5c1e68eeb1df23cac03e833f00c121ee02c8e511c8239141e085671c9e38f403e81492af50dfeadc83fd0a063aa40ce870d1e3a3cb41e084330ace033c01b8077033a0ff402c86030c0216bc2dc887b1d7a01a40a48ebb06fe3ae275ec0592af63b34120889c90f701647708ebd1dee3b3c0a4887b256249fa796d5d51df13aa628195b900ae56dc75442219e1606041ad83fd138a56e41ab95bd00ae3cb47598ea9033a576c72880f987ba4c1a030c283047e0364abd920f00c2483407c8389001e088491255dbab720d5c759870d2baa3be407d871b08e6451aaeac0cf006e0164775828324253cb6adc95c91e653c2e1cc835a9dab1cf4213435b938a56e41ab95bd095a060402d8f031e5a3c84793870d1daa150420f914708e60d6a76ac05b1e4e575c38680571d4e06741f980db00b23b9caea920f0ed248ac3fe8ed5084e1a1c3014ed58b5e3b5411e81d9044a0b8c78555d983b20892aebc05900b63b9c1478f0aabab016c03b807d1c9a0f3478f4f2d9e5a56f2904c05b00ae1b3436384aa9e070f4c90449c5938a575490449c5ab7a016c4e284771e020e6478149c5938a5756ade805b08e657547e58f00abab005cade84730a160f4c0108399024e3c0aae9c6cb095557461cd83a121391d0e3a18462ab8702fc058817b039956f60c095a98a1a5192abdc0d9047e0a0c41587e10e8e000c0355209ab7256da87ec32d250142de87e839b073242da87ed0ab074642a286cd0d7074243ca86ace1b0742382a863c3950736438a80cce19202f0e7c70549118c6a56d2162c39b073243e20f0c63d0589060606081e1218e06041cc839507363f7c2818911202e42dc2b89333225d405e1ca839b0a063f7cadb8fdf018202c487186a52b9d24460c081e1218e2442743c1dd042124461ca839b1fbe3a1c4884fdfab72383a743c39b072a016402b871b07aa43847c490512116157c1e280d905063f7c86c818f07b60fdcae58e8692230e6c1ca839921f238a486d871b0c6a16ac87e901c830306040f090c700b6015c011891106fa17b480c83a1074643447c895a9029a55ec80b501980b60df48758e1b073e570c8694fe785124822488d0c700ae016cade8f9303c2060486a855f1fce052406b8e1b00b241742ab89110046574493f9019109a4f4c9cd55d180ae016c7c9855f1fce063c0a480d7253556f61d081e1218e43542ab805b2b7a435c70f95b6ab9b08f48ed55bd8742078486390d50aae56f402d95cd1c164c2aae6d5b9261556f61d081e1218e43542af8557018202c402d95bd1fb6382cae6937d2b9f44dc16155cd80b6015c7c18059209a215c17190c2ab9700dc90955bd83c2431cade90d49fe743b406c805b00b23fcc73b803b21e3023492b806aa1db0a8411f88f8a1ab016c8788e1d07420e8c86a90ed2b930f4cadb55c783364a62ae1c5032b85571643f923cab873f2c38d86350b5643f2ae0c5c1116956fe31b871a86ff0a0c0ec921301160dfc3ab922b044d56f61ea95b9225556ee374870ea1fb43f4ac785f8ab73009400b86d90dae0de2adbc3d50e3556d606080b1058d56ce80e871aab5f008400b95aeab63008400b9361024956be36c8124ab0f1c3431c9586ab5b058caa555878c6a180aa02c6f52b154fa61e2871aa18f060479181e0a03b009400b863906f13dae7ed83991fb93da686e85671fc13cb623b8fca9e47131c7e54f198c72180a4e2c025002e2706a0283788b87017c4e085c30b821bfc7a7886d27d2271275aceb52039240e1ca8399018602c402c90e321b6414421d86a51206422a76bc6fb2b113ade28390be9d5b0b8c86345ed80b6016482e83a320b50df687783a321e506060c081e192223b5a0c0c1e100b6060479083a3073e016c02b8ea71e4a3c8c2ae8ec302923c9c780870d117a53744548529118648f41be886e8303016c0f08f250bda156c79183a11e22016c02b8ea70ab63c8c0a6855f0a3e3ab41eb81808bdb) (ReplayFast.packedGroup 6 0x3cc9b690849167016cadc8467112610842ab803900b240bc02b805b00b23d8c06d888b11f201ac3a39049050a066c41583ef1fe60f3482c48a38232016c0dd95b908ce155c02c905b2afe423a449c55711260514449805b00b2417c877909321960a0c06d823f2b8d224e02d80571f2d06ee08c805b112606ec86c84671ced224e08c8061021e02fc058805b122237644499147039a0dfe284837e9127016c08c89111bb240642b1871b00b6018408c89111bb2158c3868893028a22f42ab810f002e008c45181c71d0622a49a688c3113a48f447c886f0b5a20bc459820a9d0702fc010847f0da2113445cc16b062d228e08c80611222224c0a288a2916718ec31888b32a3622e2449c05b00ae224c7c8491180b63a0c23389111d5b157ca324929838e54a2488c05b1d0624a44884467817e02c4233856722320732741c6d926624352488c0bf01621c6c2b2959c8aaf030402d832d1222155cadc81bb25024062488c32d122139de86b839f21dd078631a81e09bb337641d183a121a13766869839f21d5155e196871b017e02c4285929c8377016c70f411980c204640dd42158e361a8416141bb80b6015c7a380f300b23f04087956f1fae066c14782e326da4e1c3bb411980c2016c02c805701ae053c10a85570232063c7b18f911ee23ab4910874d0f1a06ea08cc061029e016c02c80570232416c7c8908f118f03cc463411980c2053c06b803900b6016402b839f1d5a06d43c5874b0eda01ac47c8dd924423d8c826811920bd376602d8057210e424c7b881199fea03cc22d81188aaf018402d810f1cee3a0c6ec8df50aae4924282930727053ab62a08eb29bb30184741839f042a39dc6ec83a31dea03cc7564dd980b601642f68dd91d82417a77ac05b00ae36847c98f971d831c342858f1c9d5b053c06b803900b6063c92781b324ba0b8c3c5823d2186432c3b6900f1d23046422d8ff49d070854030805b00b2015c82d8f9101e63ab49274e7780c2053c44b48c7ab4a48823d9c4fd07cd167602d8283051e42122abc21500c2053c02d90a91d6622ba10ac215031e015c02d81931f2a063479f8da100c2053c087859d2256155c1ed8189112d167602b805b1b42030c058892908763e5c2ce930a842b01840a780d70072030c05f80b100b600847608929087639dc77a87b30e36141c28584fd07a605ac44688d31d060d6410a87571d4e3a443528e7b047e231a10ac14f01ae00e402d80570e9601ac91082151f2e1a947b842158ee603cc43382150e713a0e02d80571d063e0c7d392ef1d4d3bde92b92208f67043c02d80570dae1c5cadc8da11c1635cc0c480f30f660d7446f4ef5818602c421d8929029e016c02b83c707b21c6c6d08e1700fa387c35286991bd238841fd957a9cef030c058843b00b6018402c8dd91dea39dc1ec930b20bd3bd602b805b00b23d8c07980391d4e1d5c3b9885e91f343b402d88f9047a3ffa760c0611d821e2c77a874b029e016c02c80571dee3d8c77cc0f326253bde0a780d7021e488493f8ef70302225c06080b100b64fbc21983d705864df20c0c56103013bde02d801700464e3c6e24ef580c2053c0879383112d3b0e00b92fc9d831504030814f1d7b035c0da4eb38a8e0c02754c07b03ba1cda753c0d101153a9637d83029d0b140c0e64d89808a4b2a4f0c5032665271601f80d10f652176366847e8fd3133c351c50706ff112c23f42218d4244ba0c0c3db0e350486a37868a80c356f402d805904420dfc1cf806120763b9c82d8dd920be1c3409087e90e35018611095bd0d463624030856100b656c46c5871a80c33624351822100c256f402d818110ba271470f8f2713c23fa24e2c05b1d0a27147614e85816202fc0e69147138a446c6d5c50b08fd2176110806100b6428c6fa886b1f9d06066c486a306fe00f411095bd0302064c06b80c3016210ec02d805710ba3a9c79381492bae53d43528f291dea100411f806b0e8e52544158f1f00ee567a42ed5af10b93626351837f073e088403095bd00b63c8480c885c93db0b8c42b41218042005c23a81210a0a133a42ec021002e3e8c092484d8dee12aa351c6a306fe00f41cf822100c256f40c080c100b6015c01194391ef60f14233819d214e3f3c31e862f07b60fe406b825f1cfa41c414492128d470dfc1cf82212b7a016c02b884d1f2e43bc2338fe902920304058805b113a08fc11e909320361a8ca5c484dab0e56f23f4c69f1e31119e2b3892886ff088403095bd0302016c02b909d1e22382c7c1819d06fe434406d83f321ae1c343f484671fb6158c38d884d00b6016482680fb210e08fc141885d0c6a4e64113484d80b60164826802303ba0764839901104d2213242ec05b00b24134141922b23aa483ca53807720e63a0c13591c888cf016c86883f300ae3e0c0a484668fd3016c86883f301b6015c7c187e91ed6151c0a488ae8fd3016c02c904d00ae3e0c05f80b1039a05b44f6437f80b60184110909d2b7a3c441bf89c521ad0e962c085b086ff0184110805b00ae3e0cade85671fb6052420c909d095a435c1d2870d0fd222f41adc8750e09088603095bd00b6015c1ca839906fe2174110943906b63de2110c85d07320e54030822110ba0dfc1ca80612b7a015c2b38d891d4a05247604d89ab7a21742198503072a0184ad78d890e36))) (q (ReplayFast.packedGroup 6 0x22bc984855710ed11ce0ef806102861c942a08737099e11cc44f863d26c11cde03081432b72077c264901d0e360f4c3a1472580c2050c0ef88af099601840a188af031e0d5c0ef84ad01e604640128017117a272c1bc88a902661de440e8e5b0e4a1c0c1fe87370a35396e36d86df2af222d2392c1df00c2050c45e89cb1152222c0c78357095a03cc08c870310de21b4401910b1cb6230c392872107fe0a4c72fc0d70fc1396e02d80570de614a4255843d08c5272e03089c1821e53723a2c7450e4126f61cc811893771c3430149478ea60cfca51491189da05aa481c05b00ae23e636186bf0955088e0c7822291a7081c2da48b3848e1eaca5348ab81a24e7a451c0c301621c3435280fb0876180c449c561284d21060c780f325562102448c78b036921062ce936d21891d0e08c839903be0184079874308e60f7442f80d7007201643b891530eaa1d34753806b1cf23a4c11e8ff51ce11d0e08c8399072a077c25681bb00c202fc01090df0e1a142c27e850702d63ea498088e911a61ce63828737887e1d0a2e1c23d20010aa6adc8e0c84430a8402c823f20c620847fa904e843f030411041df843e04641cc839b072a077c28182c51fbe01840dd80c10ae20aa411090948553016483081452afd077e10f8061028a04641ca8039073603cc08780590552222cad485c329ba14a428f88a9118622ac21f84631002204426c84db07ee0cfc0ca81330ee21de43be87370fce0e2437181df25ce3f122e1c11907360e547ef90e107aa443a154cead043f56a410f8061028a017c45e421f82320e6c1ca8fdf018602c4154843b043e240c1e9930b0232087cad482a90736240c1e9839900b2009400b9067108226ec2e189c0843f0aa408c839b00c205141cc80590e0a21dc4148739218e419c1e083d721ee3a541fb833f043e154a39cc0c301620aa421d868700c2051408c8399072a0e6c07980590d4a1ce4845905121ca488414183ff0b821d1c3b787eb0b3a4db4ae286588e7304641cd80c301620aa421d8061028a0e6408783d3279201647fa95a311390aa6030811907320e541cd810f00b6015c16290db094614341548f130e710aa602b805b0946030c05f82a88e7301648308ff51d69155e4148552855326f47a7853e844703743f0422184421c6a0ddc0610376046402b82231b360e541cc8f792b9241fa111c061028a06ea10fc03f00ee03cc0c78ea701a21d5c3a987730e7220ac10f8130837706ec033889c837704641cc805b00b206ec1119439207e42ec93f84212015088e03081bb02320e541cd80c3018202c402d80591e06428c8508df3207249fc910900920ee49cc352826f26ce10ea0ddc1190732018401c805b0e921d540dd90a321760f5c0458e80837706ec11182a92b720f2c1e4871a8553018408c839900ae3df40798059207e1d248ec8747007242cc03e833f29463a4480542238376088cadc80c30162155c2b3956d0875088e3a3876f0e92018401c81190736016402b888b1122088c7e98f7f20820f04433818f01e642d41fb833f0551224603080570e8e1dbc08c83991fa23df4435c18f060303cc09942a985521cda111c06100ae56e43a4875502320e6401c839b07aa4d9c45783d710d60c04286822322e24c22435cf431d4e396a180c0610e8e1dbc07983011faa16760ce81328603018407995a48553087c41541bb8e8e1dbc08c8399072a0e6c03080572142427c7bc80f30376159c42f8fcc837704641ca805920720e6484f874f0f6a030c058805b087653d434386a5214a41dc143823f0551046603080c30162016c02c8057023206ec81d8f7b028a16741809249214642a42b3843b29ea1a1c4e586a5216241e414380d910d64882180c05b037642bc0dd806100ae016c7bd814501e600e408c859d112642a406d83010aba2242180c1bb00c2015c02d8f7b028a03cc01c81190b3a224c85480db06022246856819d07e6015c02d8f7b00b240ec17c9097051e0b8c44891f4860306ec02d80610072046402b8f7b028a167444990a900b240ec286830111460b8c17c89469147016c84b489380b6030c0588567114610eca7a8e7d0d0e272c35290b1019e01ac83c828710d71d3c2f6c7b50559167602d81bb1bea046485b95850aaf3ab443541bb8232018402d80570aae06ec44985ed28d642441d1908f2126016c4518e7b019e016c02b8f7100b240bc21088f91ffe16748ed82e3210917b644981bb2b72046403080f9116603cc0a2805b00b217b482f92210e8e1dbc9b690ca8bdb22cc0a280d90aae00e402d89110bda48843a4875501163a2c1d18e8c9223244421088f892230f4c1e0814501b256e401c806b0e8e1d243aa84211fe60a0c0458911261644d2488c05b1d1e3a240ce94949167036401c805b00b2015c7b18f93047e0e8c0a88f9100d63e5c3a487551146022c72f48a3ab72030c1ec9242912706ecadc80610232155c02d805708ce224c21088f9114605140328f711eaa3e047418e5f122222cc0b780f51e7d3a0e02b805b00b20514ad58f629167015c02d80591ec60a0cadc84671f2224440b788b31e7e47b403c8197015a0fbc1e68f8e922302fc05881cd0ac64c1a459c05700b605bc9978f3e9147018408c855700b606ecadc84671126108447c803900ae228c06d806b0e8e1dbc459957f1ee2) (q (ReplayFast.packedGroup 6 0x12b476285430a92523c2308ec89d8b3b1486e85451fb93e161848df89e6320a44254ec588c23cc42a28ec49f0706840e64f8181b655727bec19723cd3dee0cb92309ef3036c9504f7780ee551a7b9c0e128753dc606b92ea8a3b0fcc28e4f6f833a4e52195c28b06553da60d4937a9ecb0a3c9ab4f6381b6481a4d5c41913551ce60d087388aaf18c42ab4f618c86503a7abc4fd2a193d5636c95229ea70ffca4e4f4f81da49ca7a4c0d526953d1e14582469e8b037c8b44f4381ba45227a0c28d24593cfe01b88789d1707bc74548bb80a622ea44ec3ef11391e6e0d4879a922306a4488421f81ca087a753c03f1d4d3cf6285947c9e5b0a649354f2b89fe4ffa794c10526e13c8e067808c9e4318b4a0f439d8b9a0e7278fc4c92b1d3c760d493748c3b18748c04f1b8b82332218dc16309e61b4418d4f19882a0a740654f158d960c52789c2a106693c46788892b0c5a24c2788c63b0c622722785c8710e013c0e0e395169def17cc38784890bc93bd60f2823091e318e4478863d125523c631e862f12624f042bb884710623ad44784ec1859e0bea75ac1ff0b353ace378872a9d5b18fcaa44e95852e08da748c02d003608323b1c763000200349bf4e8f81fa006c0178e8dab420de2745c2eb04693a260f282349d0720ac740c00d070139f62c1862d0b6539ee349946f0e0939e606c8cc88aa306b42a84e71a3ba01b2730c32d0d45397619d83849cb7103c14e861f0cfd33267f7956897630774a9a49cb809e049a4dec0ed01d215ba4d5c3991ced251e4828ccf0c823352482c6450c8633221bec6f90b021792162c2c506f9208601b8820918f07641478224917709842d7820b83ce082a45aca9900d22ec2457c6d3068e228e2c680328e8b1b743a2489d867a0ea2445c5d12aad21ee0f6917c908316bc029820b04d25652410c0cf21e11e6e20684ed0a7d1e3e317858f076e18823a1ca9b03fe2b0239cc17129b205aa351c0e90396074c15f82c70cfb1414adf467b803e0d14aaf45618cf6032433e455784ae09da210c57513ae19144d5439d8d8e1b0436691b7052e08ca110c78f0f29087e13181df809a026a0ddc39d008603541f8833b2aca1f7c90687d70ff20d8c259842282331b7c2ba95250e0103ee2e0956080c3015c08c80fb00c20e6c1ca83991f123c0c7cd406181f606ec08c821f00c20e54110839900ae030c058856108420e541cc85610aae077a2b0c0bf0162015c2858561039a3d222b0c22100ae119c1e98f4483bf0e541108057018602c40ef84218876119c9858f4c83bf0e54110839900ae01640ef8f651f3a3984210870d1e3a3d5c9428f7280c3087c02b80fb03760464030805900720e541cc814f0442158435195731eca3e74730870d1e3a3a9c77b8f728d47088402b80590e3213f48eb86a307a60f0c7b08f8d1cba3cf47c288a300ee0fdc43d8f6e8d47141c02c805703be3d947ce8e611e820f247fa80771d4e03d47cc89471ead15862b083dd07b2077a2b0c3950442015c06180b10ac210ec1eb930b1f1915861ca855784424c1c0ef42a98a16062210fc0fb0232018410f8395044200e42b0855b0ace150402b871b03020f547a28f8b1cba035c0a78193263d088602b95b91b3d087e08c80fb03be140c02b81bb00c2043c01c83991f3a1c3410f8f49120a03ec08c805707323e740ef95b904423c747b9422181f6015c08c839900b255fc7b2421f8e1a015c02c8f650a0656e42108f57047a076410f8f7301b20a0c38d86350b5617e41ef85b91cc2089c3cd808a83bf015c1ca83991f0d03ee08c805b03be08841ca83990d46155c07d8f6b0aba3da40ce873881f7155c0ef81bb02320e541cc82210d46437c38682a900b2413c0308145031e231c39c908921ba03ec2aa871a8aaf077c0dd8119072a0e6411086a321be1c340308145095a043c2679309089621dc23f88290e86155a351c1df0d46119c40ec5670db21cde36a84ce8d4701840a2888b02320e5411081df01e606ec08780c30162016439b843b0d46133c386805f1fc641540ce83fd01ae231c3f0908d05221a74874473780c205144458119072a08840ef81bb00b215042ad8737031e035c39c884120a51ce62a08061028a04641ca81df095a03cc08783fd0b3a53743bc84cb1152207445e87390a351cde02c8fe11f7e3f8c0ce83fd114655ec7e447258a0e11fa348c63908e71b5c887422183be06ec239870d00c208840a189bd095a016c02b8691115e133c984846d10ee20a42a5830d0a1a50b2348c5410442035c0308143031e170e079924c8443077c0dd84730e1a26f4256806100b6016401280170e4a08840a288bd0b860de47fa85810be21bdc2f7889d11761c1431f88750e821a4411f82411f61170e030810f29ba01840dd81df137a11cc0a2870d095a170a110c7250376077c239870d137a56e4256806108ce10840a282211382170e2ab916f261108861ab80c1004a005c1bc85f1113a44bc11085c310411c96392814500c11c960dd81df2b7211cc38689bd095a018408788bd116a1b7c37f88771052155c28194dd2b65155e2568553115d11ce030814503be155c26481bb03be155c3858473137a0d5c256805b00ae22a426588af00be1434255843d08c6200c41185528aaf155c0ef95b9099e4074887455788e626f40ef84ad1396) (ReplayFast.packedGroup 6 0x185c2889512a28f093c1299029048a437686e8b2b0c26211c4258819164e2c5c9d5857d0dc610fc0aa884905960c5a86ed0dd0c263d84321884510b633fc57b50dd967a437458f4b41965e2d2c5a08b050c82541420f9101908a434642d868a99ff107c3454b97968e2e5c6838ced19c232848688cfe972f44045cb8cb700d22a02880cb1d0a22435440c8889168641dc59d50298be640a283bc6e30c8a1c8280ec6d50e36140c7c68245074e407483b50299e1a40a280ed1692202451c86b8f6115ee407458c50d7a1ae2cd28b4cb151672407458251019612440458351498aee3ad2873c1ff13ad437686a952d0c2d435e2bb86151096435c58f50a593ae1a3411d85c4a0ef3e3436a871b0a060f245948b47161e2d0c58e8b3315fe144420f835d21b93c3e7878d06a05308c42f44fc181da0b1a384c9031f161b5438d8503079e0f0c3844fb58dd6179276ecae31f822b82384cedd077e007c1a2835304a6093c8b287090b62083413e90e7058d1c261df835306a2007c7c68f8704a6459438485f322de3e52384cedd0e113cee5738af315de3d845724f0f8c8a33fa384caed15ce0efc1a283511f1a3e1c8b283a715e61c247878f610c86429457b4f0f96022cf432690a48e131c2438684a09dbb0efc017801f024e0d141a98351004a3e347c3825322ca091404283a720ee098415b85b5254a45bc2fe8edd034242b276ecedd1e1e451c5844f0f9e763ed478750238c8619346654fb585b645a487590292046151c7dd4f3b962a2acc5828fb516713b765058edd22923c3e79d8f0f0e3e3ce28b7c6d50dd617bc36982cf248145a608a8a0d1ec2280a8a4cbab03fe35528a3cb25203a2be288ecb07162a44067b08b10a1db190c3268d3aa1d7190c3268d00a1d3045450850e7816643961a8802f0daa1bb42559539059e050283bc3bf005e41dc1a98351004a459404290e5016642b419a50e58dda1b5436982cf21a7050425550d18c8a144420f90fa9f17240c8b28245074e42147c5842f075e103c85a87170a060f3c1e486ab0d4e098486890d321b243865768af315d215dc30a88471fc22bc286cc5b50d9a430e36390c2a1af206486ac43f2a11422621f95090dba4222869c6f326a5434613080c304a602142fa85f70b26431e376812300aa431601982d7216f115c36950b5881e0ebc21780c721693e8e36e8fa2a03b15dc80e951aa16b1aac85b90b4a187133c25050b784c60faca13801b06f142d60b59416a163115c09e942ca11750dc4375015822a27f2809c05304193e2e481908521163e2c131908f20fe0f0c1df834506a609842da82bb077e0d141a8802522ca2b8c04290ad15ce2ba454f8ae11f6b0d740ff90151f6a151c809507f877e0d1413183eb20f24ce27c5d08b12060efc1a2835320fe1b5c2d885b504ce42c41e18f8b21671cb43658316a1634c2c1f5507f84a6240c1df801f041a41fa856c24f215a032a83fd08b20fe09f2856c1a32ba60c5a84ac0e1251d3b16122954b15c62bb45738ec515d215dc30a884715e24f8c566508b92060efc017834506a60d44842831302d6069c0d0908b04c6098484785b5213a429c1e186a51faa2b9c84a8ae2a14f16d41f587170da62bb436d8af115d22a7c84fc577258942761df802f003e049c1a983510daa3e3498286d307861bac3b286a70e123afc4fe508b92060efc189834506a60d44129908b04fa424c36b85b10da6566484bc6f31f1542565728af315c22ba4288835d21cd424e1df9091803e0832847c4332739422e48183bf005e05ac0d08155068a0d4c8428245074e099c1e383cf287e3f542b68aed210f2b9c5728af315d2421ca065089a3221c02843c5772846205a842c2b920e20efc017801f20ee41fc13e941707860ae412983170d961cb47c5820ca0ff0f3ca0b50798d8a0c5a83bc16b20e7068419a5071885e103c3554903a032240a82dd1b308d54166258846aa0a70adc13e5049a54a0cd2817d16f0e0940769e28614a03313f40b1911d09e534163208d0490ff21fc38146178afa193430b50118c861d12807c1e70b69240e4819008a0172414668500989fa40062798fff8d861c6a7fac64323891c8e42188870e453fce1ba8fe3840a16d2481c4ef12053f86438923c9fbf1914a464fd78342032a7c4c1a1274913be27784fd07620ed4042816904a61c6c7c48f35006610d4049856d07d603a47eb4fdd886e0aec7edc3eb1faf014c13e4fd5a7d61cb2481c4fd0e361b5c4818245074e2ca45928aa703fe3f127e8c11514093f269dd91ae9f8b15dc30a88471062166a7e0caef15e62ba41ae93ca9f7f0d74a3c4fb18dba445a7d4c35d28e93e9e14a82c69f4750247cdc803108a118c7ccc6b70c293e56106827c9f271cbc39686f11cb53e4618683329f1f08749284f8d8dd21cb27c5c6ab0d5e0a742f886849aeb079c1064903920613bc27e83b1076a02140b482530e361b5435f86d70e5a3e2479a8033019a00d46ba80ed01d610dc7c386031b76381c71a8d7b1bde38dc0c982850802484a6bac6d70daa0fac029827d01d20aec3018f8a9adb35d46bc85471ad93e2e6dd8e350a8e38b27c4c6bf00ae016c255490389fa0ed404b89029e6b093c0b380ca9e5f3b1c79785471e69240e0b4871b010a240a7c3c29d0d01240e129890300653b2603088ce9d8b))))) (q (q (q (ReplayFast.packedGroup 6 0x33cc671884710e2441c6534ce38a16185435886b70e02329c43788770976107c40988290aa64dd426f4a9794ea142c6878cef0a22328c25d937b220d29d6671914719cd26de04c802524e60e9c4db925d14ea184c30a86b1152e2dc625884b519792a5e04c850b248529d604c850b14ea1b7465c924294eb351c9108115152d26de04c83a7136e451c68d84b11f321c124dbc099074e34b468b86dd09623e6438148b593ca093c04c850b004a22d44db930518d926de28583a71f264c149398d111a1a33947b08cf0916b437445a89e5048a0e9c53a8b7124ba26dc30993ad190d2dc663b8c7318f615dc309884710623ad45b84a75848a0e9c7c68c7924ba18542bb8c88916b279412780990a16009412283a71f264c149398a7524ba22d43098d45240e045454a48b5916a336a53acd2b1a5e34643098643108a216c67f8cae93d30b3416e49e593ca27a463489e513d229d47c98c950dba4bbc5274a7593ca31d44f4c24f013200947c9927313d2341c6708d0b249e33b24f4c099004a49cc53a89e91a2b10fc9804a75813234946948d150dba12c4380886f22fa1ee440186bb14ea045416e905903f20d5c13e8f3d0542106473d49e993d22a0436e92ee804b00948c049e993d249cc6a149e58a163e4c69389e5260a34224f2c24f0a1627949828c9293cb10fc04c850b074e4c144f28d6724e64bac6a04d278a164c14693499992060d64127850b22ca09141d390dd1faa26645958733135a3e8c9ab937118c94dee4378877102620a4a06854d26eb05540d68184a6e3026428582450aee1854423884b108620c440c888726e2318c2198f3d06ae16629b8c5112a125034abe843d02aa19340c3818518ce552c37b92e909554d5e36e8099074e49747cd93ad26974bbc2859243095a29f4998c4330ad1490e21f9242a5df04548da4fa398de0e9c92e89b78c2a15dc64549ad9656142c9828c9918da2cac1d3925d275a142c9828099074e26b469b908f08660ebc79e871b151a04541bc831100a2361a4d6c43f0a22435440a8813100a208c97784b315191cce1278b2b0e6643744d689b718c21b742858245074e4cc42198f3d0ad20d5c2568fa2a66309141d38c7118e612c4935c57724d52cae39982b9165641c401283be936f26dc5958c7a935b142c98289b3165631e24ccc90306b2093c399850b1faa26b49168999165631a2916d0dd0132142c1d3843f245a423c21983af1e7a15a41ab84ad08c60de440080511022061c0aa93aaa45b10fc2858099074e4bf498486dd1f3648b492153098132350c980c4b122fa1c1297ec43f0a164c141d38d411ace4bae2889509102a204c402882325d64bbe2a68465035a043c9f752eb89662a4a4d6c24f0e6626b45958c74a5970c446e04f9990de45f44228f98a50b184c94292a19072216294ec50b2609497621f80990a160e9c423884b100a20649d58155030e043c23483571e7a100c92e52858c864f2c345835708323cf2939c50b010a071ca9881852a2e05748fe526ba77a1852399c50b010a103c1df8025068a1ccc79e525d877e061c928c02f003e0492921c70310de200c40984652756043c0aa8186a303030c1df517d8a1621bc43b880310524fd286ec50b284d3e6e21f850b21aa2054409880510464fd2444d0d50a22206444487209f170d5c79e4b2b8a16021415c93cd20e21cce21b941702ba032a398c50326091c2637a873086bf202441a4359920609141d38f8b0e12460436b8f9306b2443c86e8b0e86b31b5c595917d24a2443c1ac86130dba211c438835f1ec24ecc25a8af886bf506458b43599646490c597843f160a107c382886f10ea21dc4018813108a3e6c3a0882908ca4eac26c861506be0d643498553022604540cc857f0e660374aa65251968e2c74844910f165145f65a2917d221e2cb2595c6d716922d2c58f86dd160212d49d9881521aa443c595524f8dba14448dd8ca0a49b41dc7f0cfe11109490e2588b2ea46312c4916c4b5196d32e625884b51971488621f84b108ca202443b87048c2f10fc2be86e30c2e211c425884910320b2c8b75207887e435440a880508ca12bc66b51e7834e04140b551db8d7611928c8c0eb087546063848f8b120645941d38f93048a435c28191130e361afc8d991d91f8a2c4c8a38b149f8b1afc7e2911d232210fc8c08b390aee1854423880521d211927e2c6bf16422cdc5a6843f0c26211c40284a1095a119416d8fc4a3b32d24588824516962cd458f86dd0aee10fc30a88471096212440c82cd27562b6c0aa954aa3af103c34051b3961e444c5a28b1d168e10fc88e91a710de200c5058464a2df3e549d5511d895a128286bd16f21ae437688e8b08a1af435c5978b2d228e2caa86bd0d722fa12c48c88f6121ba2ce28c8cb232303184c36e93bca2fb2c847b08b4ca1af435c5a5516f961e45bc594517990de1c028b7cb1d168e45a68448b44a28f184c36e8f0b9e16211a86ec5770c2a211c814c8710e093ed6a9c83be9f2b055418b4edd8be616047da4b41858e3e52384c9031f1a1b547c58245074e1c6c28183c90e122d045768ae3074a43745794b97a82243521d2c5f307492d0676e8aec8e131b5438d85030e12103c20189031f1a3e2c129824f22ca09141d3901d20522e5c5a09147161245a47b08b06a2d343ac6808ce30dc6) (q (ReplayFast.packedGroup 6 0x2caa63dc8cb004a540a63ccc7b1906320405283a71196009404c827b03f2322463c90d5102a20c4a3a835d18b9320e64c86dd014a0e9c4658025013209ec0fc8c830dba4d2c6894c998dba02941d388cb004a026413d8f9b03f231cc641c577222d31ee64c80a5119602646418d1518f542b6122827aa14f00c412f509d9022435284bc155063141fe042850320fe1c6c06480c70d8a462418a816b212700b412f508f98024354606508781c6026a83fc3bf003e140c8479531013540762819330814b18d40525019896e202a804c24527e5400616793f30dde0c1443d82fa9fbb07fc5b24fdb8dde0c1417d4fc582ce13cc364872c9f47207c4364f3b8aea25b636f911683830b34373873a814b070427e80a512da2aea79ac84527593c562db85b306ea5052762d25f0d5d3a6693786ae9cdb1bb4a6241c189fa509c0e080a509fa25b427e9305159139ae2bb85f50b362c9c4168839152d237e08a89fe838302940e084fd12da2b120e0c4fd076202940428e6d086615a44b684ad1cd610cc2b68ae911be0702736c4fd014a25b427e8e6d157e12c47354e699cd24fca736c96d158139ae2bb870510de20bc3a1859a9cd309149354e6790f63b020e0c71b2a621b140e09185019635f43554e63886615b26bec29d062935c621986a69adb1ba43944d1b8dbe1c02671c4190c7e1aaa18dc4ff06352d062fb86a686fb17c44f285e90d5a0df48e348d38062007c46949f1819202dc4f84a978afa19343074a7581da0afa4f8c2bf20e1234e1a9834511a527962c085f10b6526de27c871a935b07fc54f499d859e51124c5c6d1062d25be27f896d82c64002465c025014a459418a83190da20b5c465816a91bb3c5439648cb862a0c6436581a7095522360b582d706291cce15c827704f20f3c04e827289df01844b740a5804a02921acc09704f1029627e871b013b1b1418a4025804a4374052809d004a09141d389e5136e29d47c98a96814b02748b280250a160d6412283a7049e3f5459580a50e6626b47d1935726e22652052c9af245a266a04ed019004b0d64127809d014a00941e384331f26475c03b910f1af235c46be871f11dd0296239809c804b009404e8503282d009604e80a522ca094c1ac83a719c623740128f930a064c14122910f0d7e46cc8ec8fc511a9009604e80a5004a140c127856d216a0684a9740a589de402204ec0a50dae027430bc3c30e35027605286d7111a4594127835900f201dc30b896d11963e4c4c591d71cde239438d809d0c8623ba4c5c0a50dae26261e7871a919725b430b888d22ca0d64343809d119525b630b80a5111a45941ac807900ee42147c9898b1cd639a473694270792399c1c8898912da14444b8498b814a27c436783168c2f02944468253049e0d641d38ce3168226741e78f9323ae239446e898b06261b5c1228617112a34662c08d178dee1b4a46ec351021645341df461780ee185c3208e9911ba236428888ee933b509c052498b933a26444c58f61134927c613383cd287d26c69d588d88c2f27c430b89b096832234052916511960f245a080c7081e442435586a704c217dc86185b49683232c1e4888d0626029436b83bf06a20d4c2da86d304c2425a465c0a5111a42d41df8353068a346a052c88d014a0f0c4658b4108060f1c1e1907f1e69232e44680a50786232c5a0d3051fb9232e20183bf005e05ac1e383c306b201dc7ed93390d4a35ea052c88d074e232c0528fdd1f1a3cec57640a59682232c446916506b21a1c04e90b51a2e0efc0499222813b02740068001014a01e403b83cf079239a47358e6d1cce0e4421287f90fb20d8c09181cf1c76398c2a38fd09a2f2d04465888d216a0efc017801f024e0d1498283a71d8a0efc1a8802522ca02148564b4191962234129824f19c6345c68c8d6d079e2d027eec88d048a0e9c7c990d69adb09141d3871b1f261b5486b4d19911a232c1298245074e35b438b83cf0792346401783bf081e1cbc35586a704c243840178025010a17d48c190c69a3335b41e788cb111a34646718313004a094c042816b0066031c0d38fdb04c242741a9835107920f3c8534fdb818e3cd6129909304f935b644688cb06b201e412283a71faa421c4724d178166345a465c88d074e09148428f93203a435a446d00902d213f41d883b504a60d6403b80851ada0f1c38d86bf1af235c4396888d119600cc79a8fdd1f0e35f438f8964911b0ec4042888d1e6a03ac07683349adb40240b484fd07620ed41298359010a3f6c46580331e6a025c1f5805304fa03a438d80771ada2b9a7edd00902d213f41d883b504a60d64042888d00663cd404b82b71fb5416637986d29f331bac2f74e7b8dee17ba6a2c08508a211e423d8345023600ca6a1c3bf08060faa696cd271966130453e4d27897612fc52d4d1b8b6a099c1f54d198342074468bc16b016e00bc1df4ce38036007c0b580c7077d31fe283837327f131de42388312a31260e0308982933304b42db490381324c0245acc951f3631fa1acc359120609141d3899913ca22d44db8a751f2631ac8a38c6e952f31ac632928518dd29d64db88b513ca09147c990dd074e29d492e93ad152e184c6454a97874e4eb464b86dd25de2a2a53acc7718f64a1463949b7916a27941278099004a09141d38f9324e626dc53a8a97228e) (ReplayFast.packedGroup 6 0x279631989e4a81f1434a04c6f30e5949be26c926f09bd00560ab91ed00294ffe08a8a60a7f3190c34553f58dae1604a2153cd887e52da9dec5331e554ece1b685b4a7034e049ba539f896212d425c8a58a73351cc38053958a1618e400f809506ea350a9c0c4b3096e32ea9beccf3097e29c23cbc79706454dee63184bb189d4dd65428a61095e29ba9b8c0b921b1229603088a4a6af490c18a534b804607dc12c80caa5fb4bf492e533981020c5a8efc0eb13e1426e7bf904120fa3c1484d828f05c6051406c91de98971b7437086df189549be0aa926ea66315f43208610a613190c980c6e522e94bf6060825ea5d70c5419a9285852a03941615273862e0c640419242a4df1434859526b8102020c18c525f815e02e40e9927aa4bb490c019924f82c20c5a921c2d505ae00ca8ecc319062e020c36591d8a45b032405b82c2a447060c0c380e303a5350e6a183e8a4430fa4073843aa40f0a5412f51d9a3120c648ebc29d0e5546ce16786f51edb3db418151b1882a1caa384c2cf0e121bd48c1c3150c3a1b4a8c0c3b5006545f6321957c824304848d351718afa1934a18516f897e12ec52f50978d66184426d8245212d45a60e18334a29b18cc982511da8e248f288dc44b099211e2883c6450d15438628490dd8c66509a86cc0c52311435e20f8121247915fe12283188a2f190c372923d221a21bc43a886d063e0c8442287412216184c307868d0d16145c2bf80e11165431e0f58206a187055426f50b58dae18e488c50a780660b544574e679cce4fca7c9cf9311b9313636e86e11899427631c9362a11f097c9f9507f8092026a83cc635260941c60ff8b589fab05b47c84c818a2232027cdc6f90b1a1b4a7c7c1ff16c53db643d83149e17141c04a837307d539ae0ff8b5c804b009468ac63526c5320e1678f5496831b3c18a4a97a22a1bfa469d2c5169d1cce5e186e1258a2d9235ec6330b0217c42d840a58db218dc4a840258d7a00945f886bd004a02943998c6886a718cc4694025814a009431a8b411f362d0431a80250d7a02948b28c83260a0f0c54b85f50d4e3b1420783bf00620d4c7354a97874e2a5a5a0c6351a2a009254bcbf717de2a5c42388311e152cae3198b4086fb1b5416786ef0da5009635e80a522ca0e9c0128c8316561b5c319871b20f21ccc1e4850306fa234c1df80c920e20a8473493f31f1e3db47ea4f8f83f243627b6cbf716aa2edc7c78bee9cd339a412f4b2b804a1af4052873317ea029431a87330d7a2cac20783bf006200bc83f80c5053a0c5418c86c51ed941fe12f93f320fd39ae12f93f30d5e490484286cb0bd52cae05286350e66320c35e9165074e39ac20183c3077e1c6c1a986c50d7e0c5443d8b2aa10b097c18a4e6b814a18d43998c830d7a1aac15a8e6b20ff2edc370870110de20bc785cbed22922d52735d165074e4fccaa5825f10f600b401881f5077e031c0b591190d7e2cae2f78e6a8e6718d459590850e652cae15c8635165539ae5fb8f0b17dd232e31b93cc804b009435e88cb178d009635e80a5074e00942398c6118de318c288907906fa39ac63350798c661b5c30b437d8c6645942c085f106fa16c4207836d077d3f566728d1119e2340c2888e6a804b3f5421986bd0c6a00945e34f0b8dba3c2c54b4fd58d7a02947ea8c6118de31b463186dd0a2241e420c8c4f097645c48d350798d7a2b8c5e38f3d06ae403ea3b95189fab1af463244738c6611ca7e4cfc9152d39ae54b91d31901320e0528c82992b3254a8c4c9986ba546c64ad4eb1069324e0ff8b508d7b029435e8c8391961cbc46e840f0cd6429c1df49f18a1646c2465c63519063f520bbc17704f51af631a86bc916b08c42f746bd8d7a22d436a88cb22322b12465cd15116b1af445a80a5119627c263dc11508c927c621989f11e062b124f8c4330a0615b44f88c989197029435e88b5086631ec64a843311962d147818c92919710cc1d386dd0a06232c2b484ad0132490a64acb1d1e0631d263dcb471e06325245ac6bd014a22d463d4e698b0e403a63dc3a718462ff47348c7b1a8139a68448c0898f7422461048b5814a1af463d88cb057222d46948e6b1acd22d605283a70d7a39a404c8c75116a4bf2735c43f261139a6594916916391af635e80a51cd23e6c3988e6a9f37234c1df842f081e2d02735c6d5223239ac1e193049cd70e9c56086d522ca2b2c73586a71d8a103c34283bf0dd600c41a88353133a08c42f54e6b8aee1d0c735859b105a427455e4e698d7a345636a871b1907142c46546bd8d7a11cc05286bd0866320c281856d1932032405b90711a2a41fc55b4d15838e0afa64cc3bf273a007c07195432a7641e2644c34518f1320e35e8433004b00944658f3d01320d1413d8c7980a60de235ec0a5074e1af436b8c790e36142c5658ac9157a422455f4c818c9a1b8c3904c798d7a437446546bd814a0e9c63c8c8119063054600843f211e15dc40b881910864eb412293f317820b3437286bc990745941d386dd1912326421f8c83157e446c285871b0d7e44742bb8e691776344e166959a99332fe425886dd0e0621bc417951b17b132265fd90891809320e21f85770dba435440a88171092210c165941b2759320660183a7182e2b2c285871b0d8a45bc40a88312a362f9a63ccc79057231ea595d503049e))) (q (ReplayFast.packedGroup 6 0x245ca01540f822230842bb8c2702c650042868319048a1874a01d32b1849474e0888c272316300418b8155279a205440294151475212616686e51091462e0b18316a0b304445e950298c6a0faa490c45528891876321943923a61842023d0b5008e30144908047216a47640aa816320b218745de86e1281e462a30ec61d2051462e258844517f5416685a804717d940a602394f49243011c48ec111216a3052023c6f3277a011c48e89212052476439681550a1a18746048bf9177615dc21f86e1059a462a814c047179524860238bea923b4a34023d3bd0de6011c48e84b120b24764396861d26e602040aa815d0a1a14ec0fe947b205220520fec63f17fa24845dc857710c21b845ff92c50e0621bc43a90ed108a1d040fe91930d161a3407087a4a0b312c43798bcf17924ed421f9058a76b2f3c5e48bb30aee451621f8d12a0b3552c9f98155048a500c4378704923b011c0888c210aee4ef460086f323b21cb40aa850d28f620544188eb516c50d6e419835a888b4ed4a3d4047a77a1bcc88a8bc723b21cb4040815502ba1cac286853b0c3a2edc5f8891f123a2fa4370857710c22fcc8dd8701201e445c437804703fa11148a2461d8de61cb429d872b23b205740b0808127e6501416791b3296e1874430849704be032c82c801d03861c5c09292eb031131de63b9192a003400438254039026211426d91930a1a5062459c281116547360708689050e4732946c1111819344e3708d12a28b204c422886509b60b2c28683150e5e091431f8610a22b04445fa50ed8dfe400688a94d496af1bac2fa871090c319ac8c28449a2d2032a1afc35f28e9044685a81110892301242cd4ef10b1112608884491811146e056880f0a3511265ab85770222218480091450892303c5fc8bbb17d61b94166843f0e7620b487651458dda2d5c08890b523b21cb404081610a1a017ca968bf914622f6c5f5811506ba10fca865019822a4062876ceb516b1351e04a82a89a7f02149464b5782221b540b184ff277a3cac18b85310a6a4b3c16583a70e360f440c3810f063209149d688470f7641c416e486182222f2a2a7d0ed1a7e351a224d001216a3c7ca2d43cb83fe2d5a088c8612002153c85a83cb0222305c5fd8c110892488c609444994662ef4288805f2872220c401941528b62fb2088c50b20f245141e590b510c240042a7811100be516c2248bf116be2efc51b82cd022a52e2224d4030891516e28590790daa4464376844b0992446c63f870f27920dac2fe811b214e02e4a5a94eaa807516c51c8a2b095e500aa2dc577022a12cca47945b10162f8aa2dd40328b62ed2a47c11503fe0b645ab8b4f087e534437294e688932d545f98bb7068307fca2d41118a22144c5fe8bff177228bc5ab85770c861b9416681ff1d6a20b441b88390e761f04307834105ba0ea408a811108921fba8a2c54f10c2308c2bb9001178628f4166850b228a3f745b282dd29be3ad28a2c10f022a2fdc79ac4c927910f2e85a88612002153c36a816309fe3cac229871b0a1a13dc18b83a705960f2c1e88bd1030a061c0d6810f0632091479a948f18222ef48a2861323a650e2a47d48f275a2fc45af8a37297312cc3df548f908e212c3dd882905ba15340ff8a1309662d5279ac319048a1b5438d83d1030a06b41e58bd1074e308c60b8bf7147a12cc2a68f35104551ce16b8316a8b71b9432187212863487ca6a52238a1641e2164c2c90c21425e35984da97a3142488d4861a16a2f34285907910c22f4248bc5110aee190c84b872090c3488c430925f14522f245e785110aee245c5e3811528b653445d98801059e2044a478316922f190c48b850b0992446c9e4811d178a0dac67f92432861516e21f85110dca50e4441881310ca4f341658f949eeb05147ba5099a1321532911c54f17a9436686c92228e471c8c8c9c5770c21218627f8163259a3cac22985350a1a4e8402f83b5062e490c04a918928b606122a7c6d5216a1ba488c863529724764396808102aa058c0b091950a1a18fc02f952d0a9e304c8c98bff147251cc5f9454f90c22f7420f854f17f651ec5f64861a326107c345885b10c254444148a2d097a152a8c9ca2b17b22f5c08a947b23265342a39c4bd28e554b636a91190c6a142c374844b0992446c63f95bb06d6429c2fe54b98daa446431a8bd10a1642d49de8bcd179e2f1451494b9179e54b45e354b9883e12f4a5c951906ae446aa5cc835105e20a442d94b8a807107ca01547386ba51caa96cbc9178a54b45e6552faa224342a96c4af2a530d7421f8c94aa4b15f437386412a4708742e25513a32a10547c6550d88d20d7ca8c5473a8e651eaa7ad0b5179952e634594b90a9553ae25284a7082214faa6cc183030a53160248124a7730a7caa248178b62014c103468f897a32922a7c81710261d04411868f2772153a77bc5811ded52e631f850d1ad91ac640a881710e2210c38086b10c2152de14e9372a887510c2a5497f80c225faa51c4550da55276321911ca91f05549e6547d908a45c2a3bc81109b551ce40a880524a551ae5fb9309176d510e4148860a87f01340c34d3f8c8234faa18c85b10b2211488587210d6250c2a1cc6430dca1c82a16c4ff21b9508e43a883f0b89507e20c850d0a95506631f8728a82b0454a68541183ce481a173c2cd05cd) (q (ReplayFast.packedGroup 6 0x3254232835d100251dc5ec460797c6190c5f341bf802a06fc10484cb0a0a4c1483c86d5267215a4a32951f008e4b8c1ea8317062a05b412c805512424bf22bfd46b17e515ee9a680148af310fc2a6d1a309b5145e00a84330c6a14140e3856d0a2e4cac35f917f012a02448a183790bfe00c484788b48a2f05749b844458fda1fda216c42d0ae10d8600a81c70a0a5362164c15d062d07f6335872a8227071c7c84111a3ae0c52023c435085a032a00ac015008e42d46024047a16a00546088113002a42d46938047216a07f422282cf022600540888bfb06c2305c28882c886c300540898445059e42d40fe86cb02221cb42868f91035a15345de93e31049011e0238509216a07f422282cf05aa1b2c3688113002a04440b18f2b277a13dc2868a2f023a2f04164d005182d011e85a84450596044c00a8047182e145c1b08bfb17da144421f82c88a2f42d4089801506c242d400a8113008e11144308c1685931b74381908910de21b442288652216183430382c8888b42d422281fd2316044c00a851727e61c247aa81f504be0a546938bfb182e1b74288870310ee20a49db854c8a2f42d408980150a2e42d400a811303fa11148c58bfb0db2112ca018c1702224452222d18b008e044c00a90b5182e0d845fd85110dba11145f64517897e28ca1b0c4b117d907f600a94f4822742d400a81111829005600a8c09002a0d840898a3109822f6a089c57906c207f400a861d059e044c5dd8bf9181e145c68a8c0a8a2f15dc689901109a6145a089c11306c115e61b081fd0a12005430e82cf0d961b44088857923b21cb49b9808102ba14ec7c88733038611fc1ab89250232032c33c8c068af300545e543618222005460641fd83fa245c00a891c83fb245c00a861d059e07f42bb8beb177645145fc41fd922e044e00a861d059e1b440b184ff09ee0e9c5dd86e10afd005608881fd002a45bc54984bd19a5005630e81fd002a044c1b082cf022215e46268bcf17fa503c61145798c3a07f408982cf0d9604445e7872d0a1a3e440d6902f0a990d8616786d102c65004286811123b231343818f9b1469044e0fe8111184100560fe8917002a12c45f840158c3a0b3c48b81fd008e31344698bfd184624c45f88bbf087e144468987030af215ec437886d1006204c885925308ca4f348d6836102260052469c61d03fa245c02386d1280214340b184ff059e313416b870310ee20a42a681ad29b100560cb801490c31b440b184ff2802143416b94d9121a469a0fec61d059e1b2c088886116b224ec46981fd097612fc5154733859e3f548ec41fd83fa1ccc36e8937281e2ee249bc5770dba4b1438189db280a34545ff47338aee1cca0fed1d90e5a1cac040815502ba143429d81fd1f2206b42a68823104a204c43893fb09b5234e4308577008e234c2588bf70dba4b145aa48d3808e24ec43085770c3a0b3c362893711a615dc36e92c51a26276c5aa843f26562ffa4edc6dd0e0621bc42293c110ea1d0432190111fea447434585130a2a0c7c5c8493b90c2187416b82d50d961b440b184ff09ee276c517811d12762f0625692911a8924ee0b184ff09ee0e9c9de8bc109fe4b3449d918093b71874795850d10c2276c25d84bf096229524edc16309fe1b4427b83a705ae276a469c57717861b744694bc18dba15fe381857f10dd276ea6c89db104615fe422857f27592d66430861d059e2ecc2bb86e1258a2d4249bcc0317ed21865ac9059122e18741678111178230044308c270a221b9468a8c2517ca190c20f917490c3044451d89370c3a1b2c8ec872d26e602040ae850d0a7618fc4308c2517ca12f420f944319fd2d6648b85090c3a0b5c16a86d10222058c27b8a2f023a533449b9180946b497c28482d705aa1b440b184f721b2462408e80c1230128be284847f079a061a30ec61d181228d42bb8a2f0db21874225940320e23ec46074a358c3a4a32451c6f70da6162e2c588a2945f18746048577122e187451786dd258a2d62517c0470c3a303a48ecbeb097228c244fc36b08fd187630e891d096212fc256889e915f3f848be489fa49e4ce444f8a2d0db2142422593c908f204741ab8119146a1bdc457491d945e1874800891d0a221b743818f950d6e4b145af491da002247436c844b2806308a800ca2f0c3a15dc80086dd0a22404496286dd14262d849778d1516a9503e38194058a223e6a800c61d123a1b642259403200146ce21f8f9590de204c7ca84daa22b1444802c6dd1ff31bfc7cdc877105215340d68f90888b0c5c0aa844490ff1b7443f4a2f8c3a462c7cd84bf145d3e6e8c58bfd231618742bb83cb06b70d6c2cd4b9181c2473a384d4051eaa112c28486d90df64ce49f991b3222a1c240fa848d023a11e41a3925c96c751147cd925c8c3b044485a89170db22e44268844b280618749f9954b0df6082443d815d2956097c06482950a7e503c2888b6303fe3fe411f9004a81f0444613461d8db2112ca018c2718422f042bb941b0a22187468a8c24a8071bcc8c19372a3a71bd47334b9182220c5c0b18caf172201a453c51158a1246cc22593c9091a1c2248ec917008e247461184b120033f748004c03980610fc6898bc2923b011c5fb4917923a04446068111222a011c6138c210aee474c36886c5059e2f04a078c01087e212440a8847110a) (ReplayFast.packedGroup 6 0x1844883911d07f217140ee9380a71718c49eb538181c222ca9bfc5e11805108637184209ef30fc47bc4f73850e3dca195c197065521ae0a1886aa65f1bb4997502f8c5640ba517c099145d209627f88249fe718f47f9537d8c724f0a7abc62f1ead41c627c9070a16f18ec85b531389f64f7233dc3510cf5051e0a39312a6bb065c9ae5277852649da905c19127153bde11e959687cb1bac77b43e387ca1c641f142298b82527c9058228a437170490d80faa6f70e7c01e806c8f331e643a6806b000a089a9b8c1491ef20e648a9885f0022000c9bf51e580f247929a5c2b70562032a997c4cb0e1d4c0641785a0a5fb1bc433c872aa5d703ac91c52e38e560a740888319021205aa967c66927cd4b3619892918532521a946c1c906693a6674c86a6a463147c9188ca1097633b27bfcf05028a3dfa927d3f304c20cd2829c08f20a5475e06280c70d0146fe03f808507d146b64e3935507c1460609e84a71a8a12928b7c3f909ae4c6263bcc0918ed451636786c705f944562ef86d2a1b3071c9c150d1887e11a285fc6f90bd542de2c382030b65423e0c4818501fe5172844c45506a9420637d94a2a0fb409411e9066a0e3147c47150598c662482824c36f089e11fa817c65d0c45401637b90b69d8f0214763500198123ff622995209feb4b3c27a4f9b81923e6a7f0c2950532188a622c5830b6631147eac0530b613e6e05b82be902f1b3c0f488169f2b00b49d14ec7868a00ca755cf4b1d8e052475546578cae1f443e74f91857209f27a5c145029e3d2a7b6c60b0499352683e823f20811e0e07a932f0f060caa6a2c411071d056e0ad8183034604321dac3b507c134be22b810c82bf057c2794d2b8df230243694d13807201b2688c3432ab12e465c88ffd1fe1326e241848b03d5325628590dc98ef1bec85b4c458b06189c93185b298130b446044c2785da1b4a606cbe5181a12bc5fa4c25818e0e3a611c4931823121c3694c0b926e1a3a5c8c241172130261698032980f018447e4c03853e08ca600cc0114aa12fc64d4c01897212c452c468fa7024dd43478cf097fb42045fcc23f20892fc637d845705a61b4a5e0c50908a200cc08d847a976b143430e4b71976a2dc49be4bbf813253925ddd50b0df61b4417d4bb9a6f612d42588c52976b336c68884af1a912e467fe902c970f01440924b638a0a4c125acc10102061b4a51bc5f329ed28d62f986eb0bd528be2859376944f0c4417d49db81fe061249dc107094d248636b857a9237023c0c248d385320b1a2dec5bd0e7518767f0957c8c1b1b5cac6460782ba0c622bfc6310af7141438d4517811e0adc13c41f5837e12b400a85050af6071c49085710866145c0fa43418c8645d20fac1bf0af60d04256892117c207d45f84341837e15ec00a8505095a071c2b585290a1a15c42198419124215fc30384b7144e28f451c83411425181e5da8be70c0e4c045f1457b837e12b42bd861d0db20b3c00a850529ba112c37d8f55023a11e4948860d06d6234a30ec1bf178e28a425b8bc4875f45049ce83af229515ee0df80150c3a15ec49d89db12362f842608a3692371b7425685051236403a4edd1bf17cd24ee30e81bf178e12e45144937926e12d425c8a2a926f2f5c2608a2c8c3b18745e949258dee179a0fac4b7146d06fe00a81bf03ea131c490c0150a0a1b6438d81c70ae20f5485f491d894e4d0425048d38b2652ac18a41f5802a06fc0fa88d30a0a2f3c382886f105e546448dc357217d245e30190bc91a706fc263801490c3018448d4733848a1cca412c16309ed07d65e981f5104a1b2c1679466904b0054282930503ea06fc18b94dd223605b41ea85708e670e9c30a460da6722d8a1b0c5770c1d07d600a81bf099a2f4a0dfc1bf0dfa0d84399860d059e07d2399c3610a2e18360df83610dfa044c00a4517859e18320fad24f002a534c0e3850527e6552c43d815d066a0ad415e825f0412007401181f52696049421881891e06103420a84110c6a145c1f0460da49e00540e393f3066a0a5412f92eb086b0074092938286c32f1c1b082cf037e005426d93b486c3462c5e38733179d06fe0df86c5265606fc1b082cf17a62fd4610801509b64d3443084348af30c1c3884361802a141498282d709b6132c3068bcf038e0d842b8856b02aa0f6c2869383021e20942bc8bfc904b32845358069170d183600a82cf269a132c26d86c52656141498282d7104a071c1b085710ad6055420c83db0a1a4e0c087860d0afd20963998bc689b7147c79541bf837e136c610480b822a202a26dcbd3231615ec00a857717ea136c219882510c310fc64c8be4904b34bc21a8caf1a564fcc1ae8643048a31da26dc0152316071c92785051e0615c4286848b091a53647b68155180210fc26d8815100a494c1ae8cdb1092310221acd2f1a5631143218435083232bca8d8709905e434221acf030a1a50e46578883105e546a1afc35f24a506fe92780150a0a4c1426581bf038e0d842b5857102ba149c21a83db0552049400b9049062906fe8c58bc70c3a2f3c00a85050dda132c98286d50e120f6c0df856b030a0aa42868155021e1836412843f0c1920965ec83cb10151cce5e49529178906fe00a855f037d1c2600a85050ae215a42938fb5062e05bc1f183572a3220d4404925317911876a3480148c1b)))) (q (q (ReplayFast.packedGroup 6 0x2fb222ec15108b929b636b86d919d207fc5c2445d88ba1b5436c8a0f021e4dd436a8a511476071c9f74a6b80a60834534c03106f1117636c95f908ba29a45368a2d149228045358a6509762952224d34b089129ae36086d9269a071c5389403220229ac31f938a94d31b64534902f87422952534c6d9143207fc8178f3b14d140be36c86c114aa12ec532934d14e21b748078a2d205e29aa22ec4b508ba1184afc95f52bed40be12b902eabf31b5c36c8a67096a296aafbc6d918024d3453155f58dba11a48bc55f3a56227caaf8c2db1e7557be0e3856aabdb384c02995dcabd70e841d18e0cabd30764af3c283044d57960098226abc7024c13e47d58fba1f52af0c0d5206227caaefc19b0601576e06d937aaba71b1499c53538a764d4a8fed5db2ba61afc36191fd0195303636a86d91819577636b86d92591576e35f86c3034a068c2524ceb99d612fc53455d7896212e453f55d5822a2c4aae9c6bf0d86015c02d84a6ab8f1c5c38a95c5810a0f9aae1d2910d4d570608a8a90ab7b15d436f92c4ab631be41815431a86222daad3c5890c45548e3739522a8eb197c8ca5399a8ea3a5435452cd8afa19049cc4f89834a06848594a81aa263e34540919495070c4c78e918295034b341994679ab4e29f450d81ff2b6228c4759866d150219e433b863f237a2a0cad38a7d09de5354416882f1072216c8c982450d1a292c150833504f23e2418c55b985424f0aadbc6d926bd56ce9f982451d5a18421a8c35109d20efaad8c63d146156be3369548ab5718ec13e55a98c7616ca1f2c3e51ad9569e31c86d722322812ad2c50706e211e263bcc7700654a4620a9290ab471bcc29e872cab3f1054206938cab3b06a418b50358de219b42f3500789fa13c27fdcffb047e08f48034ffb9ff6090481a559b8a8e06daaccc0d9050202b2901c2852405565e2439544ab1f5344120950a92a31b644a8557d8a2255f2ac3c4f90a0a05aaaadc33d0756556c1b2558580a2458aa8dd51b096a2a5aac0d4dd0a02131c0288478aaff190c30849118c62095c18c83150d9e04244888626aaf7162481755798d36396aab9c6390b6d4d662199358aadf19749c652eb81060a7497555698e2e060a78dc3ff1e355586067806ea12f158433f84150e592046288910b1022425c390555d899a1c3aaa7c393067607741ff921aa7c74f8c3494bbd83fe2ef24bec60b12f953cea7980caa9a300eca685547807601b2aa1cf95023d54ee11f8798aa7308dc11982f1236d54d607b8132aa632d6408f552f8a024d82a96c755011554a61cd8f36aa4313440b5551f80a2047aa86c5af28d1542e93e82a6a9eb1bf430154ef8b5e26eaa75d54f0e355346120806aa97300dc03654b7a54a4fcc1864e6580f601e473247a583b61e92124ce451c7e092472151cd87ea4732955c18f255604c2a5ac07b0502473aa55c7db0eb9528e31d85b0a23f2c1457c851115ed2c9e0d5911e95ab2b54553821d164d523e2c085f30b6551ee0f6829b046151de00680130421516e22584a4931718b44c5530d8c6e09da324d30d28b5144e32485130e4151d614f8236a8df0a84349546b87de1092a34c053041d519e264870ea8b70b94174819b0265511627f9304a8871b4436584a4a83318bc98253a38c861c24a6a511da74644729c4c19f07e64e22a07c457094d4e0618c833503424baa90fcfdf243e275a3e3c643247a443430e886f10ea067c422883f0e824e023d4c7c7048d078e0f187a9048d501607083f3239d4f0e2bb883310864f0c2cd54038c86440619a82a12239183e880860ea7f7014c76353e780ae49cc0828032a56f17048574e79850639e2234c82f1006168416d8468a4530c5c362831901064464317863d231147f695c84050941457612d824f00293fe60d0808101d647f27e5c0e1256d23ce041807f04ea23ca7c3c5d922493c96041829b019527ce1fb833f0701276607a818d02b126ce2a281931ee11dae01c876a9347067409c48679d4e4e4c433499f8c3e3e1a4c5c5830c45260e20f952e929b0364037490d8b124e2a474c163131522f6147832282330464ac948a9874e1882193c7cb064d1b6e31a8f928b7b17043a2448b81ae06cc914806c825f0e5486f411982321bb44c141198dee01844bb812f0dda1bec37986c900c213bc4c381190db6008400b85bd08fe11e4256848b0e06047c795940512d516f60308509119d04661ab806106e204644b9412f825e13bc2de88bd28ca143437d86ed0db622a42588ff8918712c48ae48bd89de16f409794650a1a1b6c02b8021002e12fc0928703121a3aaa2dec0c30de602fc09794650a7e1bb436584ef0162015c4cf8fcb117a12cc755918b039904be37986f70df61bb436d848b025e27644a682cd09de27cc4cf805b00b2008400b88bd024a16f44d98f2b11d116f608a8511282a10fc7778f250b7a200244bc511236504be36d84ad09de1c0c37686f30df604bc44b93e710de200ca0289a3282a230a9f3c06112d5225e2458f2a825f008400b8127017e02c40e68897061a04ba9f1d46f0e013abe02b8eaea7bb0b3c9e853d7905e21144eb93c3a32607e41228276a76f18dc15c86a8a76b1b3c1814a358b02016c02c8a34a7470a8419850a58aea220c4428887105e20f43a090a4a73b4e2c12b8b40a703191436f95050afa) (q (ReplayFast.packedGroup 6 0x36646fb4f65880220aa6f9c6d505723fb435292cb0daa3fb4762815b0db20ae406d839f07460e646b795ff1eca0c446f98df91bea2e1c8658491028a366a7b2c6d50dae17fc93f8f650bb20c446fa4f658daa42ea6f9c6d51be53b1680b8f650c6e3fb43528ec49adf1b541888d6e9be70c446f952cb862237da92ac049024d491ea35860b0fee468e3f683aa9d8b1c5c76283eaa1e301440935017857238527b2c2b904da385636a92ca9c131b5436c8faa916b1b5c15d863725464a9403f94bc82b71b5415c83110dae3a446e0803b02b603f46cd802d0d7e1b1436c82b3116a05240918db302f20bf46f88d6f0462033c0458dd50eae08f4171922b118d22d60ad80fd01fe36b436b8e911b8200b41598d9b0d7e1b1417e8df10462375411e81d91ec9056e0108027005a1c5c35f86c50daa1b0c15d82b305720c4470a8e091b3622d4065815b05fa37c411889fb05c6375245ace091c2a0ae436a83110dae3a446e090f11bae37dc06d80f1005e006c01686d9056618dc1bc88b51bf9382670a86d505720c4436b8e911b82432c0828e2103463822710c6d70db255a4a9581ff13ed3826010802725460fb415c86d5062236b46eb8df701b603c438b82bb1c11385615c86d50622432c6eb8df701b603c4013871705760acc0a2814f1b3636cc08292c1034636b41f68e098396061c1318de31bc33df46f84dd785721b541888d998d4a37f26cbd37f0bb21a9a45ac3ed0dae1b54150869b0bfe365c45a87472a8e49fc9bd83991bae176470548b58daa1b5c2ff85b907da1c5c3b787eb1b32378445a840b07c122d62dc86c10d7e1a1c45a82df0262029c0ce819b0cb221fc7048399202d382636b86d5198a07fc5c04de18b7238546f0898f0bb238826ccd1e90ede08f49b695631c11365e2dc8da91b3e36649bd85d90e8e365c8f4823d2ac53e1636a8f84a1e30ae422e90cb8daa0c446c350c981b60e8c214928300d942ee1888dd4a15f491c212505f8daa3fa280dd4b1295a09ea7f6c6d505723fa61888dfc9f5b1b541848dfc9f5710cc2674f4d9c263c9e02695dc9d8b1c5c36b86d900a60f9c1a283789cef1f84ab58b0d80220e02534d00d047a41124b5ca09022a2c32441c62b0dda25ac3548ec50e1e120c2468a69110615e24b5c8830c5651d420d86d522561bb4387871b091a120c38884070d3a13f41e1853f2ade18840628e771e4d24267a689091f8d220ea3a841b0c561b5438d840712d63eac354888307861884367959c9f5718ac36a871b0d3a13f489083349f3b07e42ab4f97887e468c26c4f338b123e62793c6cf06060c1a77ec53f1fea032a762c70f0e22198c32e84831cef1b54a9c49979dfa08fc77848738dda519a20dc8730c56106c2aa9304910749ac8c2441b88361434264899728ea220c9118b04910739dc441922315f1220e31586a70cba18fc4418e93a44627fa441c8830e421b8c3728c3f1e1a315a441c8831006488ca0a8af69cef488c57a4997932e45da534d3b506f9265e4cb85552c39265e4b5862b0d4e198476286af1f56521c1ab84ad0836197431f850d28ea39dc37692370356132453489971e4e3ccc3908e93189e4f645eb4f3398be4f645f34f279e4e333c3738c431e1a317a793c6e30dca562461f4e939106200c4ea499794ba29545318a570dc61c844cb92529cef18ac448c4fd2609106e73b841b073225ac31586a70cc23b143578e77058a3c9c7d594870daa3fb44489143031606ac0d48f9d1f5a3ccc8648e929e67035c01b808b01ee4bb2448c62b0d5e1a9c32e8e77058a42ec4b586611d8a3c9c7d594871fda035ca3a86d501660aec07284c911223a4c7f49063006e014c02890211e6608f40a790f09e4f39dc20d8399025d39de244849b0e1d106e4b5862b0d4e198476286af058a39dc7d5865d28ea106c95190af09923eac06580e50daa224482f8fe900a60144246901b1e4e3e5c11e814514253fa67f48e7d1936081a7f4c379068a45043d9853e9f570064015960509920de220dd0ef1cee0b1431586a70cba3b1435781ab034a06a47cb8fab215e224420d905e91231b54534846d2a71106e06d818b21963fa40a480f700f20a3c171925523ea1dcc20d8890a19318ac864546986f200c4a344a69a95a39f4b0f8239003a29a2b0fc6d50dde1c441198e8b003a4c724b5c62b0e6225aab0ec62b260925aea3a811900be1434277805b00ae01844c385110956114c4b54d178896345aa71c63729c5586e05d80af00fe020c1638278a62f02140419316ac3318e42838371237d1e9607087a4ac2f01fc041924a9feb02f405c808501023fd2b0ac6eb0e1d4c9e31893268bcb1b2c36785e4ac274ca43125611a6ce1abab07c083265b0204996560d88ee0de278ac6391e29582e31c85b0ac1318dc982485d8a0e0dc442e937c952f2a5ca8c56078c7a44629e5c3eb07ce0d5c1d393ca8a43148412993568a4300cc0b4927287630ec429084f0ac0b020c042931a9fc718ec1bb8fe2ac07161c101937ca7a71b5c9e9560186261b4aafbd5f71c5957fe92b8f22abdb0e641cf95ecabfb0e646e255fb87661882afcc6d70daa180aaf6d5ed1c3d57de1cc8e1eabeb03cc2ce4d999b3236846cf80db131d4dd606d80d91bd536666d186a51b31440659c81ff15652ac60ff8ab0970b1b5c36c8b5503fe) (ReplayFast.packedGroup 6 0x35c4c792611c96485cb2b8f47846251ec0eb8f471c85595e05f80b91ad608bcb0f82f50276512471f40679cae174c72c85d91c9a0ffc0338e570166031411881e51c7e09047228e472caa0b1c2fa8308acab391c1208e45065a593471e40679c9a39642dc818b05be04dc3bc87e7070e0e24033800d002247d4b29c2931c9158ae062962b0465594672e8e4aa64339240f681ef264238f40d0831ca6430794af28e3f0076035c035874f0f6a1ec63d89320abcb38fc12093219cae4c84722406380c643f6729946d00cb054c0d18e3c80c701940318e3c80cb395c0628d6b029238e472380651c820bbc11b82310bae121c8db4065aca2052471c84911c9a035c0c58e490526069c71d8079241e48ac90680651ea60e2403495e480cb17040324063aca2395c06281a3034238e471d8e4900c6391c720888101b2036c72290fd1ca15946200964f1caa06aca36564f87fe1004726832b89123952032c4911c99018e0a48e3d1c92069472a871f1c8e04aca36863f06560194397806317050cae7248293034a395438f8401034238ec03c818b018a02b43b487cb0fa2593c32c85b9046e52c416f832b1c85593e06380b3018a1a1c8978e450d124b5472851f185be51ec721828d00f6031411881e51c7e08dc8f88e5707fe1764726564d9cae035c724818b018e02cc0628d6b2c9a0b7c77a823128f608dc71f81f103de390c2ec85d70ba609043698e4d1cb239141ff96210e96551c1cc8e510d4a0b0c889843aac9b395c06b8e49018a35acb248e3f048239149908e590526593472685d9046652c47218df300f6395420091faa643031c05980c50d36174c99d867f29624c82b26c18b05260ffcab591fb00f6592e0068e43071216e4a5856499cae035c06281e52aaa529472685b90ba639641ff898f2896392ab23c7470ede35bab22c7cd2721590ea688e3eac8351ec03d8e42ac7f0984161563d81b64a2ab1dc2850526391472c80ed08124a7aa9fc40d1ca9515614b94ad046e587c71f523187de0cf41d55095801204c228ece590d120fd407085b904fe032428e8e3903364594720829b0bba390ca53881b0caa1964305871f1c9e3954a2a8489212945960cd82e32172483c912922b001e08aa85cc009001642e228ec38b0a39425612286511cb2127471c85b909da38ec8b28e4509c6394c03d827f1ad642549f48e50a2cb09fc14b8e411c9207741718d40a12b065434480e11a123b5425e91e49a8308ac3ba953e9a131a2484a46519cb202d41fa83ff08020fec7288e4d1caa393c2448e530ca21624a29465189124594ad0851f0a6644cc8818b710ca248c46698d41095e3422b1cd1511cad58de13a824116a558d63b387cd05be4e42b19c1911c91489e0768e5107e20fcc9138e4cac6335ac1f883f31c9a37cc72a562f829258b60a08e38848f0a04123562b8ba6395a896c3f3225958a69448e4eac4f003c113562587320e6c728855b1ca5588e0c882851055588603d828b241d4aa614182891c8a4aa4721561f847a587672382ef1c8151261a39448abff01646b594d100d638fc01a81e5007a00cc1a38e4aab13066cab4ce4705de38e2a61d20d13e53dce72282411ee552f6a318399048200eca26548b83da079431e827aa8eb07b40f78314a8d744bc7235467865a391aa26c0db00dd213e95f8e4103ca0384427920d10360ffc9cf85b92962390ca538e49033638e411a93b585de391a9cfc39907fe0e1a976cef51c7d1eb6146824d0f5a19521a8c295058e0afc12b8025081a0d42743c07b1d0d4b2e2468e38a57f0384148823f25330e6478d52898782392a93fc4ed22c949c671c9227893a395290dce3928da4a6286dcd6b0e353aa61f88ea90fd61fd47e54ea9850e1a241f886550c0a3aa41c1920d0ff23f2a754cd6b06720cec8a58e4b09fa522a428c2411c7d01761ff85c103ba01ec148921b07061f7c3f2920d23aa3d0416f805d101e483a02ec0d700ba38f475480f125bd203e7948e3b032e392228ec29307ea0e3c24e84910b723954729871f033e196428e880f10a14326a9f927128b142ee2e794c2825b18ec0965017872a0e6486d468f8d1e30066008a65a73e130425d8a649fdb280450284b1141d3b1625c84bf19d13a6e40888009c43123c24286d29be7125424d91b6988f44146234de3829a05440a98e9a9bc3035c913405587d6015428581229baf27e408a8aba82bf13fc0af4dad8a160f826ccc0db251251aa6b7c149026d10ae36b92be82b71b5415c83111ade098c03f8ec502b61b6415d82b3057210ac45a90cb1bae366c6cc81cf02de51346d64d998d0e37842198541028a00ec38b8df701b636646fc85692192521c1f8805b1be937862a0814500761a1c1f684311bee036c8648d991bf1375e6f1807f2582068c1f69553039610c40b78df71b5a036c07a8de09b3315042ae8dfb07e636643fa84269b3337ec0ce876f060122d60bc925488571b640ad8d6f298a0ae46d990cb029e3b147108d990a821c5c6eb8df70ada06a421580610a4e22d2215c14f01ae1a1caa387510ffa10aa6cccd6f02b61b5436c82b9298a432c22e8d97899e37e26b7cd9901b610646f986371d8a07e413d803b0daa0ae41888d6f01161d5c906874b00de08f46fe8dd50d36406c0f68d971bfe16e46fa83f5070d366636a82b90622))) (q (ReplayFast.packedGroup 6 0x1f9c3a8920d095a398472280d900da51b41778e4928f6203cb108e429cc30e4c01e90951c7a018c6b582971cc1425606b815300d917a61bd863f01da018c6b58e410bd2425411e8e471c7e5224196826f0aca074a84ac63f06f617a43528e410b72391c89782951c86214caa7860b2c512c365868f7b833e3922586c39901b60ffc146807b015a20ac3b491530e8e1f9c7bd90950b823904a568e951c7e0b7c01d806f28aa38e458689a2a12b01ec14683ff01b61da43f394609ef7036c3b487e7073216e41c3424b852e0b0c20689bb1c9e4a4c3ef92171ef6390c146860b04953dee2068e4f25261f9c3a8839901b60984a3d8e3f007601bc724961f052638e40cd8f629e5b390c0eb8e71851a3db24ddc5b91376390414b8e95058e0b0c80d863b0bf60c1472349bb8b720fc406d80630b82396420a82990cfe12a4302871d1c921d7c95280cb1c8602040ee8f7b1c751d7e14780571c72066c1718e471e5a38f40a483290f921f2c3b9909501590c76a588e4080cf55ac1c04065a3aa2ec2031c063063a394406d80651c9a019c72080c707460e7c7298e4b1cae449424485b90ba2124472a8e591c723d3c14885dfa2ca39220a5c88b1cad018e18e8e5100c60fcc72a80651c9a052c2448e528297019c720831d1ca2018c1f98e551c9206ac71c82e3034a38f40d4944f01b615240a592aa80c726ec71e831d1ca2036c0338e4100c601e400080091c76069c71c8e49029239c49b640639cae019c7208881018e019472680631cb217448928e4b063a394406d85df00ce39040c5920f0ebe1d2c11f937b1c8a391c87e869b24b1018e18e8e5101b6177c0328e4d00ce39040c580630522483c3af874b047a4dec0368e3f1c9600d400185af259256843f087b093770c7472880db0bbe019c720818b0346068471c8e3b289e392403c828f05c61d7c8fa823f1c8e018c7228e571e5a39622efc5b900ca393418e8e510316031ca4d838f138e0ce41a18e4f1c9601f401e85df241e4a3c3ec868706ca391c72b85951375526e03394919c8222061478e488bbf43f418e8e5100ce39040c5803d26f6177c3a3821d0ede20ac03c80091c7604c40d38e3880cb019c72088811c723924147818b034e38ec03c831d1ca2068c71e80df035639541cc912d0d0e0fc4907920d00ca526c2e094911cb1526e6648383047a0cec71f8e471cae53bc7255491863a39444408e39034638f406f81a71c7601e40c580671c82392414781ab1caa0e648968687018e03142dc86831cae3e34300537f87224c92032c31d1ca2220471c81a31c7a06ac72a85471ca615bc032839714b10196729888100ca38e2440c31d1ca2220471e932187e2037c9b84881863a39441f880671c82068471d8e4901b6220296bc2c3242b444421d4f4f87fa3d3c726431d863a39227b2d15310bd3d3e20083f91cb23d94727431d9cae019c720818b018e02cc1478f4f1c72069c0d581a31c76395471e807901ae485418e8e450d4a4b5c3c381b90a8210ea96bc18b292a20ac727840107fa39647268f658696222a18ed2151e9e38e40d18e3d01ae069c71d80790356395472b80671c82062c06380b3047e0c740dc85410876019c720828f03161a1c34c8f431cb23d943d7431da42a3d3c71c81a31c7a035c0d38e3b00f206ac72a80671c820a3c0c587870f1a20ac3cc83fd0b720c7472652159e9e38e40d18e3d01ae069c71d8079035639540338e41051e395c0c580c70166018c87e8e590d3210ec2a084911c9a0ff4056878d036d3d3e72b80c701663d3c03190fd0292396496b8e3c9e9f019c72082e3031604dc0338e4105c60a3c72b818b018e03143bb91530f9a4754990823d047e38fc7228e471e9e1a9489782611c7a390c19480d700f607745d8871d242a16e42548e58a643019c72082e31cae062c062949b118e474406c8e3f1c8639148f8c2611e9d47ae34e843a9e8f477403947b1892238e22efd0fd00ce39040c591ef00f238ec0d3921b1c910c761fc89c71c9d04ee06c94d0817f392c8938e4c80cf0c740628d6b00ce018c87e8e591c8e0bbc11b85df2b2d019e05f831d034638f406b8e4900ce03140358747245e3d1c9da831c817f0c7406280bf017235ac01d803d1c7e392c0f2823304621be417a813b28910c760338e39063a39643d8806323e247aa93bc5d904651ec618e8e591c72019c0c580c500c647ac06b87b11ca652448a9874d00e601ac1cd803b1cae3934aaa8e3e863b58ac18e8e3902924c828f5ce3d1c92069472a81a11c76031418e82312c560b7c72c91eb0eee1f3493b431d9c7a06840f781ed06391ec603380d702924dfc72c962b03ca38fc01d806b0e9e1ed43d88e48a6ff0524b27937f0076592471f537f8292019c8f880d703164dfc0358009295d4dfe03180670316035cb2991ee80cf019c9bf8e39018a018c72c8e472bca0bbc77a537f818a593416f806700c605240348e591c7a57940d081a503ca5294a278e5526fe16e472689a307fa1de43f38386ac9b031411881e500ce018caf28e58ac630ffc72c40678316031472b8067294a08cca5882371c7e579472182df0482587c72c807b051a391471c9655250259347288e3d2c62036c0d0944f23e9019e72b818b018a16e42e985d90bae396472683ff00ce38e40d381a31c9238ec71e829300f2) (q (ReplayFast.packedGroup 6 0x395c1fb8e4d0ba25562032c05900c904e671e8e450212052405180a907da018c06581391c82177c16f954f047215042ad93b1255606e4729868300061e2c2f085d30e963934a94909484730b7c71e810901520fb4031853f04721344a278e3b25fe35ba2f1c2eb1c8d177e0848149014602ac77a958f1c7d08e66b5879b1c9e0fdc72685e11be608ca084c29f00cb04e4720400580c635ac0138021005e178c71c80051c9a34bc71d8109021601941f683ff07fa0fdc1f88e591caa393c72884ed077e186c369872722421e6c71e8047053e0a647208e45027327b472440659a5e38ec2f18e39255203c4010802700c608e472a806502723964b2a84150196177c7289463258e38f472281490445177e0028e4d073204e472c82391caa177c2f18e39255201943ba9655175219460cd8e488bbf04e472c884d1c8208e472a8021004e177c71e929121f9177e03282391caa1dd40028e4d0bc64dc471c413980ca08e472a85e31c72213472087752552001409c8e4c80cb213472080051c9a178c71c92a900ca268c72c81398b82177a032c0c9109a39040028e4d0bc638e4078809f01b603647288e450ca20a6414a81391cb2390c3bb85c100c9268e4268e410bc638e495480f1053a3924721819b05c64aca426c84d1a5e38ec08581092c3d213642682971c8a03642f18e391c92066c14d8e4300f65922426c84d000a39342f18e3901e200b41cc95e50b720e1c3f1915304620b7ca998e48909b08e472a87750bc638e401080271ca24ae471e818f0292001472685e31c724aa407887e10ec601f41ca96288eeb00840138063019a036c06584071ca108e63ba8e41005a213411c80d91c8a0a5c7b785b9046508e672490b9000a393407885e31c7221344d187790fce1dcc3ba8e41033a34bc71d8109255200b49129621001a390c1c4829b0b7250ac11c50b9800a393407885e31c7221344d187790fce1dcc3ba8e41033a4aa485c92252c42592a85ccd2f1c76042c6b580d91c8a0a5ca9c85b91edd21363ba8e4105be178c002850d1a5e38ec085802d109a08d23bac5e31c7204d4b1c8e45000a3934a3b8e590b821dd42f18e39033a4aa40788f6f217248923bac5e31c7203c414a8e431c920b8c3ba89a2a8ef58e472285e31c72067495480f1053258aca3b96559a5e38ec0179654acbf170411f93a8ac7303642f18e39033a00147268d2f1c764aa4017823f2752170472c96392cab01ec03e8e431c9e103c30f8169077d58e62f18e39255206740789477826a48929d4d3a928ee0e22697c0270042178c0aa802f0036490c69751e5a526393a7b7c0051c9a178c71c80f10042009c03180cd01b6032c7288407080639547b78e4e8bab042408585dc800b395c00285d50b9600bc00d8021004e00b46b590c48ca3178c71c802700c61942002c02f000a0e3a328c0ed1c924a7c1718e40800b001416f85e31c7200b406482391c8204d61718e48800b178c71c92a901e200141f684110816101472a8e4f1ca2067403e80db244900163288e45000a39440178457071e178c71c80f100c635ac09a84891caa067409c915323ca052471e94630ace10ec99581cca3cb03642dc85e31c724aa46b5953b1c8217742f081091cb238ec20091e4826b194472280d9005e0e3c2dc845722ae178c95484a528da04d48a9953b2c9a3902328c0051ca200bc1c78021004e018cb1c80ed10c617a49528650800b00bc1c785b90bc64aa406d965f1caa12247299661026a51b41d18e450eee454cb2a91d50e9a3904036800504555986b2f8e550912394c2f192a9026a1ddc8a9946d23aa0e8c3a6965d2cb23902b2fc0db005e0e3c2dc84570bc638e495480f11ad606741f9922500f242e471d8e4102121772b2ec0d926f6392cb2dcf871cad595601680632c720a5cb2a5657acae01bab2cc23f129a595e0028224826b178c71c80f1091251b409a56398bc638e4078802f2c720a5c14a8e411c92390c1c785b92a661dd63ba8bb0ac73178c71c92a901e200bc010802700c635ac06580cd01d238f40a4818f23ea01e471d8109021658e2b2ad56b1cb21784119564d8bb2395ab24d2a901e200b491282df0469591e0e98e3cac87103472744f389fa13cab15c021004e018c06680db0196102472845e3820a041c18b45dd8bba178c369561f9ad61bdc36985cd1cad57960168232a5534aa4b298e58a553009c13f8021292200bc00d802d1ad6490c22b8233222b176c88a5297852239640318409255132de6b58df31caa07bc0f88e211ca607b4018838f1cb2390c146807b01b6102c72786290c161cf62a183f5074632dc94b936b128e335465684290a321cf2acbc193225955ae1fa83ff07f639447268e4f010a218aaa7c71d1c7a063c16f80cd015e391414f8063029203bc724963b0652395c3e485d30e965294b21549b83360524a4d964729df036c6b5806d07320e8c7268e571ca60e74710549b8336036c0008007000600ec0988e3f0ef21dcca5687e70b72215472685e11cb252261fa8293241d5156721807b0e8e20ac9b6ce47251f39240cd8e39101e0bb418a51f1852a47c24a6c23f129948e61f880db131e05249654e61a8d638f22f4c29924710e4e19d83ff072616e41c187e70ea200f484a8e3d1cc239042f490fd847e3912730c03d06760ffc1c985b90706) (ReplayFast.packedGroup 6 0x38fc11e8e411c8e44bc71e8e490472522c92042018f5a3954305964281f707847268e571ad6080472880fb2676103c72792930fce1d4415f803b266e38fa07dc3ed1c9a07841008e5101b60e6439a8fef1ad6396407d8e410442393c2068e55161a53ac721422187da39340f082011ca20e6406d8fef0e6a396407d8e411cae35ac1d384171202092a100c1e107da032406180bd1cae018c09a86a52576100c72c82c31caa393c100803d0076392c71f85af04de4c1430142018d4a0b0472082011c7e47c4721860b10a50806ab1822104010b0619f83890fbe1f8c90b87cb05824904a3d8f2c85833decb2985e88403558c0ec87950402485c2ca86031ce24c141328e42857f0e64a2641e1a17239042dc8e57064e0ca472c85c11c9a271c0f08e510d4a449c20282c10c2e4dda0f0ce57064e0ca472c90b91c82170472685b9138e393c1fd807d00b60a4400280631ad6036c39e8295254a078415f82c7082209843438e551c7e1c6c11e81d900761ec47298863241e47bc91582250d460b7c469d62f1c79218e0c98e3d0ac6554a3d8c3a30a864d14a26473d81b6395c19383291cb242e472085c11c9a16e44e38e4f07f601f41488e4303ba182c3c88e4b068644946a280c91caa07843128e710e7a1eac729953d0f611e4630583fb007a0e7c19e955b248e165498843298d36234a193d0b91c8216e472b83290d361a9415a8e591ca20a442e08e4d01b6018cab590fd138e10447278e5500fa392438f819f064e02b2194d0b91c8216e472b832926760b0c72c80c9052a17047218e4d224a392c30085fd071e271c8ca931b0672393c3c88e510c2e18e41f4479187f6036c1cf8947248d0ca685c8e410562218c72885b91cae18042fe8595065239342e08399137639643c88e3f04c23e342548561081e4c6a3c8c23d03b200eca2682010f221d3a194ce570b7217f430090b91c82218c7288063138e43f4208832908263962194ce551c9e0fbc03e80db0c7e0a447908d6d1c921c7c0cf87670f9a0ca410e92b5175543f602d90fd0195218e2dc8063026a39642e08e4d080a218c87ec02b071d42e62dc8e9529624fca7b7d20d070d3d3ea9f8e4e87230fc41c892f88d3b3934720828301b60fb495f8e59081e10547278e5500fa0cfc1cc869d29653b1e90683808d3b0014031819d1c7227cc3f287e723aa1d4434e96569cb7064c71e4df39cb2105472a81d701b60fb40f68e431ef622ca195c32b0826395c65bccb724ed0cae69780632a4d0bde031841105ee0a5c697952685ef12242088d6b1c8a12746f98e3928da59743a3876f046a0b7c32881368473391c17b8e45051601ec71d80d705be0bbc4f68e391ca247ec076829700c60fb4ab5929f0472396217bc28b048a01ec71d963301ae0b7c02c800505420bdc1208e571c7e58d40f283ed1cb63d3c036832b1c96014c7634f4f87da01640028035007a392c763cec71f0e393c1fb8e4c9cb71d1c3e2939086570e541d08f4f1c9a0cac72942f79c8a39249968e3b2c660b7c06c8005059e4e443e487cd0e964814aff82f71c7138ee0a495689a5f34bc74a4d6fa6823952697c0e91c7a03b47288c279c8e27b616f82ef05d638e4a4d8e48909b00ec066909500de38f412080e91c891dd611f828301b20014031874b245601ccb2c946d0d3b0b7c0a045cf9c72066c90d431d87fe394c14380d907360c74721807b0b92390411f8f1a8b93394c1cd8e891c920bbc71c946d033639da18ec28701b20c74a5889ec817f0e6c1d080be88cf160c2da431d87363c6c18e42378282121c2498c26826b119c34e8e451cae102434c8e47026a08dc720823f050638f406c800500c635ac3ba85b90ba217242e78e4d109a394c38686031a5e33241ca8e4b0b5e38fc0ec822723d21d1ca6881492c5e38e41768c109a5f3d3c72a80652595213672b84670d3a391420486991c8e04d411b8e41047e0a0c71e80d902a62134a8580728eeb119c34e8e451cae102434c8e47026a08dc720823f1c7a1dd492c8e5302a6285a3bac84d0c021c347294237816a174c11b868305de553c71c44678812395c03184670d3a39141418e570eea391c09a8e3d01b21a642048d2f1ca61c3421d86010ab616e42e88e551c9a3d3c0c993a89a5f395c723869d1c8a1dd409a8e3d01b21a642048153109a01cc3a6878d01b2102421d85411c9206440dc47758812018c3ba49ed847e390209ac40900c603ac09a8775847e119e72082f3853e174ca9341359346394c07580d90d32102423382f31c861d1c91781351c820a7c3ba49a381d61a6420492d485e703ac34c8409000a35ac256884d00e601bca368035007a00ec96f8e4b1c7e0bcc17685af263a537421d484d87420e6c7258e4d0ba2449209ac00523d2474416f92df026a38e2233c0eb0d3210240318d6b01060a7497592c100b60184726846728da01cc95889f31c9e396c2dc83c12ca11dd603180590ba63c94a52867f1c8638fc302943c8e4f0d0c445469d9cae1a642048d6b01da0a6496b461b81da573a30bc503087517a616f92751c91177e19f833b2c5104e60c99494814703b42f440659c7a052409c80651c8a1a74724805b1c9a0fdc72780a30156016472080c1016235ac17195cd1c7e0b0c1378616827308e4031813905324aea11cc0050052006401580851c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3247268399042238fc72b82a107ea01ec72385c90e1a17fc30086330d5503261008e5101f60a6c721829f1cb2032402e80d91cae3e1c2ec8e4b138e1e447274211807609040ed929500dd080672b80fb0536390c14f8e5900ba35ac1008e4d0bb24d544e3834f1c9e18a430582111d1242047458e4684230a8471f827504822d7a100c20128a203ec14d8e43053e3964305820100ba036415082150422092210ac2411c7e08460f2944a8403392c1ca820101f60a6c02e82a104223a24b1b8e3e8423392c1ca803d040203ec14f8e5907fe0a6c721807b1c9209fc02e82391c7a08441208e3f1c8e0c7438685670fd1084606c95892515080607d829f1cb20ffc14d8e4300f6392413f805d01b216e42e6822d0422393c1e08e4b007a0cec1ca8201272d084672c8e4300f60a841d3860b067e18a41008b7d072a392ca25827516bd08062dc83ff01b200140318d6b048238fc723944b1c960e541c983831ca6483411b920f033638e207dc05900ba036403180fb1ca247fc727807d0422393410083f7067e090409a8e3f1c8e3964a528ef505de0a1c2dc8e491c72066c39f421181f6394402c8063080a032c0158e570bb24d52100c0fb1ca2016403183a7040239542038f250196390c09a8e590c160844203843b2c4a23fa108c1351cae1a7c312890a840303ec728805d026a39647bd8287067e0fdc03e80d9241e48341c4828701b201f43b487f3274e1ebc0f0c287055a19041d540fb9cae01740318d6b01f639341f881e10b72174c2eb85cd1cb20a1c34482010422090471f8e47109e3bd417786590caa39241758e390c0a1c7c369819b1caa3d8c727840d09d234fa108c0d9057e001c42a85ed0fc908063a387dd273d078607d8e4d00ba0a8403194a51c7e00ec12082bf0e9e1ed47b982331be6549a07dc5d9196e176403184132a4d01767228e5700ba03ec72881e11c820a5c2ec832a83c303ec7288e4500ba016c031821103c20fd41f78e591c9e0a6404280ca83c339140f082011c860a2407d8e5101b6085403d920f24562ec416f800500c60b06724824b85c658b210ac20126d908461008e4303ba0a2407d8e5101b6391402e83ed0822102c2098e551c9e39647bd807b0ece1eac73842018422391c11e8e3f01f6394406d8e4500ba016c72b8063254a085410088bb0822102c2098687065a392c72a8e4f1cb238f4724839f00fa0a440c8912c842303ec72880db1c8a017402d81e100c60b04952824b07da104420584131c7e39547278e5903b201f41488f7b04210b0672380fb1ca2036c722805d00b6078472b80631c8601ec1448fe72456475417982c101960fb420887671ef63952160ce43010a241c1608e4e85e7390c03d80db05323964724928f29110b062e585d10c523964305890a849703ec7288e4500ba016c72b8063254a085445d840b0d0e392c727803d073e366207dce4500c6395c02e8405049603ec720424b852e1764a9340fb9cae1a9402e8405026a3964031805b254a390c146861703ba436c1e283d51c9e392c1fd860b067a0eac3f887ab049901760f08e571ad6393407d805d026a1a9472c86170bbe186c1ff82951c86436c1e283d51c9e392c305839507564a9c1c1405d81f639340f080631ca20174727824b1c86020c952929f1c82015c71c865111023d8a137c2df101e38e2125c24500ba393c7268e51073203ec72b8063049639041ce82f3253e18a44be8e58849709140f0828926da3d8a02ece4d1ca20fc41cc80db01f6078402e824b04de390c7238e49251e3dbcb10426f80c656d4952424b81f6018c042929f1c8239341f880db03c2395c1258e590532032c02b8e3904de390c4cf871d0ebe3922137c3f101b609147238e49251e0b8cb10922b1761092e1f8839901b60784002806305220c9c11e8e3f1c8e0cb471e8e490322085472194552c42483491583831e82001c16f962f00d9085614a963e80bb03ec0318085253e39047288e4d1cae1a6c72c8291064e08f471f805d05723b0c8c2405d9cae1a6c72c8e510d4235ac38d8291064e08f471f82011c862c3472a83f10732036c0f080630792392c19d898f00ba51b42aa92392c8d080614a959081f739340f08e571ad603241f680fb0e320854125832925020b1c72c8e510d0e0804720839d20360b042eb826f1c9e103472a8b0d1c860d442f186d284df0e6406d9293241a1fe4212420187da0a44193823d1c7e09847218b0d03ba0802125c21507da07841258e4128ce38f406b84171ca217a472c8415081e09bc72a8e4f241a01f4a498e488bd30a44193823d1c7e391c1308e43251e2c347b18f4e882f519c71e80d707da032406180bd00c604d495d8403252e396472a8e4f032601f4907920d293d0c9e06d929884df04d420791e51ca1092e10a82b90e3207841f680c91cae406c2e98e5904963944160826f1cc10b06a3d91c704f509be06b8e3b131e0f4c725424b8192395c1258e55161a390ca3d946b0443309c71e421583c2032472b933b058639643528e510732036c3438f9b07da001403182211c82085471f8e47065a38f472489ed032251ecb178e432a8e1d2cb10422187320fb41488e47065a38f472481911ec6393c2068e551e8a1c7c3fd881b0cb1085643e94ac81f7032472b8d6b01f608540648e5721b61a84132826f1c86) (q (ReplayFast.packedGroup 6 0x2c400282df017e3904100807b00fa00247218e4f03da085472593fb1c7e03ec728946301da38f47228149026103ee002807b1c8607b403e8e4f00ba02c49fd8e3f00120b7c0098e39083203ec72280ef026a1d1c3b79532826b017405b8134826304c48ee94d0842b0804004800105be004c71c819b00ba033410a8e4501da03a47288e3d073e0524a57806c842b080403d8e4300120b7c0098e390336017410a94631c7a052409896450eed085610a87dd1cae07b402e80b5296249dc10c4215873e1fd472b94b10ba63f2c72c420185be004c71c819b00ba033405a882b241e1d1c906821501f608047228e4b03c2090472b8e3f2aaa529410cce4d0b720e4210ac05d019a3944a3180ed1c7a482c7224201802638e40cd805d019a20ac3a380b7016202bc0028d6b083203ec72280ef1c8e0bac17881091c7e04d6a5e965b1c9904260f2944881f70174074822081930324415920f23ea1d1c9158003001e4dec036822b1c960e642dc91251c99032602e80ed1ca2004c71c80cd00f6002472181311176454c725874d26f502fe00982131dad004e02e80cd000a018c00980ed01d2394471e80bf0fba03ec064962f02a638ec7298e41092239247268191051e0e6474140fb80ba489c00940c981f6390406482df017e1f1402e801301d238f47248191117903ee9da80c98026017407d8e411a5e1bdc06440fb80ba004c0748e3d01f6393424e8e55032603b472883f30922394c2a483a3137a02fc0668b7b187625c410c882a81f702fc3ee805d002603a471e80ed1ca20334002839907e23d4c4f983871cb2393c2dc8e572af2390c1448763032635ba064c0bf0fba017400980ed1ca202d46b58d2f0b72551424c8e4d244e518205fc05d002635ac05f8e411a5e1bdc0648e53090e46dc92080bf2c39032602e8013017e390469786f70e8e03a471e80ed1ca2033405880af000a35ac1d18153109a4dec71f8e4b238e079417a9448817f20343fa874700ba004c0748e3d01da394406680bf047a395c71f8e470192394c1d181530a9242549bd84c3006a392c22d88bb0b5e390c96482891c9a0fc494787628193017400980e91c7a03b472880cd092212347268e5507320fc42a38422817f017400980e91c7a03b472880cd017e394c248848d1c9a39541f88193110203ea05fc3a302a601ca009c0131c9a12447298e4502123904141823f00ba033409a83a31ca2518c0648e3d017e1e340a985b90f3104d60098e4d093a39542488e531c8a0424720805d019a1dd43c587f9019239441f98543084503260098e4d093a39542488e5300ba03340758e3d02a6064c2a281b8802739140848e41050608fc09a87470fba47a40648201046e089c0098384840304d43a387dd019239140848e410506017411f91e9000a394407783f10702004c11282df25bd032609a87471c8a0424720828307320e6c7288e53046e12340648e54826b001403181411c8a0424720823f00ba033405880af000a35ac16f86fb026a395424b848d1ca60e6c426806f1c7e00f410081eb2892392a09ac283047e01741fe80fb032638f4a318399057e5964003935b0f3903ee02e80cd275208dc728839901f504260028063276a050207dcba900020afa064c3fd0fba0174066838707120e6400694631cb620aa02ece4900ba03ec1148e4c80bb04d4728810900ba03247208283047e03640028063042a392c01e839f03c24a2c3a3800b23d2089416f82c0842b03ec7268343042a390c04181351ca203ec726805b00ba018c116838f0196392414e851c845b01740648e410506036407d8e4d0816393c11f84111caa52543d781351ca2104ca1d8e58842b04d4728810901f6393402e80c91c820a0c11f80d900f6077474394a7241e16e43d5874b03c2392c1a189c72aae393c7b68e5883c300f41cf944c826b04d407d8e4d045a0854727807d03c208e472441e180ba0324720828301b20854727807d02121da43f98e59274e1ebc07d8e4d080a08fc2dc838f0672078211cc10900ba03247208283047e0364002806323ee0b7c125422d9c9208a60cd819f24e1085607d8e4d138e16e472b8e4901f63934084805d01b20324720828322ca38e424c834b080a35ac8a88201800a018c0a082ed1c8d042602e80c91c820a0c06c823f04020424108c5cf1c9104261008e3907da03ec726805b00ba018cb278e59042239541f983f91ca2393c8ff89c70212199c96a8e3c842303ec2448e4c840303ec726849d1caa0fcc20082151ca103ee1168211040203ec72442018402394402e80d901923904141823f046e04d472c8cc9072a392c1149450846f170410a422d87ee393c1008e51045a0e54944422d8402394402e80c91c820a0c11f80d91e36085609a8e58842301740648e41050603641088e5907fe597a108c201026a3942100c37b00ba03247208283047e036403192bf0d3a0e641f88e590402390c041829d0196015c71c8651111e2ea2100ce49019239040ee807b07e20e6402e8283047e03645d483f1073201740648e41050608fc07d82250f3a47a43a3894d000e4d6a07dc19b04dd032602e80d901f609fc14f829b1cb2390c72482011ca20fd434480c91c9a0e641088e3f109e08542dc86590caa1c7c3058e551d52393a10ac05d01b203ec13f829f1cb20a6c72182011ca2) (ReplayFast.packedGroup 6 0x25e622589789acf57545074d65851e0a2c8154d3fa4d64622469c18d11a52146312885085370b4c14d4d178db2345a697c18f1bc133ae03d959899930fd47e541f58b2a07d20dfc595037d32de1fb93188e6b03b439a4c2787e24dfa608c2632509227e283889e876313e41d84bbf8c6a4d625d4c58920692dee06794b896bf0ae49864b0d806e55824cfc40f133d27b602c8f24937b18dc7c849bb89f64fc21a8c16d06a1263e316933c92fb1bcc9a949718c5655ba492c0771cc9242e2259580920f01fcae349019a92426a420c1e71081051e079814691ff0d2c8724783832e1e0a1dac4fd076914e629c8fc491ef013c8d248d381a206d245ec1952a6922ee276914a911f0a7430f93c69103067c38f94da90fb37641cd901690f749248544863823a046c2c548598a96136420c83a71b59215e845870490ab0a8420c869290a718dcadb4851ac0e0052275c6d10d921cb4275831686b318f418983592485213e2fb8f0c8ccb1994aa4484d8c6e0ae42f68f9090371bac76e957725f6203e14f8ef48aa3232c9ec84190aa120361ab869e8ff708bc0fb47f38c8a429483b42fd85fa1fc68f383168fcb18f4adb47c5a8e21c023d8c50523191eb620a86808f5716049be479d8c7624823ccc5052bdd1e46a3783368f0b15d4a9147779ffe13c23bac5031cc51dae10e9046875f024c1d747698be63c3220dc41b1d311d7e1bc804d22811cfe39f8d5f0c9a359239fc6430c8a356a39ecd631ad219046b34735881247aa069c23b01a6457a394c6f7094d1c96919814082bf14d40af47098c861c24a8c46278c4e188414e86828d47216434546a1ab861aba34fc50708f11a7623b85548d2f0144b0641d381d2074a33bc4a701fa2472331c5f70cc5199e5e28215860a0b3c10a46638c6616ca32ccfbd02923d7a328c1f91e75189631791188b93172439644678c5a119a30dc5330e59185e229941c8bdb0824106863724d917a60c781b48bc71a5c38d40fb8b0604c431c84671eae079c025826701f5177ead192ce8baf1bc429685cf8cee1ca22e4c33306624a44395455580a249441bc452581aa00dc81892928a3b0fac27e83bf07c513a63219192882f197caa443c58de21cb21d4c24126dd0e7607a876a87270fe4a2f4391809e012c0c343858eca0c521c1c0ff02d50d4607f81a102d50cae32f93728653144484c43278c4e0f3413d431d8a4a057a17bc62f29510bd6318825704f50bceac3871a85e320bc3dc951d0b350bae1758fb9204e151c81042eb85d608f47e3854720d50bae11e90628583197c395429baa964fcc08294b1060509be32e890c849718dc15c86ae8493198c991424786e61c9211cc6b308c908de31e827c845b21ecad8422b805e007c08f4229822a2c42113d5d719d50896042840d290908867bf814d02a23a8a10cc2b90661085636a86ef1e1a46a47ed82fd06620e74608410980b20422108c44b2b49080631d85b483df51ec492414b86ae0e9c51741358c62095c313413187724cfa07dc09b016a039c8bb825e819318bc31e8014817f18f45df40ab87e6067c415406587e6035426b81590f0a47b43f987590752001c045406381be4d3a02ec5610d06103c313400f80fe003a009c68f1e09003e04a925c80170ecc004c62f271900160029491001238f400280ab00ba02bc0318e49050a58ec7228e51184e002a004c00500ba03a472282851c910016009805d019a00140648e4d001e0024a3183f301f6395472084890421003e09a8e45047e003c7204009800a04d402e80ef00ca393c71e80c91c9a004c71c80091c8202fc3a3876f23d2271c2dc962710bd01960098e3907f60fe403240bf9c7a002472080131c72052409a805d01de3914098800501923934066806b017e000c72591270b723d94a9d40098262017405a92ed002638e40a481351c8a017406694d10e8e48bc0a580091c85052e098800501923934b2687a2801f04d47228005001e214209ac0050192393402e80b500c603b4ab5814b1ca104c600280c91c9a0b7c0988e41026a0fd40a5c3ef1cb2393c1a5814a826b004c71c805d1ca2518c0768e3d10ae3912098c2df0152004c71c805d019a003c71f80fb1ca2518c0768e3d1c8a0524a6887470ede04da07dc0c91c9a0fcc1fa8e551cb2178417b40c9802638e402e83f107fe0ff4728946300cb39640328e54801f079402e80b50466395caaa85d32c623932004c1db048d00160098e3900ba033405b8e490336001472280ed01d2394471e81490012390417195cd1cae032471f4009800a39140048e490017471c71f803b00ba004c71c80e91c7a05240768e5103360334920947b03de390cb10874b29dd00160048005048208fc0988e3f03ca3902002c05d019a004c71c8e490336002c907922b0ee6001472082e30402003ca9940058012001401d8e3f03ca017405a8230800b00240098e391c92066c02e80cd001620ac3a380bf1c9602d4002806323de58bc71e8ef5026a38fa05fc03d01f5002e0048e49002638e402e80b50162001403d807d0002002c7218e4f017e38fc0f393fb1c9604c407d874723d2080477a8e4084030b8c112413180ba02d411f82311c8103ee02e80cd000a018c0f0806b28c6234a05fc009002638e47248241017e390417188f6817f5904004c0131c7239240cd805d019a))) (q (ReplayFast.packedGroup 6 0x91441cc82d1072464a7e5c5750dbe4b145504fc78de226aa7e2c85515f53ee631793629f4f0d5ca3c4f9d998a349c659424790aa2b82086c10d048e00ca540c0b5226122960ae8f1e90ab032428486d92c0e22845ee45cf89ae390a29dc6f30a76173a2eac8551e7903262ea80c915e9175645285d524d62a049a680c915f6237c18286a195f212bc3508f9b859a2b3a350c7bf154103269a680c911491756452926b0baa46f47cd86f312fa0caca0493732b46177c4818533066a03ac2ff926b0d42092c38a8f9923b13e6e93589f11f270af42ef49f1a4d645a42ef45d5a69a1a3c452934d099e032437994092b4614cc29d926b25c6032c4d58603061a38c4167954b23ce05ac78e830322b6175414d44eb89d63e4c27840c990a2032436286bf062a0b24396872b1caa070c8b480ed012227c42aa82a89f333c740b582d72305296e9778a5a80c3148c0304e83802a2ada00bc0171d05395600b8e5480cf005c03349ab802e26aa63bc01718ed378600b8de091ef005c47b4a81802e2a02431c01710c5172600b85c88d43005c3504359802e0d62112c0170449162e00b858a9147005c4514f91802e461a124c0170491177e00b85de801f005c0074f7f802e5122051c0170145112600b84488a43005c2904d2b802e34aa7bdc01727ed3bf600b8efc9eeb005c8624f73802e52da7b7c01725d53d2e00b93569e8b005ca794f1f802e4d2a78ac0171ff13c3600b92ce9deb005c9484ecf802e4e02765c01724b9302600b90009783005c5e04047802e011a603c01718112d0600b9242946b005c9394987802e429a4bfc0171e2925ee00b92a492ef005ca434973802e4a8a4b3c0172749071600b81c49287005c95c4929802e4aea481c017230923f600b91428197005c0654033802e00ca228c01708a123a641d9522919f211441d48a5989e2b8446788a511c71b5442848cf98aa229457086d50a0a2282452cae1269a4ef40648c5d18a6314421f89031789228689b862503e9218631783b909fa48848bb4187802e02649f78f3d145e3fe40c347ad83fe3faa1d7c01729ae10cc31a852f25461aac32f83af259d1dae04c8a2f030e0e9c86147118a16506236dc63d013209ea364c7412b721a32294c8e910490bce2d286d284431b4c0e5c01725c904661b98478818713e42b540c18cda2432058c4fd25e5018639686bf0d9242cc0b4816709f213c436d82f280bf238c79491aa80b717f4add4059834205b40e5405786d61a7a011c257168204d2010c0e91f4d005e03088fd114a017c11084cb28ca018400b80211e3e0494997852900b6015c94380230daa030405880590186259c4bb811522063e6476787ad2676218448840c38232088402f94f10b72030a08cc8a5002e564c11080211e3e049402f84cb00ae3d14a7c89291e95030e030959304420c14ac1405f8442017c28680232b26016401080170232030c3b58f0d0e22018460388a51e3e48244b989671ff604940ff8115065a2284766476b9d96030c11080230042005c0308c0712e607fc78f812512ce229408a8ed08187088402f850d0186030402c8057146a233c2fb8ecb00c225fc60389771f1a0be44c38683128625ec3b54ecb8442017c286870d28c9233e110805f0a1a008c06080b100b2301c9048ffb0cc656a4161402380c2008c28588ce9d93533c4f44eaf86760d8a430d593018202c428290d913c23dbc38d44efa80a1a2a110c22109de218475795930042005c18681251dea071c7644221914a218475780570042005c2a084cf061a0494110486190c218f4adb8ec89d5f1becac5494ba1ba0822450c05b00b23b2c75785eb1141008e00b80231296081a7b7c27105853db64ef80149dc318c43114ecf80b23b3c11e82411dc13d966c0871a9297005c011938f12953b3e02c8ecd047e3b3a7a9cee1047a3b3a7a7c2a127c53d1e1ca8fe49e8b0164a7c8eec9e831b5c9f04f3389f6508277dcf751df53a860a8814d1d413cb631d95b69e4b026411b4f1b813e01b278cc477170d3bd602b8ebf114925ee02d80590c7e191432189771e6625ea76ec6e10f893b5e2ba94229d87190434545298a5251922ccc5750b31246e0e1891a9d530144a1f4ea38c624ff4a1249aba4d61722097c9ab025e43ba2f2c6cf0d961b442f593b90bc93a1ea588ec08bbf177c9b94e778c1641ea033c0811fad003673b800d00cd04e62a381389d07114423f4c77a10231da73cc64117550d9e230804506cd39c62588b8888530fd434484289397272c87885b48473200c11c4e658dbe4b32731d3dd156d3986025820c9cb70a847ce443988721aaa126c1dd051209322c8c6310b2209543114e59829a3d1c0994e5784ae492a72ac0831e3104e61f780df02724bd2729c3991cf1394605980c70875393e8bb941f283939368d793bb266135be6b7913e9c970cd455b4e4988a61292723d0c1256e4112114c229141934261fa8d089c8b00e406b814f00d51cfe076843a8e7b1cfc39e4e43996e4a9c4f94e4184ae262a0efc3e703be0f8271fd5a50d9a4df20fbc2550b2207da108c4c9042138f67f08fc0895f12cc25789fe9c77022490091f29c7312c48ce4df38cda4e326f0cc09006616447aa4dd9a1d22c526ccc02f003e049a6b7cd45250d35b602985af2591146e03c84d707f2146a6b5c0cf298d) (q (ReplayFast.packedGroup 6 0x3b0a16dc6e10dfe21bc42288030f72293457482cd022a0b7416d81f918f60d5c35b8732991b45c46464a97a1da15dc6b88a96a2635354a8c8d7183f20d5c3994165804e0592450c5811ae1197e31a865e830f1bf40c345238a1622821d7c523075d10a607084288fe71b8c3f9510781be441a4bfc89f12fd39c62388e70a04313fca194cc780b6331a44fc585204111d6227889e82f705ec23a812281a70a0c0694ecfa4d63b3a33dc02f0cf504b635e812c9a130a1c684512f818a4b8a40dc5f310350ea601d83a8873b05441ce512d81ba588a031c19300c54486147916480cb066403251078326566a87ec0eb23f9078e14581e2a1df49ac9f34c458c5a3112290d26b0a4143969358f4a8e671b6c3998a2e9933546c3598c98a1b7436c25c84b5148d436e52484c1189d11962328ad0a18b48f43648874a18712d42608a70a13300bc1c590988cf312ec2608678a17f56741e249db838e14144ed90d88ed70d5c3b5453b8dee14ec85dc111089142e6794831893c7278c9e089cc927724ec36950b389fa18f41f580970a4142b63218d5089eb059c85484f50da25672854c16709ed0596017801b1e9628d412781650195429e01284f48bcb1b142f24ec582d251ca533cec514cd426e017909988aa2472440c4011101422e25c8b0893e30ae44f850818dae581a83dc30d135521968be86130a1a2192835c0151571418e31e93629f3306a47cc505b8a0218dc9b042db85b6416a81acc95156d409e0e38014a0430db4b054f4fa9623d3a80dcf1f2519405e025804f031140060198f7b21013b7622b8edc9ff319acaa44fe7859e45c27efc01515853f6e381886f10061ee48ed82dc9ce3040c5c34b999ce22e627e9c0c501660b0a7a7cf4f04653f2631c85b29f8b3b7408f4fa7862248ca7c5c6d70b062fc27a7c29704ed3b7637d91809cc30ddc7bd48178d9e205a72dcf05029e3f4a40bc8170b6535c62c28d6e99a30a5ca9c4ccb886e10bc06541d1816e031c0e84cb98a7e48dc20386a694cf29f42588a66994725cc357415f88a6057a644c0b3016e14fa116c2cf002a08b262dc2cf045b552c9f991e70459300636c84511a552dfe38a86ae88f71424366886308f526ee13b8e6104f1260631a8d70920b1b74288917291471b3424c90be90cb0e9c4dd4861aa2a1054aa442fd859e0bf23f8c7f106051ad611790be89df10542244469980e31da18dc0bf19123cf20dfc4551145061e277831b030e11a45f18861157200540df84ad0d69218602d81871f8a13bc18d88611572142436c92f290c32ae443b882910de24145ed8c0117ae21944309436920b136c432c6dd14562f5c9778bd890c30d5c43046b5838e141436e857108323d3c91d44ef89de2c040c3831b00b63f1443a84ef0d6a18f43648afe8d6b0c6c277805b030e3f1443a87410d6a2bf412b8631121a4c9c31f866f0ce24ca434683b705420c541ac83188d6b21d43a0886f105e19144eb8e5b0d1913be0c3831b0dba219427785090db21c6c31885f999a215dc9628b7e89df11a40c3831b10ca17e427786dd061a112c4828b7d03fe51e435a8357021e36aa482c643223917e643285090db2061c02d85f9275e24142b0830d2181219602d81871f8a21bc18d846910ca26046518c5b095a32e43cc852b0a4e3c7c91d4c5b99462114417943706ae28bc31e8099074e316c66584ef19a253549d681f92159316e79d8fc903f20bd4668486580b6061c7e288750e8221bc18d846910ca1a3c23481870636016c7e2886f10ea1d044328603099e2f9e18690bc89df4c9c27748658dba534c28281c7280648ec150868d27c6191420c8571095a2f9c277886519412f9e64f88659f1650da303c68b050a03849c444ef8c62095c486851709dd0c6e0c3846900b63f1461e8cc310da442c43a874115f62f7418d8cc10c8650e4346850d054248ec659957d1e5632a218dc9750c62095c28b831b197e165e48684ef8cde19c430380ca863721b488588750e8241dc883850d08320c6c7818fa71951061e02d8cc718863f14437882f0dc22c142778ccf1fce2f9c35a911728f25354087857306ae33549c586710a16061a277c5751d6a2e0a234cae108d231547f78c290dc2316c4a98bc50b2e0c8418f84ef10ca3162277d23d10ea1d04437882f0c8622bc8a484ef1db9219631895b688d331547f78c2908d2058c91e886f108a2f142948319074e091412b93ad18b1165e91e886d221644347ef88b70c7e315c4868c5888d31b8491e886f10263144627843f059a11a44328bc506ae165c7ed86b49fdf016c62f4feb835a4f624bcc4c712f13f9e0ff8b829fcb026428581849f4f14446594e4f83f23e9a364c6430d9121868bb8e4f10c21b3420482f69fb7043c3b5c50b0ed53f16380923d0dc2310a7b6c66f0ce2032a541c66f2aa2102c9c648d1859e567242ac2cf0c6e214c18a831712a252c48f38302869b0d348a840c98dea545406495488cbf0af48cb40c995064fca02dc05b1a2a0322296c8530db214247b643af8a5a0eba123c65f0d4d016e0648fc5048e0b7c37486d9232a1324439844b00b6174485d82d71239091e1238fc510aa23427ebc4c92351234637488d1159e0c142e44fcba12e1caa7e2c8551f8a2c0c1238ab91f962bf437880c113561cac57f863f0aee0c3455093f31d6a) (ReplayFast.packedGroup 6 0x2e8a646cc91191a325a743c3111d0d22a631f88a89afb55246be8fcaa28358142338f8b06dd3a1e37a8e8727e544fe2359253022a280a7f3c86f108a2bb45798fe715d5447636691431b550be69f9954b29620be242ec645168d0dbe1bb836f10b943fe90393f285f3479c17c4fc58a02131c2b847fb85a21fea08cc44b279204641158fc4a1f314cca8a45c98dea172287bc41f1209248631689208ecb10243b250eb861a4472871c33522b23e244b350e193f212e455d50df957212ec55f461b8de6186a861c3b902690c9e12b83268a5f14bc06550ad8352032a855c6f71ee942861dc82f70c4e342c20481de8d5b0e144b986aca117430c65384b914c542169038314a10712d492948f3817202bc05d80bd2a4e23ca21cc439019541be05780bb058e585a479cffb11e509368e8921904991cbe20484070e5d4186132923aa0bb0ecc06548399072535233ac36d03e119ce33a8673019523a67f684bf21151e460d68790919f5414467952485b715dc9eb88e8802f0b6c00b505997920cd2828c0472281413e66586aea0970dd42da4fcfa6821cb27e6c4cf0d1e3aaa15fc03b057d0a2e14582892095188e12486228b2700ac1bc91be86930d242c94f9d882a189a53ecf9d098229f27b5c3171e1e0e0a7a3cf6b073e3d1a787c0c521091e963d2868c9b333ca418b431d863a032a27bc47709ed349e5498a950c862a6227bcd991ae111666938fcc877b058c27f8459077a13da682cd0521d63c3a162c4cf0589342e05a80b70d0534166878d051a15349e1ca8fce94fb2a346938a7c8c53102c3145049876e4cfa819c6412159408e3468cf89e67312c3804f038c6616d2293c5271e0530be6178f329ecf180c7b342ad855a53ea7b3c4cf0d1e42f2782cf67094917961c585e48b171bdc2c585ee98673c146194c2f985e0de2616d0f7185a41d280ac52b0a4e240a807c5cb1c41402e37b91610ced400e71085ea9fef087450441bfa00a06fc0194f85938e555c7904f339e660e841d190de97eb24dc5fa84b714753d9e06391e0973700bc1bc4a1b9736288c25d8a1a9737130425e8b9a9e67438c1cf90f883df19740f7957a949f4f3c3014947928e293a796d041029a3d7a54bd5d1152d39feb1e928b019e39fa782c3a30742413a77dd03b073240fa02ec05d0c4539de15a90849c9b393411e823f2005393681982411fed35c6028837898fb31f411f8efa98fb3bb40a28f6698eb159495e406b850601aa619d051073e4182618c5af28d10ab611f906f1cee420a035c0d9047e0ab493e806a985f0d0c1624c2d8c1643fa615c643151d2f3e828839520b92f2605a80c503992ece13094108e7f101439f4b75aa0e53524a3c94716e91a8e32186a290f721ec92492f0952f2a5c8504b75a04633623c9c6410f252dce04283e296cf0a6433f4a97872a42aa527d00b19a921767bd8c071ea90efe7d18700802f2174b0c83710a0e18e48248d430096005cb01809b016e039c1df917a88f711ec6414a4b9e4a540c79e80bf03ce020c02983451d9528fe42e83712c06081400b476ba33a494c087876a8cfb18d433e8951810601fc13d467d8c6a1bcc4be95a303fa25ccaf180ca876b15dc8078d7129a90dfe2be864d2a450d6e31d895085b70dc479942af8f6a0aba0f8c639133104b60f88a4f025a130462c81f185b607c451f42db825a07c42608c2883e30b6c0f88a2885b704b42608bc503e30b6c0f889fc85b704b42608ae103e304b486d81f10dc204b41ad8f2d149a0b6c807435b949612ec52341f1825a436c1ad812d097e130436c81f10c7615ec62941f18db207c4370909f18f90d6e09684c116d907c633e8186825b04b4619812d149e07c40968aec83e304b40f88bce847318e41b683b483e304b40f88c850c761b5c3708f2d18d24bbcac68c7483e304b45ba86e10dfe21bc40187b9105e3ad40ff93010d6e27a41ab8c7b021e0dfc634412d83e228fc09681f1176504b609681f1159904b60f88a9706b630bc31d870510de200c37e8f2d1856045411c8fdb08d607e41ab8c31025a4bea54bc1f106b630bc8708c2b0e0a04544378239236a50b4616435b96ce15dc0ff835a83e32a5c0f889fc952f07c454f806915c113e62c08d1683e313e40f88a2889f32a5c27c81f10dc22f1c97784db179107c60f886d70c7615ec54bc1f121023a0a010cf2500421b6a27cc4f90d2207c227cc1f11e5a3a0a16dc35712f107c67c281f10dc21bfc437882f05b613e4034818689f3452452642db8dc21bfc437882f1c9a211454b8b7283e3416416d81f1156d08d68a5802483e307c437086ff10de200c31986d72a5e2b8c80a95bf233a13e457241f1956e07c40fc86e10dfe21bc3dc89e9046a09d680a8ae2846b1b8437f886f0f7227a4087942e83e318cc37086ff10ea20fc37e830f13ca345409184cf1e0a25ac54f857d043a548c820863f046a1e8c74a81f104ea08041eb86aaa0b30b6c82c913ea287047408d8f7aa27f0b6c898c6d710a143b61c585fe935b133c85e42db8dc21bfc437882f05b626b27c2c6e10dfe21bc41789ad95d226b4a6a42db8dc21bfc437882f1c9a3e1416d885318c93e1637086ff10de20bc72688450aee44c2726cbcd1926535261acf852c0d17562ea8f24986330c461a91af0c82393443a82450e82540413b4ec3883e)))) (q (q (ReplayFast.packedGroup 6 0x2406317941d07723d9a218c0ed019610c416147d59eda514a3c7c7d51d5d1976041807f04f10b46362960683ef18f4ad18ff912fa332c65141ed8b1e0b440f681f68b271b142bd430f8032164a010c0c5018e1a12007c8c3025a076c2858021001e026472b815b2b7d003e0ed88c3001e3eb4291400f83b61bf44618021001e10cc285852d061e458432e41ef8b1207ba32ec433261634546cb400f918604b431781db0dfa16540078309041215ec3628e151b320c546cd947b1baa37c4171831b977a2d3a007c8c30dfa076c09680210c5e165418489170bfe19743c7800f22c23c2c18d400f92e20ecc32e878f2af609748ae947b24d6142c275800f1d96133c8148ea900a20954794890101d2019a48bc6fd11860c240ed812d24d613ac49b89ac89d718bc78584eb0c5e0dac1db8dac863749ac275425586f235c46a34021918604b431781db0a161bf42ca8255063602648378021122e180c7d6856527de061480b80ff039638f45914917804218bc79e80bf076e54bc63c431b9ed224dc18d469d8132142c9f78c2f03090c6e46181db122e30d40ed88c3025a245c01082550c5e165434e85671f720c6a34ec0990a16423c36c93670d39245e12a88c30dfa0c3c49784c70dfa165448b492f8dfa230c1878255025a16540c38603125e1c1443788030b2a082480683cb20922f1a7cecf6d00151a7628583eb0d3a4e0a7b3cf9d0c410c2e1db803284ab230c096862f03b61bf42ca830b2b6e3d9a010c0990c5e142c01086db1e4a4fbc0c2825104aa3f0407f82c729ca54dc1f54fff9fb604545144b2f8c5e142c7ff8b2ea297133c3478df8a13f142c31793eb1355424631783b3081236b2828c3d50af5230e4618f698db2148c0ed4f138a1618f4a6093eb226e37ce36284ef8592044439684ef0e5530be07f8b86959b133c61748c391862b3437e8595061a08647b34d43942223da452c8a51cad2ed69288b871a852c8ea818f2503ce4e6a461c8c3159a00540ed48c38dfa2b3459188c2965f0ee44124b238c5e076c37e917f262e2c8c0de81c3061a0924afd8c969647142c4ef86c522b60c5c15e815d0c5e45fc98b82492bf63e42577d1891c352b9e339937295bf0c346fe4acd83b61bf40894a1180624242461c59522951946339939c89d713ac765453784e6423a0edc1db025a14dc55b80c11186194457548c384ae0bd4459c0970a73113c872453783b604b429b853915e61b8438088750e822adc5778257089e22cc34682a127a20d6418c48b3956e18fc322890d15d514e60ed8acc8a6f076c0968537230e22cc0ed85390a6e04b41378af303b6312c380886d221604b4572918115cd22ce0ed812d21c214da29cc1db025a14dc2818257013a56fa29bc1db156d13ae12e90e483b7076c10fc6fd2305076e10f81db15be15dc37085952202445a10fc21f0c7a4d8c10f84eb03b614dc5a3853916522c3c56c8b4309621b84382887510da1d044598b3b0aea070421f861b163922ce1e286f10a1a1cac461863f035a3c4c346453983b62d1c8de8b3b1e7607e433e453783b64d345a344eba30e076c27590e115be1b84380886f10062c545918b2f282a2842275c63d0a061c6c1f0c6c527a1087e10f8fb91589087e0ed88b3043e2b2c562862f15762afc258870510ae21bc1ab880310260f8455e843f1c7249bcaf883a71be62b0a1f0d26b09fa14e427591771eae02c429b80e70d8a1afc08880ca843f076c565926b158a140c97986bf0d8a18bc18b831502221cb439581a91ed2187c02381c920a20f8410f833491672b140ed832b1595076e459923d10de20bca6a81f903b621d431e86c9176a427c31e82b916be26f49e1824f012618fc46593b7085e0f6498586c527b2437e0338316a107093c06548b3976a076c45986dd0b2a418c0c38b0f1f7e07fc55648b3976a48f443788b31652345458784b12a1e2bfa459c1db176a48f443788030a0610cc88988cb0c7e18742868025203a34545df84f1095a2c3c1ab92531639076e8c6923d10da442c43a874110de211441786dd210615dca6a8ac70c8622bca4e88b72afe1a2c070819f03b60fcc4595083958a2ed686f8bb5210618bc9b19196a34b0c3410c5197a47a21b4885886f1006465c8c08b0920922be28cbcb1715ee2c1c25d950ea1bf2ed48418abd231a437a454d57d1152542286fcac70b2a061c86f90f7157d46362ca8d15231943861dc8022a10718bc9b1850325e61b149e890e0976b02c436186c105ef0bdca0e863f176941261ae90829a5716246954edd8b7217fa729c02f1db91fee11f8e528b1f16343fd444f8b1e412202bc44f00ad043623a810ca03702bc80d451b8332146a440c2931101465606f959681930324aa54e5387e2394a1acc08106b146368708ac0a3130e547074cd199a20c0a88ace5527e5438e43095152a921bd49ee960f27e60b3caa588d1049e3c7478f90e3212e09f438a911521f21fc28c3c257122223728c2c6fd0bfd460e379907a8763155c17a807f11490c76a6983b10639427e36e8aaf213e2d0a830d5b720c24fca452c25700460c649ce840f1149338eabe8ce312094606abe91658c7e4e72432c24510c9438691e886f21c22aeca878ab8a2c31bf4605515b861a0cc28a5c30d1ecd450e6e6823d1bbd0eee1dd8024992f240c1984c9183fe) (q (ReplayFast.packedGroup 6 0x51744cb86110e2e05c439c816b18ea02dc87c83851195184686e85fe8a6f09f407188b50e723d92273c1f903fe306c6a793d9137a4f4c071873888db55fc30893d51ac509b691d826d0572306a136cc1b2476071c282818504da09c4a138ba71a9e17ec0ff8dcd0af510e606b91e28787290c5458a8926122a3a1ddc53704110e2ea95800f1acd0d4e25084a308ae4b7a14fc5d3053e5292192c8df15e9017e27e805e85f3251c39042f788da0de212dc6df1dae346a124c0b10029004e26780128147028c20a856c8163552c9f9825b059e4ce49ee80550d0e18ac20b82250162187c12482f706a60c9415e890300ce069c68a87430246082416f83bb05f23ecc1c589f88777373c7dd8f5d1dbe1c6c43383cf1ce50c963558f1506690be630282df064a0be21a9d3392b3a1e6c4818438864b0a4c20095410e3e195a17cc2930c0a0b7c6e5871b09ce479c7ad819b06461f3c3e882f907ea0f0c80f42f985260b3c32a85b91f823a9217bc3b3016109269f980b100aa096c16793392a9605741d98f910386032a058c055059e4ce4aa580b102ba0bdc3308249120645a217bc055016218ac8bf862081630b3c02a89711f82552c17b86c10d8e0c0c05891e685ef4fcc16780550c56096c99c954b0c42198417b81671206032c19a80eb12ce1eca17bc05512e2552c1678fc123ce3a92112c0550c564f74aa586d70b06437464a82250c42311434d8335034213f45f8816a844b01549f9861f2a96197c167933905ee06a402a90dd27ba0d4c9f9861f044a18ac1e483c30d7a3e143558d1502460f0c1e4954b09ce479c10a832d0eea133c7e6887d13fd0bde2c18622844b015486e858327e6096c12e82cf26724f74aa5833106660af40d081710492325ca40822507760be202ad0731e82015483993dd042a17ec10482f71b9a4bca17bd3dd0412085402a85fb20e64bcc49482cf00aa3f0416f86bf1c0e377c181828f05ee1f2491591432bb10bde70386c10d8618bc9f9825b2a960b7c1918325033e064438e82f71c6a36ec8f38f6703860892494c05527ba08548d786d70bf60f9e10481c91b990e0e7658cc283ab1bec7604055a0e64fcc12d82cf26724f74aa58055235e1c549c690010cde3db40ea919f0669075660880ed07cd01569f9825b059e4ce49ee954b00aa40047ce80ca83933e3c60a4055a7e656bc30c892920e6096c9ee80b701664fcc4cf82cf2672552c38d86d90dae082402a816b070614fc0e4804717360cd460881d480ab05848b481c3182203b40c48125170e01521c1c6d704121b640598383236a373c6e58dc31b021c7c6ec51b58dae1d0a494c3b912521b0c8d7d07325e524a6aa581670df20b3c2c4907327e6096c99c84f10da61c549c6959f233e0cd4608892907cd467e38a8f6f12ce0f9a839c71701621c5c312954b27ba400438b82cf267205ac884801b005e34ac37d829aa0033f4c83946758dfa19d22f2c02b0bca06fa66bc6912a964fccad681611d96330c12e825300292c0636b90008bf32c0466b919f0bf13b2e1ba84672729330e31c8f7b27663b2a2fcc5f9030d2c06580919f198646ae36a8522a34314149b5851f1dee15a2061c4cb01850c9e31d8583064e119a8cfd0b51601465e37495130e5a1b5431d829d19b3122440d429da32e18ec395872d17c62d9c05a829d066a09e4957912897c7465c7e545c9860a17222fcc5f927ba2f8a2fcc05b19b21b742fc8cc2a32f42d48c35009825a4024732518d8c56095c15c89bb05aa4f428c4c6b91d69451610282030065334636386cf19a2451220dc6330bee106a11dc283047657627a8c6d30b4e3a42769c0fd068e23da0ecd0bf23ad034e0ec80d30476579a649cc9317990e2e76981431ea10dae461812c86ab0dac1c58354a30701fcae24c7f8db231fc6955181aaae4d5435350c3914a461a850c4fd0c5e430c85045398b06095c7f985388b8f15d42e340c38a3e030a24dc49b092a07aa222d11d088a22728bbc26104114586437886d1026442c454515b96b2517288ec3ef22d53f0e01e806d2bb6035c7e14ef787864fa2755c1511dee053474f4de39bc63aaa879d47b1ff53fde7fb89fa858f074c06282c69737006c5cd42c781d20b1a787d553232122e678788b8a0ef3c041ca8efea0df1024341486986e255ca19bc869066d417681d83fd208540a61148dd90c8a25aa80bc55f0399163e129858e9f8352c418a44698dae0db41ba85a508d125fe85b8033040a25fa7dcc63b040a0ddc4cc41ed840607b27b4c63b0b0e080c2da44518d9a3f8c2284f0b8a2246848ce4ea989fa4f3a71ece3d13a5398634692a1266138f68cf919c9b5b1b54b0345bd82463cdc87990671bb216f44b54d97877231126bec0151595351e2c1805c90b30d5c42c4ca380a600ca61ac64522e930be730911c978316c42d9805318ed2ef6663851119511c2666590288c1f0db41ba8c0685fb19146aa42f985f21be417e414b8e12052c3074b4f8c8620e2077c09301dd1e4642d87910aa518a60ff8b608bdf16247b680cb0c5217ba591c1ff142526b6326941b107124de4eb8645243e1084416882f051e442c42d90770d161a3428a940488eb08ac23a43b78b120e2c1db836b06a924be25b89d480af015c5e08373023a120248bc2cf27ba35f2311c6350c46092412d905d0c41) (ReplayFast.packedGroup 6 0x2dc05a848720560a047b191950b721a1c685867f2636016a243c04d207a0394023903f016a121c15f8267278e082c2d78c44857f2e4415f8ff0890f0cfc023903f07e603b487a406380c61d443fe848680c7011c81f83f301da03340318422890f03b4023903f07e6170a031c0e31f7a011c81f83f301da1fe43fa920d090e3a04031448781ca40b4140902b050e411c0238841207d07ae023903f20860fcc0f58487207a1fbc73a80e5205a0a1c14086a3208e40ac3fc874b1083024c1e6888f20722e440f047efa0861f46023903f0f930fcc791875d0ffa1a8a243c047207e0fcc07686a30ff21fdc3a587d90fda121c81680e501d239d47de803716f642543e44487850e0a0424347cf97f22c32243d045208e03b4023903f0e4e40e401e81e1067a48c41b28241107107ae023903f20860fcc0f58e7501c61a8c7de8047207e03b4066848702a61f2632c86b989224102351c0ed008e40fc2e1c0cd0845121e3fc87f50e96018c000806c83d701dc023903f20860fcc07680cd08461fd409dc0ab206d03b6023903f01da0e8c82040eda08a03b402380b702761744351413b81da011c81f80cd016e375409d904303d640e489283430b72403c2488f5f033a121c81680e91f7a19642a385c31dc601440578b40890f02bc2438e75009a2d02243c047207e411c3449043019a01dc440903683d7011c1cf903e82771224076cefb008f03346ea80ed01ce03ac8168e751f7a01dc01b81eb090e04ec0368d6b1fe21ae45fc8047207653f404688410eaa40ac1e08281207a0fdc9304047808e411c076902d01ce39d40f584871ad62fe434c8037019a01b43d28d4901d63ef435c813b1fe202dc05a8dd50f92174444590430922123c4e3867f0c020ce41a78f5f207a181426483f922b60eac7718ef90fdd1f263d2848920811e961d0839b20721ce6822872720751ae60c9818f0d72410c7af904107361c8a243c0eb1f7a121c0c890368e47127481d4493850a40da243c74d0f1a07ac0758fbd019a06ca0f5c047208e039c73a803700ee03ac7de80ed205a37540a98659029e410477180fd0922123424384932076417482181930e461ce40f5472381d63ef40a990410cb2053c771858b892203f41a5cf1929f907ae07680cd015e01bc5fc8b910d3223dc2fc8339054652ca023c0e71cea00dc07580cd03d60d2c820858b20861c8ca7e804700da1dd62468658808f1c8c81d83ff0b16410c076902d050e039c73a807701d63ef40668747008e20ac0c68fa48e470d2c820858b0e431224821458b81d63ef40c980e71cea1004076902d050e07ac9c29038869703340738e7501d63ef40f59039006e0e849a39094808f1d1c076902d01ce39d403b80eb1f7a1c8c07680e71cea03ac7de858b0e921d5405b80b3016a02bc6ea83ff07f640ec81e834b24fe13b40238ea71912271c8ab8ee3092a2ea42e58b5911ed162e390874883d703b481680e71cea00dc03b80eb1f7a07ac81d83ff0b1641041cd90950e731d1c391d12d206d1c863aa902d01123fc22c5c0eb1f7a162c35cc193031e410c2468f5e8b1707ac81d83ff01da40b4143863f01ce39d401b807701d63ef406680b31eee49843a587550b1647bc72286590cc23b8c09e8f188b17039c73a80eb1f7a03b481680af17f22e442d780530d7200bc2c584370bf91ae634b849b9d4e3b8a0f5c0ed205a0a1c0738e75006e01dc0758fbd019a02dc0578dd50686455c24d8489092212148218f5f0cb210040c991ef04462e4407881eb1945126e076902d050e039c73a803700ee03ac7de8dd52082054c35c849d1ebe126c1fd83c12079126e0c78343019a02bc8f78223172203c424d8ca28d7303ac7de904102a603b4816828701ce39d403b80cd20861514200819323c51a8e81f8efb073e449481c46619f7a19640a791e11dc506e63c380d90a9206e232fcd910e35052e2bb8099279610640a54657a7be240232acccb0f6519462b090c08c23058c7514537965e0052227cd9909550d660a288208537301c919426d991e306c136829b234909b61368b3e85c74f4412b939d0046244422786cb0632103c39684a906b109b660d826d049e0ac4a81426d9abe306c6668537018e057418b826d06321b2c69e8e5104ae107c33f872b1836057418c825705361e8c1368d3d062e1b446248d630e7a419486682e31f3e06aca0090fb0a22348a29bcc1b0c2214dc6ad86238c624f4412b86cf00b914de30885370c46358c6af8c1b13ba34f47b08d2309fe462c0b186d11236500429880ca8c470a6c08946119836277422480b70ca23f2c35f96068a6f357c60d829b189227741d380230a52356c69180bf0832011c69e84e71ac61cbc22444e78dca14441a0446d916e221c3a0872328621e94351438392ce26f21a4c01527b205c4adf429b8df62e9c1a481f903fe353c59f8c1b27e6094c14d89dd2b5a0e0a1a4c53701620a6c9f98c1b04a62a441a48ba709ce357c1228d5b05ba1ae459f846d108e20c48a490b51a9d14de5d393f31836094c2738d5f053609140588d5b059e27743de8833108645242368d4f0ae63fcc580434993ba043c08a8b3f1a0614242258c8308fe30bc1a444e78d0e139c9ec8c1a89cf306c16793f31abe52c40ea832d2a961bec14d8ba709ce0c0c0d380b10c6e215468195c10a6e))) (q (ReplayFast.packedGroup 6 0x994823871b28163bd420781711dc6410c81e8d891f4902be81b80d500ee20ac0cd81971ebe3e940828f29059e1c92054c0031f7a40dc01a80d500ee00049b487530eba1ff42128687058609fc14a882b0336065c7af8fa527e63ca2023ce7501521f6473a80a906ae10645b9804681531d5c7914047a05a010c1ab8077241a1d2c58687cf1722011c771804f0152309c81d80af09321244aaf40af9baa3d7c79680af1a12411c445833908aa123c1b285951a8502be0ce872081533b8c01780fd01fe3d7c7d281951a12411c4458c272075011e0a8814520823d7c6138491207500d61fa83f3208e3bd4821400380060c5c0d68003029e3b8c32c80fd034e1c92001c0031cea06b40a990410eea053c771865901fa035c248903b20ba0d2c09c803720624c92001c1ad02a641043ba90430326053c771865901fa035c024818f034e3e94248916720ba40ec03c9037018e0314024807f0d9e1b440008dd502fe00d40f980330672000c1c0920d241e0a14149902d208e098c2f1933504be1c449f294090c3e133c1aa8682806b40ec8158f7d2c420044906838100073bec1eb94fc800302bc73a80e5205a000482180a91f7a064c023903f07e603b4066810d0f161e343a58ceb205641140018fc32a8e01b481c8ff1006a16bc133820a8007000c05480b3031f0b3c330410d8002410c0548fbd008e441c81f40af8002410c0548fbd008e40fc2a387c8815302a43ab80b3016a02dc4b38e75006e0d32054c0a91dc602cc05a80b712ce39d4000904301da1d2c5bd814502a23d7c8208491207607ac3e840a9816602d405b89671cea00dc07480a90002410c00186cb0da203b4023903f015e375408083511f4a0664086818f03d223dc19c81b917fa08342ca85af20724da4a558364837302cc05a80b712ce39d403b803701d240b4023903f0002410c1f980ed092639fa0c7c0b3016a02dc4b38e75006e03a407680cd17224d1c586410d81d202cc05a80b712ce39d40768047207e013c0288b9120722c3492b93688153000400186d109e6011c81f800120860fcc00180b3206e0c4c167819f205602a473a80e501c640b47de8ceb0a8e1e343308ebc8153000c18990371aca0004821819f008e40fc000904307e60334ae54063833a12447af4001808e40fc03190390002576c3a3874d0fba1dbc3e9878d184e40ec244849d20823d7c45e90371f4a577c0cd8ee301523ef41a884d109da227481e40a98a923dc2000c0632072011c81f80a920760fc4086848d208206ec81b80011ce904360319039008e40fc054903b184e1f7c3aa80b7016602d432c89671e4639d2054c489093a3cb2031c047207e018c1fa83f10e72411a031c003016e02d40579037000239d40318fbd12ee40b414280a9032e066c7d28f5f059e3ca2054c037205a01dc00180ed019a4a2c5fc8b9103d2512a031d0370322000473a8077000603b4023903f019a00dc05490410a92054c84a87470e9a20ac3c68d6511a60c4c7d2400181da011c81f80cd01ca038c8168fbd032202a48208063000206e2054c4890b8640ea031c54902a64a6c84a4003808e40fc1a38e75015240e400183ef090d000e1a38e75021a41040718fbd008e40fc2a480ed019a000c98a9094800702a481c83471cea038c7de8063008e40fc0578dd5000600e401d8ee31fe210a4823818f20764c847af849f092e3b4a0c7c0a920720d1c73a80e31f7a0394086904100c603b4066849d0e4e3d7c5fe818f1cb110a600180070002043482083471cea038c7de8153008e40fc2a480e5205a018c07682870852088c3fc8f5f241a12741c0903a8373054c0c8912d037102a60869041068e39d40718fbd02a6011c81f854901da3f0c3a687510f1a1ff435180a91d790d1e086904100c6011c81f834720721fbc79681bb0e451fbe0768f3e868f03b41a38f3e870f0fbc81e4347815e02dc03180b5070e3ef44bb810d2082011c81f8dd51e5a054477180fd093e127424b834711ee0bdc81d467f9baa1c6a1c3c037021a410407690950e921d541a6c0cd01150cbe24e8f5e821b0cbc73a8047207e0d3481d806301da02dc05980b5015e37541c38fbd0aba25dc82282f70cfe40e408685af207a016c29f84d11c8519fe023903f1e461d5c9068c2685ef40b47f882bf24ae0222086c3450aba014c2d78c790d2e016c17b879b091a326c0864387808e170c81f432f869a40ec03180ed008e40fc06680e501c61dd41c39039009a0cbc15f806d007241147718477012630c2197c32f0e8d170e24693211ebd0cbe1a680e31f7a03948168047207e40ec1f880ed065e40da243c3cd20790cbe896832f12a50e1e81d80ed019a00f40368747008e40fc3ee8c26869b1224031c047207e02dc6ea904300c6150c82081eb207641142478485069907ae82180b3016a02dc023903f0a8e3ef44b38e7501d240b41f980ed019a3c8c3ab875d241a1d2c3fe87cf057e10943438c27070e40e42dc85af0bf9018e82180630fa239d209ccf192071018e0f5903b208603b4023903f01ca038c8168fbd00c640f403e8139208e0a1c3449194827340f419f80e31f7a03948168047207e410c076863f0272121c81c413987e600f488e8f810ff21fdc09c82410fb21fb41408365107248c2243d03d00fa038c7de819301ca40b4023903f01da) (q (ReplayFast.packedGroup 6 0x39d40bc81cc820b014404080ff130d02be01a903f01f241040548f5f0746116c00190392626576c3a3876f015e15240ac40af8006576c3a687ff098502a607c9041006a40fc1d180f9208200d481f80492076127482185430251012607c9041006a40fc22d8003072e041409c85491f7a01249748e75114e043401b9039015e02a2082c105006a40fc7af80031ef24c848a981599f7a22f41a88fa4820b03e48208035207e0e5c1f8837b00060004a6681051ebe128c29a8531019609fc06d8763033640da082c0f926260144a669041006a40fc09c85491f7a01249748e75020a0a6a09cc0f9208200d481f83970253000c52c410d984e010c3c740f9806a40fc23b9039073e116c0018a59007a576c3a387490ede1f5c757836306d240ec008859500b612245318491208614540998f5e81ef000c82286a51722208205cc39b00c9029e45e8fa4806b00d475b83d526c50196af98b7a806b141c22d800308ee40e401e8065006a40eca7e8eaf0fb61d4404fcb7b00da39d406c9365205900d6202803480cb40e40008dd51f7a0194a7e9045080a55d2032c0d7007a000c03687470e921dbc3eb8eaf06c640ec008849110be3d7a01acd152321000e0018fbd006a3cb482081511dc6075497440599dee40f201ac0031f7a000401a903f0ace01640e68dd503463d7c0a28ee302f64ccc728405980063ef401a903f0ace016473a8037019e0004032843b07da1014201850b207640f4045833f0ea61f4c1d590450c0a00548408a4e80cb016473a8037019e00d481f80031f7a1a1c82289a30d4a411c816828701161d6c3da82aa80c7048c08f810308f1016601a903f07b6000c7de805902fa19fa02cc035207e000c7de800100b207342b390411e5a05440248ee280b300d481f83d72072000c7de818b034206940d18fa5208640dc7af8079028a3b8c9b2902d078e0364142903d067a0fe43b08392806b016403280031f7a00047428065006a000c7de81a301f23d7c0e7814506624d94771405980ca016481d83f1006a10640018fbd017215040318efb013e03dc031809f014e375401a805920761c6c1398271205a2e44a8582be81f3000c7de81a31ebe019479681451dc6131c091406381721504032805920760fc401a841900063ef477d80db00c603de843804d084640e43fc833b1d8d018e6ea803501b6016481d83f104e61c6c135827100c502e60018fbd000201940e681a31ebe00d46ea81451dc644dc8e4406580b240ec1f880350832000c7de817902de05f47718fa501ea3bec06d814502a23d7c82081a30172019481c833b091a410c81b838100f21f7c906877d241e52240ac827f208e135c4b3840f207902e60cc848d208501966ea930680c740b45c894b52055016601a841900063ef46ea805900c63b8c8e4863d00ca0126024926680cb3cb44c491c9009205e496892da80c705140a886b91ebd016601a80479baa03e201acdd5008e40e40868f5f00b2031c79681451dc611dc01a83431ae2455c1c7858116b23c6201ac047207204347968f5f028a3b8c23b814d00063ef402c81a11f4a03dc81b81a52086018c05c80350316031c73a80d500ee106481d8efb0b9e40f41a290451ae21694a4b94990c0a4d74815861f208e4bdc73d82930e3e333c9128cb1194e16fc2dd82e109aa53b202cc10d1e5a011c81c8063021a3d7c73a80031f7a00040a28ee300a204a40e980590aba3e9482180f700ca40f41a28a348253011c81c810d1ebe0514771847700a204e49f281288273018c0018fbd021a3d7c6ea8001028a3b8c81b819b1cea03540e6816d28163e9407b813920860fcc0328f7d207a40ac30c8265002904e606a80770002122481d83f11efa40ac72a904705264844046410d83aa000c7de81a31e5251cc0a04105806e10641a28343207a40ec77d95e08153014414d4063808e40e473a803700c641041d181511dc602bc0549044815f19ec1a1903d2bc240ea054c0031f7a011c81c8063208205447718f2d25d21bec07e83a31cea035473a80371baa02bc6b8847101161d5c3a58b0d172252ec6a14063883202a47af806309223bea031ce75006e40b40318ff11722022492b944c80c7018c73a8047207200dc81680d5020a4d1c3e7410580a616bc1048d752a0502a603180472072000c7de81451dc605b47d28195208a11dc73a80370832043481d8efb020a0fc434380a8821b40b403b87271ada411c5c891cc820b39d420c903b1df602bc34b85fd068a16e4292903c815f16bc2d58b9104fa2d4a031c047207240b473a841900c61a2482390450e4e40ec77d80af020a3d7c0a28ee309ee16bc17b410580063ef400081a3039a03b477184c7064903b607e8f1880c7011c81c8063015f410479681512b0a3b8a031d0450002011c81c80031f7a37540318069172217e42d784f71dc605147af81a3039a158cadf820880c7000c7de800125a6410c1f99045008e40e48168e7501aa01dc20c80af1df61c9c823828701da15040318ed481db07340c591cc815f00dc06a9457289902a606a90af0115011e1cf8e75008e49ac0018fbd006a035403b8dd5206e02a49b4875d0eaa1ff48b584250a821a1c16380af23f2062c0d192611ebe3cb46b2814504ca3b8c0bd871a815f000c7de93690ea640dc01a8dd5037a3c7c0578d650526) (ReplayFast.packedGroup 6 0x1c771801120720114001804329fa21e2021c0071dc6004481c80450172010a008c043079a004473a40438086012673a83d1079e19fa021d041000e3b8c001808700923ef408680f92086010c7d283c12072118402c8f5f01e6271202cc4ed00e5010e0248fbd01f201643b680428093000c820804920760e6c5bd874d0ffe1d243eb87470fba001c77180f9078240e4230833b2aca3974262836707fe096a024c3a7020a410c000904100923e9407c927f034a02142af8ae70f35012606780071dc60e740788049207104360038ee3007e410400180d10326151498f4105819e40f48208105207e150c1d183f30006001c7718039262a01b2082cdd51ded040e0038ee30072000c2018405207a40ec1cd80ffabe601b207cc0f90006001c771803f207e41041d1887881f340fc06a80071dc600fc001808d10f21d5c77d87730912022c82140f1800e3b8c01f800310f102e624490430116029ea9687708117001c7718003092257d47af4011800e3b8c00180110092122424890431ebe067418091530e9a2dea008c0a701aa022c81d83f1000e3b8c01f80031ef201b48f687470fba0e0400880b91ebe123482180f11f4a06640ab40f1a076022c06a8003000e3b8c01f806d0e8e02e47af81a7091a410c03b8085000203c420780cb04fe04ea078c003000e3b8c01f80d500da1d1c03b9047206e0a4c05540b980063de48a980071dc6577c81b408b88323bea024c0b92086012420583c1079a40fc73a80d507e6022c0868f5e811701dc0038ee300060004079819d0fc20c0413f877100ce1d547538fbc8093001c771803900063e941e083cd207e043473a80d51ebe012404540b9891241041d180a7878240fa039c2a923cd010e0038ee301ea000c8209303008501660038ee30efe4b9a021c3c1207100de00181ab034a3d7c2f48fbc806b576c941911c800f001c01b803512f2048a01ec03d2129001e003903b00b241041cd8043207e00dc1eb8e7500a2000c5bd87470e9a1dbc3ff807308b6049c07e80ff014e3d7a039c059208200d42a080030985010e003903b00b24104001839700e61fe43a58043207a0f345bd8e7480e7001c81d805920820e5c1f880350a82036c211404380b241041cb94c2800f02e402c8037006a001c81f94f121e211c421995a501f1001e0038e750006016482083a31e7d001e02c9041006e000c000907f07ae0f3481f903d07de036c1d180430ff21fdc3a587ed2a8e01b40398ff1000e487413383ab17fa1c9c15640b9800603c407e80ff1ebe3e940ca80b91cea04cc3bc87fd00870f5c81f8059208200d42a080db0746010a05cc34301fa3d7c07f8fa5032a040c08080f100b241040018dd50266454c3a68b7b074640fc822840522a1016601a84c7024600de01a8541000600dc73a817902e63ef47d2818d00b240e405c903f01be06d43c5874b2bb502e602c9039006e39d40bc8fbd02e63e940c680350a82000c6ea803d01ae06d43c5874b00da0e840c0904080b300dc73a80351baa0f7c2bd4043879a0e1c2114037806a02e47de8037207e041402c403781723ef40219039006a375401b904107aa4d9a01bc037019e37541ea808b22561d64821878d1365041628285712a2e122477d40b9806e010c81c8035000605b47d281051ebe41c405c8879021b40fc1d186b91df502e606785410006157c2b383c12086410481e80b90a36135c81d827f115a10140e24105820a00dc0678753011502a682382872059010e0678035021a41040948f5f008615040018f49207e159c0544129821a410401a8541000612348218f49207e159c7de8193036a1e2c3a5858b16f504360218003074221e2082c77b28b102a67de87890bd1027e13f80ca80e3000c0388b7b17fa29a490e8e7480b3037c001934880934e4c45e4035800600040249039015204a47de8035207e576c3a387dd0ede309c81d84911ebe22f47d2816d1f0500d601a81291f7a012481c8001007a04340018dd5020a40ec04f87470fba27cc02c409f8006027a082c40508763f6450b85f50bee1a945c88a1126a900d601a810d009240e41cf94fd020a411481f85f524a24d52094c129006a048a094c0492072000c094903f02723d2473a4139873e05cc7d2818d000600f42454129835a043400080d702723e940ac817f02521d1c3e99079226610ec1e39043080a40f48b7903a8253012481c803d00063754094806c82b304e40249039007a04340018e752996022c3ab874b16f64114a7e81050bea271c28583e88273012481c803d000637540ba81731cea022c3ab874b16f604a6822930b020904360548035099d0416024903900020e7ca7e9123207d03e630190448153410401a87130d1d01260248035170d0126024903b000603f407f8f5f1f4a22f48a980a920821d34001839b1ef22dec81f83d71ce902a601a8b9b099e37543768b590b4a4112024c051006a375496480a91f4a012487880f1020203f47af80f90b02401207cc1950686000c4e38d45207a410c45e84d725fd02bea7d8a5e815300d402892c90c72020407f8f7b1396012601a8051259218e46ea9118806b000c01a903f01f241041d18a59009240ec057834308e200d481f80f9208202a47af83a3000600046ea85490a863ef48218411034a35148ab81051f4a22f48a9874d16f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac1e2866d0a6608b20bacf1d2c0104c62c1813103ce365ca8692651ead05ce2b38f0e80072e940018e7882e3227c4bf416d83fe1684a6f82dc82d3141c51f4159876e31fa0a5c1151d9227520a3c1ff105e275a09dc21d000204e674a83308267387c1ca8e1282532a340ff8a22824f009411a41218be65852086c04f2a8504167ea85b282070b3c3f840ff94ea1a9a07cc0f923864d5207cd355224e0d3c2da40bd817602f434240938ab24072012c09309fa252c01240f78dae3462012c4fd21ba009206dcfdd182d009627e863527fa009204ecb231465009618a84fd0c6a02741dc941709da009204ec63509fa1c6c049863509fa1b0c36c90a9274220942788169013a1ecc1f4842f086e43c44f6897b1caa1aa436086d50bfe39ec2448743019f360422e8dc8813b1b0c9d0816909fa13c441290a90db2495404e8433085e10dc4f6897b1caa073431a86a9066a1b0435f86c50daa1b642ff8e7b093a0c0c1c590ca813b1b0c412809309fa18d40ef80e501c6392a049c63509fa033c06d84f521ba1c6ca71815b013a09f413b8093049e395466586aa813b036c31a84fd0e364374a7184f5013a093c133865481e304b457840db819e18d427e84ed282d033e870802509fa18d43bb40b98c86142c31e814a815f190c23640a987b60612053c5331f1902861278318813f13f4970408b8c721832043c45327e901ce21f916080e315dcad9406d8162230a032d263131501263218120808f17dc7ec4045802a27e2021cedb047a3bba01fc43f0ed500f636f83bf0b89000e0018ba4806f00dc36a8beb2c0e2c2201bc03719d233c401a88c318c500de5f59081161100d66318cf117d64f745f58ced006a552c58483490dae29b467489f10aee3ec4679403599da0b7c4c88cef006a33cc91e949d0c8621d430e910d0e82181a01acbeb1326552443086f516120b3c0888fcb03b21122008c4ff0c21002664982090c060c448064007a6a20b0a001c6450c862e8a000c037006a3ef4008903d00fa001c77180030002002481c803d20860fe402183a1073e4114820903f092210142b38f5f087603cc0ce803f0d4a1f8406c902c808700f482180092072001c7718039006e00d47de800300023754021808b22a61d34aed8d1316f640fc06c8e75080a159c81683db08764abc35280708087002481c80071dc6000c820942908c2295201ec009207200dc0038ee30006122424a904108fa11848174009807a40fc06d8011207a00dc8228727208e0fec1a180071dc600e401a8fbd000600040219041074601b43a887fd1992108c8168543208606942088d4512f600240574043a07e036c008903d006e01f4244849120863d7c045819d0ee6522481b403d9baa000401b83d71cea101482280351f7a001c1ea803d1ebe1244ad08d6d01ee159421d403d87ae39d4822803d0086410a01ec0cf000e3b8c01c8003033a029c1804037807a375401b95c929f900de01e8037002240f481d80351f7a000c6ea80651cea0f6c957403d9df640fc06d8011207a40ec4f987e70ea2001c77180031a2500de81d8011207a001c7718003006e40fc77d803901b603fa01bc037006a3ef401e855f20860114008903d00063ca49b58fa509ae280a022c0351f7a00f42af8567177500f601a8fbd006e068c00081cc806f3d7c81d8011207a001c7718003007200f401b89f2807b00f40038ee300723d7c0798011207a40ec19f83f7006a3ef403e80031df60e6c82090451346411c0219043033a167498787710ef2075c3f687e707560e2430294fb0c9e1f8406c80cf205a39d41319206808700d47de8dd52ada44d201ec0071dc63d7c008903d20760fdc001903929fa011499280378fc61f9c8a987511e360c0201ac03d01f239d401a8047207100d601e8037207e151c008903d000600d201fc6a50d3202a201ec0370326001c7718003007a3d7c43587730f1600fc05081b2807f00dc01e8f5f000e3b8c0798011207a0fe40c9807d0006397a01ec011207a00dc1fc819300fa000c6ea803d1f4a02040d380492082010c26891e7007e10e42a088508093035c008903d006e0fe40c9807d000600042a28103013e10e2021c491207600f47d28043002240f406b803707f2064c03e92610fda32da021c1a7007f0204000827f019610248238293206d00f606b80071dc6004481e80370326000c26b89d90ef6553201bc011207a001c77190430086410401b83f707f640ec823803d007242543a3876f093a21ac7af403d8f4a410201bc043208200f482387a5007a411c81b8191008641048218011207a01f40038ee3000200e406b909500921d243a68d650eaa1e3472a803f006e06a473a85491f4a40fc1ce83d7207100fe003849a807b40dc0c880432082004481e807d000e3b8c149803d1cea00fc0688049000e3b8c01e8e7501a240dc1498191008641048218011207a01f41cd920f2076051c197403d807a40e4021904100e60e8c1eb903e80e740dc149819100864104008903d00fa001c771803901ae01268e59094807b40dc149819100864104008903d00fa0e8406b91cb0079010e82184890086012477d40599e8644b43d740498086410c24494fd2086101c2ad800108760f4c6ea930b2089010e82184892076004481e80071dc612344f98f5f22aa21aa008c049019e) (q (ReplayFast.packedGroup 6 0x4784a2d42559dca3bb47758ee91dde05342a18e9f088a3ca426b8eb0837f00bc1158eed02a6053475d92df1d3d0256619935504563b941d08eec80af488c19c87111b5a409c376870f0e2236b48d4926b2132142c36a8335037e015c00e809517a204941548c111e95025637690990e1e17cc36a82550896261a02bc6ed21323f4c36a870f0a1606fc0a085f300ae481c01994d904aa025418a834b269a21421a5d4430a1a22ec0e7852307c6106403483c2837f00b400d84572ace402c0df914f03063ca49434151829a054474e4347a5be0ba6083900485cb3aac72642439fa60cd2006c21d059a1b9c2ba81ff1d6a20b441b87c3103e1e843e082e505d217142e3824313d2066c1498647054a051400640fd81fa35bc5ac43398dda0ce43874007800e02d47e5433da35214140e381831e52378a19dc7a31d160c5219cd0b50bf90cbe5e783a107364132189c3d3279d024e36a95bf012623d2080c02d023604047b542f79e1a1caa176cea118f90b9e7a98241047e3b32163c37b0b8d0a2e225867683bb3edc0a88eb8832f2e443868ffa82ef1c640bb40f58bb23a2205ec89f1421020685e82df0102020c0428faf20ea0b1c7d082ef20ce433c0ee819705163cdc07a878102ae1e0c3028c2d0efe1c7491580bd0b722ec2145d0bd058e3e84176808320ea0bbc145802700520b7c173934328ba14242258f5508f216a49cd42e7a0ce409483e87a7288d0b1e16f808121923eba15fc6e3083e30d2031c371002e38fc0278062855b25f4ad18ff90195011615f8845105e1b7416382ad076a011417382ad8c0a0ab2163c6050a820b1c00a89f9058f0114163908105cf48f4436910b0c6e1bf42a089fd004a0ae468a8a031fda338a163c6370a8248f4012886d14e6442c5038a4d0a5a0ae45338ce2808b18142a082c7247a21d43a082e70c86527434582a10832011417b8a4b140d0bde1738605247a21d42a080450c7a1b22173c2c70dba2a2c2bb92c503bd0b1e163864321ae05ea163c2c714ee022c50642c78a2248f4436910b22fa28e48408a0c857f1b748bc42ad8a820112031c06309010aae15586d50a4627e2049c56301250aae36a911082f70ab4530817b14be0aac0ac806d148d0ab60bd8a5f0e2227fa0bdca2b055a291c10a8a4702f60b9c16385f9055a18fc3218641057e298a173c2f7148e05ec15682c70daa229c1738a630dd20b84a89829c85ef2904523817b058e17e40ef82ad114e221441e952505c22972173ca410dca291c166817b0c760b1c2fc81df055a229ca1c930505c229742be88cf043a4ab42698a5709fe27fa170c5f303a505ee15682c70bf2077c36a805b02b2298c2bb914903fe190c416883716ea442c3e0821514820b3437289e928721cec08784d313fe05ec52b42c79d260ab20b2c5f702c90afe1f28a5c855b2984155805b02b2298c2bb8fb103fe077a155ca2b210227fa14dc4bd096e00da14ac1151545077e0618a1d142a27dc0ef81b3052a288c50d806d06d61c1450f93f310de326412288451432464c296863f2a92289214ac0c3235628720efc9f70a0a284c9e781b3142627dc50a80c3143a288c036836b20c228641ae84b510ad030e85a89f6807f030c01f86d910a22aba01fcb7703be2eb40618b89155e2e6414a8b6b0e0a21bc4018813018656b4124803f171d0a560ef8bad05be230c5cf90b5155d077e0ef8aae84e71b8417340578a12015a12cc0b11ccd091e2c686b482d358640b442358c56091a005c66f001508b699c853a84170ae473b41f38166406a0f5c0b118b50756058822c81872ddc4878aaf018607545c481eb061a07be0e393f32a9602c4830923b240e09640ae84311f8907ae9f28aae81872abc51081eb2352030c5b541eb899a2e240eacaaf03aa2eb40efc6d52c0e2d820eacaaf269a136c5d78b8f0dba4bbc51040c385be071c28280c303063ca475f923f1bc5030e08781d91712030c5d681d5097220248ce84db171d030e0878505038e132c2b880c30f322e3c2869305015310fc0d980a9096e05542a641d9838e1b644bc90511f89075643b8bad097244120e9c5810dae18ec85b8105215606fc16785e4839f148c0dc41c5887e539c86841b9a16a05620d9c1a515421b54b038b52834b2e045b68b53034a016c0ac8b8311861b7491e886f105e211455083b501622df20d2cb5321022a820ccc159216a2b3a0accbdd02b233140d98afa82b3056462a82b90c6e331c91e8afb2b6e32740d286c50372066491d8cb2837346cc8c58ca8836b3a440b5415998aa06d461e8159042a33120acc159193a331c36e81b914b632a20dcc1b5187a56b457d4159836a30f462a8cc70bf205647eb8cc50dba1c04437886d108a442c05893f310ca33020accca902b214340da8c3d18aa3f5c66281b5187a315466385f90c3a190c0e24159836a30f462a8cc70bf225d40dc8cc50df6112c0e78cb314fa1444808924d19822bec0ac8cbe839f112ca6e84c712161e648b184a4838b02c466041b9836a30f410a8c54836b2bec16f8187198a06ce36a81a5ac0e2f720ccc50d1e562ef20cac2610d521d94357419387ba26f20b2d3b704961024a5f8437113e05944bf418f9006204c01f418d8be207ba0c2c6e9122d060620e865082ff23dca17417d860e28da0bdd58d0a520f4481041798de2) (ReplayFast.packedGroup 6 0xc5204ac1230e0e25ac79c4057a8f63a5413b4007800e02a4376870f00ae06cc73685f3155600fc54d8691012a3aa45538ab3154a144415f405783be46a4376870f014e568414a805715462aa40d984b706ba3c5a02bc1df23521bb438780a72b420a541ab8057153a2a8c5548aab059a1b9c2ba8a9b1d52071455240578e261bb438781df2352029cad0909900ae02dc6f14057a3521bb438780a72b422e6c0a080c51f9e440c063809b123a1b3484c8379003a08c473d86810daa077c14a8c7900ae1b449e88742813746a438986ed0e1e029cad09099173606cc88181df052a172c05b8de3093a050406280b3066a0b0c04d831305363cbc55340b798f20cb40268a9a814f1bb436a8123037e112c34f8373014e03f40df40a9800e1b5491180a9016e076442840b78daa581c5aa40a9816e00fc285871103be46a436a845b022a238c0e387990f624d348d0833d07761434295841903664784b0384b71eb215ec18d80db01521b941a083cb1a3d02de376870f0be60ce204dd10323521b541a382e902824d0405980c7242a15ba02bced902a605441a381dc800f001c02b809b0dd61c3c2f9815900d21bac38785f3140d026e0038057013501361bc804d046d029e2e59530813746a4375870f0daa026c05395a103fe46a41928f9b05ba1ef4419914915ea2bfc31787bf095e1cc457c40a782460a2c22585cb16b2047c028869e81371bac38791a90daa026c22595a12016043c165880d02d9026e03481ff13f228041ae85a1106a202450082ab1d522814257913e812b1bb48c380a7003744bc7e5400780ae46a436a86ed0e1e001c087809b0036025405b942912d60c94021821d18660cbc20289c726aa470c50880231cda282c1149215053a190468590690742415a05bc5af00a6082442685fc812b006c08786ed0e1e012c04a85af14223a3204ac6ed0e1e006c121809b021e46a4a14896b064a010c10e8c3307b24c12021c9fb022a2b4200dc10f0dda1c3c05b810700360a8415c82b104e217f4021896b04520254100846714163f2c3208dd90d1a216c42286cf22e102561ee930480873cd41ee94288037010c05b810723520cd407192df2272006c04a826b0e61010e08386ed016e043c075896b029a20ec0a380432a550536376810f01d625ac8d4809b05ca27ec373821d066a1bb438780b7021e03ac4b5810701c605342fe80438c76228402193d2829b1bb438786370bee0954163952a820f043cad08dd6816f043c389814d065a068c05b8de313f102de0d1814d0dda1c3c8d48f2906320c5c36886cf020e0b5448e89c7016e4ceca4041a3829a1bb438791a9137a17f431d827b03463ca412983170da21b3c083891d0402073468841a38dda1c3c4de85fd0c7609ec12282b10542043c075896b04520bd45f18a0b205239820a6c6ed0e1e0534ad589bd0bf9053604d810f029a0b944fc414da35206ec8d482a881d7112c8e0942881371c4c8d4833a800f1c4c8d4833b000d025696e809a800f015c04a80eb000d010e1ee85b4800f46a438986ed037e426c387814d065a49ac0d180070bfa1a9415e85df008600b400d90ef281d010e48e822b08a6112c0214007a3521c4c37681bf029a068c19686d51cda001c15b82e7123a08ac229844b018e568c90a80439fee378c0d580430ade447c56a829b1e5d0b9ea0782a9820e3662003ce6d23521c4c37681bf029a0cb438786d5245a3f4c1158457281e0aa42508f290b06168c003871b05ce138c9d042e78d2214fa0d1d1a90e2649ac19686ed037e426c38786d5034639b42d382a9228a3f4c115c14104550aa622b893a8347082415c85fc829b46a437681bf0e1e1b54173814d0486095415484a309421b440d142a98dda46a40df82a905da3e549a0822a85db1bb438785a70b5e46a484d86d529c23da41028f7485531bb4387820927b217f212ac6ed23521b548948352848716b49ed82088457378c7fb41a38daa1bb438791a90346115c0ddd2df0669068e7a8891c829b06fc17380b3029a050422b81071ea105360a68ff681d71bb402b91a901d603f61158123071e35142258f0481d7015c07580950dda46a407e81bb03463fda0ddd1a90e1e090c05b81cd138e06ec8d486d502824b7c06393d9242a0f8a121c0b7039a3ca44e381bb02824b7c06280c7071e0d3c19a8d3f04864ceca3f41bb805a00bc87740b7816602dc96c8140834746a438981cd034606ec04d80e50669073600d801f184a05020ddd1a90e26068c24e86ed0e1e0cd490e82b9056209c41318f8d0bfa351c84b823d00d2251c76f41a3865a068c96f80e305ce07347488f950a064f4a07ec0950e2603f46f1832d029b08fc17640fd80ae02548d48ff681d71bb438791a90daa4494063841101d6050425294431c92442418b40eb88ae129408382f31d1d025637680570daa02540a69127068603ac07e951e81d71c4c376870f23523bb477583a301d5053638986ed0e1e46a40df8eed1dce0e6c075c17b02a6053475d8e9f065a4b7c17385af1d1d0256376805723520254197817b037e3bb40dd8153029a3aec74f81a306a603ac80b41bf8516048a0ddc6ed0e1e1c4c8d486d51dca3bb47758ee702a605340dd8ebb1d3e0014196835325be038c17391290b5a3a4204ac9c7012a05ec0df9355071e351406382550246))) (q (ReplayFast.packedGroup 6 0x23040e68a7903b22a649f582d10e5e42ea0ecc4e91e6244ea0e6c0990a164ddca1a8e71104905be5288129074e0ae431b850b01323c949bb814d202504a60948245147629bc0df8a9303be283c8408a8d275a07fc42388311f522982094c16f0252073451d416f947605bc0e6d081141d05be51d81bf15262a3452881df141e4fcc522830d02de2a544678b7504da3f1c693416f8c6e2d7c15c88f5137609e40b7916c810f29440df8087141e28ec0e385031e4a18f4889809920a64fbc15889db063a1f945da408794a207345078503038e021c9f741cd841228ec36b863b039906fe50781bf216a2a320dfc1bf153229444608a3b141e023e861825711ba4e740478319035219ca0dfc1bf0c6228ea0dfc06103b22a5452888c11476283c12b80b10762145c52281f903ba09b4210821d037e24dc54241dd84ae165a0ecca3b14a202c48d241cd8af6283a0ddc4730d1d04c65e48942810f418c0918099211d01f631c889280f718bc1d990910c4101e623980a880ef094c228407583fe00fa030c07700ea1c0403b86df112a1b7437086b3010e01e403e807b00c225144a783c50a1a4dcc270863f0cda1ac44a4406180ee1b7c44a86dd00ea018438280b1059e04c40e688c513a212e427c89a4826301dc37e934d02f2418c347408780ee021c09886e10dba186c4a7408780ee01d40ec81bb1a360b3c043889483b301dc030806d00ee01d491e90f9039b24544f581ff03d104c603a8130837701dc03a923d21f22742098c70100ed01d6030886f108a01d409881bb004a21bc422881300ee01e403e81cd278201b44d793ab1a2a266a0e6c07900fa26a49d58d15132906ee03b89cd00da278a098c131192a009468a886f102601e403e89b111a904c649a908111cd02ce9f98bb320b24f1a045c4730dae552c11283490c664fcc16782b9049e4f640d0915918ea259c35586af137a17c414f85af01660e1203ac061037621bc045813100ee230c03a81cd1392238404c88a4839b022c4378131210214e447241c58a721582098c0771186211403e807b0c26185499893ed0d6e225431f8eb313a218ec36b881300f201f426f89b92b1a23ba045c077118621bc422807d00f6022c309933127da225431f81311d662742098d0b51191022e498807900ee230c437881300fa24ac2c1813126fa247c9d588c90116248a098c86f102601e403e813112464eac84e891e837721bc4228061038a4f04409807900fa07340ec80b12b5a06ea0ecc06110de071442293c1016223920e6c07700da24c20e2c86f03b2073443781d90dae204c0ee80b11e2224c410089bf136e0712100c0b1102601e403e940d280e26ba0eec6d70d0e01d416793f32a9602c44f595490dea545408890970b0224c42778174839b2114409807700ea01e403e807b1cca07349f688950c7e552449e82cf27e6094c9fa8451134a4eac47795ad1371076642280b1139207349f68ead13a1018648c80611199073603b807d00f6451a030c1d910de211440981cd00c2258403b807500f201f416793dd27e656b44af900904a625649e08895275625744aa845127e9076603b8705247a25949a6906312b612c44aa41cd923207340ec895c839b01dc4a086e1025a01e403e81db0e0221bc409801112b24eac831895480c3073446680610c5624642c993d080c30734239895d0a82233403b807900fa257c9e08919108e212c42988711032255491e93ab00c107360ee81d9039a25720eec1dd12be07a44ae88cd03ef420400a41e9a9aa4f149e041dd80ee07644ae800f27ba24620ecd0b5119907360ff88fa838b01e403e81bb935e4eac831899a80ef06ec03b88cc837701dc4b181c511c501de03b81bb038a01dc0dd81cd000e12b436a88f1136e226408a941311b1073603b81bb000e133446a41c591e22d8a0ddc8eb00ee14140e3807b037627d449c93d927a627bc48989cf03fe06fc5a789e6837f0f842bf41bb80ee141403a88f112724fac6f9857a80ef01dc0dd81bf117e01dc0dd81bf136a07340e289a0839b04542599412838b06ec03b81bf20c624e20dfc1bf038a001c36a84c910a223520e2c07d00f24eac40a88050daa50544288898837f1b54478911911b106ee03b89c3134e001c25684c9006e22c408a941280ef01dc478889083570a540ef40778356279c47584ff0c3601e403e801502c6028448d807713de56fc85386c51b5e56742068efc80ef058c4fa807900ee1a1c32180990a520c644cf8e6e835723ac03a83bd02c624e412b83b1284a24940258b4080c325644b2806112b5068e6c68d850d12364a0b6c6d922950546281941881fb006407e414da4da09f20a3caf101c7076c57440278052009c07140fd8052581407e41198572180a083c6fb027a0c0a017c02f023d03f638c820d12a103ae042830a81c700cc92f811e805f00bc0718d710d2e1b6409e86fb281e141c08c845705a6177418140e386e2048a05bc6d70c1e16a463b40b39cd21bd4ad58f69040a0b3ca8a8b010606123472940a99ff2583c8de80a90c66568c66582ad0166039435585f712fa259c37a82cf066a289ca3a8c02816742d4054960f1ff2568c665841712fa1bd436b82cf2a2a00947da83e32a964fcc2d281748153583c7fc95a3199625f411a81f7277e240c74140a79b0e1c6a04dc1e903ce) (q (ReplayFast.packedGroup 6 0x74442780070bee065444f881703d2206c08586d70e3607c436685b107a6074c74c41f183a2001c31985f7032a03e436b88170e161b4c2c38583041507a62fb86332302121407b41d3832a17dc36b8c450792277a0e8c1952069073636b8581200503e62fb86330d5e45341e9914d039a065408585f70c661abc35485b70d7a16c44c78f9501f21b34363802121a507360ca884f0a162ada0ddc1950c6617dc40b86d7074a27942c08375040e388412341958dae56fc0ca85830179065602294a3017a0f2409a40bd808a49ac05e82d702e102f605e959d008a0594935863b03a606542038973070a1aa20cac04502ca02f493581d32b3a1ab420a8b2b192a02f420a8411008a11cc045816524d6074c7e0850d0622391c136812d20c61bec34785bd091a0bfa05ec045216e18ec36b80bd2c1e0b3c5e085850b0206ec0ca91448377011431d85b706ea18ec05e80452c1e1b5c85b82cf178216042c28f7b032b460485840bd808a18ec05e89e52b521b3436786c70b0a460422740bd808a05940dd94e103a618ec0ca8045040a02f487241bb840a011413083150da21b2c36794a321ca0d0c85c84aa82cb18ec02282712b4625f49358973053903c60e681a911f901e61168f32808b01e402285af0c761b5c078826104ce05947908ef70d55059634c822a81e301e402285a70dae3b8498d869b0d2a0f3c925407981e2059411690810be2022c03c8fe682cb022c2fb908115e103c629c85f7011642040784045811617c42fb81bb064e04b431d80451ed23d3c184800102ca2de20ddd0810c76011478186c70be23da47a780250205011684083710cfa048c31d895106ea0db45a083710bee022c0b58327210211cc0e8831115e206ec2678af30026282c72d8a49008a3f420e8ca8103a2437a0b5c2bb2bc50596136821d186d022e0458165234903be1868336811752fc04540e184061604167960f01531b5c7f98c76813303841f9819f05ed00f65e3803d05e6319201ec2ed05d231b4116886f105e2f1c5718099007a0d5c2d0951903f20bd4634403d815231ac17682e918da08b443a874110de20bc5e3803d18ce3cf42ea841903f21a2ca6a816a807b00f4077418581c20fcc0f8403d85da0b7c0548c6b0aea0614636822d0dbe3cec96288750e8207a401e868d0d16038411d828322bd07a60548c6b05da2f1c32093dd18d106160f48c6f05da02a42dc8185178d07a60548c6b0b2a16e438e8313061607a45b74313815231ac3718645291a42945b7430b815231ac322830b06261a2a185c0a918d61914185868d0627216c41790e716dd0c2e1f9819f05da0b7c14280e105ef4e1c0f842f3a1022b8a077c0ef18c90bb61748c6d01de003c63242e9978e1b54b038ae282d718fc4868c6881532dbc0b58c6503fe02a20b5cc9515c503be85a8ae2815305ac054800f18da238c57140a981de319c2ba80a912da31b2054c2e918d203bc63382cf015226b463742e9a7ba2f1a0b5cb6f02d631b42398c6501de56f4633416b978e18dc36a857b15c503be8de80ef18d209bc5e340ef978e31bc1748c650aee03bc0b58fb118d90ba64ab85f103a505ae0ff8b6e81df488c57140a992ae02a4ad18bc712fa03ba054c473015217dc20e810b02ca0c1a064c47306561b5c00a80c881ff03fc354410b88e60cac0b541098dfa042408542038406163a169d6032c32160436b8fe308a22674600422d8e021b7c91e822d20c60b4c9a68c1d045a0b4c9a68705095a48f4831893f08f62b2a169c22d20c648f41698c0f05a608b48318705247a12fc51e42d385a608b483186d904850b9e25d82e5897e05ea169c705045a418c38086df178a12ec260867914fd08b6382822d17724d3491e822d0e0a0b4c25c8a5285a748f4637822d85a61c0436f8705247a1bf45b882272b46302c47482cf04590b4e91e934d21161c12168d4d7203a4054198416b8de650248ec861b002a44bc29e816b21262232030c6a115e9016603080588597018449b42c780c22202161c061225902ae03080aa857f018468442b380c21922156c0612809088e0308222815b0184056425980c220aa0f8c0610ecd05ce03091ce82171be47604109855a0424b078603056607c41ba85cd0cea0b3c37c95f90da608bc019810b2a9504262ec95f90df209641678f95299248d4084907710f62a5c514814f02e61162159c6f904b22f4a156c6f904b22f12155c1ff03650aa6485802e80af3a2402b429fab4e09b2077c29f1b5a1ba415480ef0dd202d417b40ef92e6332c07780ca855325cc31b8a8112ce332c1608d1504fa284463c851c853f0ebc7c6429d8c6a413a145cf89066909c633582b30d51095612a823684d704547ed425580b61b5c0e78af6836b06d4aa5408f811e03041714243a69a09240644237996229ec5c9422b8c3e0f8a100c14f104107a66328c6f0fe6319a0ecccdd03fe26340ec8ce51e7631845f48cdf160e230c05886f9059e338427785771f62339a0ecc6d517d2581c58341cd880e42b20dfc0c502ba48a2094cb49168a190c5a640878252021c2968a0e82df04a428386d9226e28ea094ca0f147642040948a6f010e2a140df8a93151a05bc54a81cd0c16260c53041cd94a202642858129074e4ddc34e81bd035a05bc54a8a8d017e106431e850b14a2021c54281bf1526) (ReplayFast.packedGroup 6 0x463406440858572001c36a808481930034049802102b206cc06481f913ae20b49ee881f001a00840ac8093185245943c240c98366003404985b901460324570930504ae05dc18c40c9801a001c15c8b5f2962065a049c00d0daa024a05dc0bb178a016c8408ae1017702ec85a805a8177003455c805b0042001c2dc919700421ba42e480bb2c0a3f2a057c00d0daa073c57040a3801a1b5431e8093839e2ae2048c0910c0a1a1c38e85b90ac21654321800d0fe617f40cf8181067641b410e8217043607fc19187a9107102463718643015e4294a464067842a00360068067012218ac318862d030e02c45e240918146019c9ee8093216a024400640a3801a028c36e809300ce2f1403681592c0a160c4908bdb01922f642888111234e45cc039841909d62f5a088c09300ce2f14006806d02b224841728bda8193024c0338bc5001a01b430681588147024c05190b51fdd028e0498067001a01b40dc4093801a019c5708ab900da14e40ac40678126032457f800d0126032455c80a306d62b849f9824f048a552c116886f108a20bca8c94d509d24eb41ab81f90bf20e9c31a816b27b22efc8ac806681270034051836b045a21bc417859500b6335404994d481930034051836b045a21bc422882f019215dca8c94d506ae07e407fc73303e9032600686dd01460dac5f095ad195a418c65092ef02f5028e0ac80a320d603248408afe819300340648ae100322c140ac800d014641ac0648ae1011617e400c863b247a52743218875054218743a0865d27f2106488f823921660dd429040c9814641ac840815881471a440ac40a1887e144442c9252801b317458180a10bf2028c85a805b02b2336c0068cd301720052006d0b500b6336c0ac80a10bf2028c65d8985016231045f28257076218c428b81f903ba09b400682ca81474f9418681c70a0a06fc05085f9130a0b3c05893f32a964d34669923b02c207bc66d864318220624092801d21fe03243ce811904ca028c71b857a8143261407f8c5d2a962c0c0ae80a124760ad415c89030862149a050cc5d01fe2c0c0508caf19760924296868f13e24f646528cdb035a4ffc71e40ff97ca469462e40a197ca317431b80a112de2c0a050c51f0a6214cc29a8b0302c613fc050891b1df9032618a81f32105024e0ff81a48123003c0ac408581261c34b08407b80e233ec36a8b0b2c0e2fb2038c07b012202142ca809f045a21bc422801900e1021607f934d0032024474186f30122032404f8085059e04445f140c9813e02f406440ff80f603e2048c07b00321bf407f80908217006437e93dd082e002207fc07b003214e455b40c180322ada042c07b00320214060866d1c822ada060c085269a006404f80e11d0502467318146810b01ec00c8085013e08b4437884500e32bb40388ae8810b01ec00c8e630dfa006403d81468107020c042933e80f701ec9a680910182006437e91310011030604f80190dfa42d406085fb1f5a1892048c07b0656027a03dc07b082e03fa03dc0ff00321bf49ee800901fe4fcc9a6915d0c5a160c36b93f304ba552c0b082cf0592583c379850b19ae3dfc03d80cb0122477c84740ffa69a0064741934d00322ee400c86fd01fe038474340ff803200f400c934d045a21bcad6871d031e0954638951118e503e600c8ae8813f006409640818d964f42016c0151591006610f802d0032022c37a82cf022203845f1407f8dc21b7c56b402d8de626ac00c86d70486496a00cc08100fe006400a802d00321bf4186909e812b46c439640819e26006203fc6fd0032044c016d34d0032545401681bd2a92070c88a402d805a0064aa4951510c249ec03f844903523f92016c2490031006e3f282488033186c04f8019005a461c379801a809b31e4026407f85320cd2016c019012a092c15c93b70c6e09c4767833505163dba00cc019003f230c5604019a69a0064016801f2a2a04c419a401fa69a025437e807f003e016c23a8acc80ff016c04a8861013e0e3cafb8242805b552414c934d0e6a006443086f5013e025402d86fd005200740168031071e3e4c7e58de1058900a605890fe80334d34aa4951510c2027c04a805b0052020c00c802b00fe0214493820f09760204246848311e61cd41f1890706f23344283933f230618d45b3409f8c36027c0f580f8813f027c2eb92fd078a49ac0f9852e813f027c07cc6f10dfa41ea04fc61b0cca54540bc88d1036a438a04ad185237a53d202fc6031c61011e37e8be68043011c0ca85f70c66042c02f884f0dde1c3c4418095018a03fc0dd8020812b065408586d7013e025202fc6ed00be17dc2bc405f808e18cc0ca810b0dae001c66c9407012a031c20d959500bd025602385f708e618cc65c405f832a011ca0385f7110618cc40b85b70b623e542c3917f1171011e0e88007032a17dc319889f102e011c38581e900be12ac36681050cc6498c18a405fa1ba074442785f70c66001c0ca889f102e11cc07c81e910364e6415a8047294204bc0d986d70a16308c2c1805f018e10bc0a08f9505d62be202fc12f03a2001c264850b109e18cc23985f701f2065444f881703d2206c023870b00be4e6415a810b0d0a447c04a412f808e074442781950c6617dc40b889f000e1c2c0f4881b00be074c063842f025e0dd49118a351e52442425541d38c66)))) (q (q (ReplayFast.packedGroup 6 0x1b64038871700f221bc401808d1a02003432b90491a410236011800300ea1b64038807910ea1d0436087151fc201740488c111af6024c2a094b11bbe1814150868d0d26028c06a83f5052202343ab87530eba48ac3f587fd0cb6108c36e8fbf03fe558a051c6d90145024e36086d900e21c547f0805d0126028e12b8bee8127003c11686d900e21c5c36087150126358469d80730cae3482049c00f045a21d43a086d900e21b0438a8fe100ba0a84349822708321c5c38a885706ae30441f540918046000c03a86d900e21b5c36087150d86354467a8079012234c403989011a39024603a86d716621b5c36c80711aa21b7467a8a8725de136c68e40758d821b64038802300061c547f0805d00ea267c71b94b11bbe17044e38e1e810f1b5c8bb40758dae1b64038802300ea1b7c360871500063f8430282a10d7e1b0c7b386271c4e18841f6863f20de104c7168e1f09420cfc25680870dfe1f7c43788750fda200c3a083ad2462494c81140758d821b64038802300061c547f0860500ea38dc83786830826103c1f68e1f1c4e0cfc04391a30fbd021e70f95f713e501d636f86c10db201c401180030e2a3f8402e82a10e2e021c68d886f105e01d432293e30b3210641ab83eb04c62fda03ac6d917e6098403a8dcc810f1b64038808710de01e2043c7150d821b7c36c80711fc201741508717105e021c13182611b9a01d49f1859908320d5c1f54087905e1b0436f86d900e21c5c043865717fe4bbc51c40878db201c436b864501b6275a001c6d900e2008c36b85611c6e021c5d98dcd0122024c0ff80028127024c32686411aad024636c80710ac238dc36b80910146352a048cbb31b9a091438b871506d608b4437882f108a3244a8c93ad06ae0e9c60883e8810f008c36c80710ac238dc68295d305421b5c6f280870122352c6ae8d590dba4f8c60c841916761b6c7278f3c81231b6403886d70122028e8198d4c81231b6403880910c120dac116886f105e166c0fc951906ae211407f40918f262cf2043c6d900e21b5c043864d0c82355c1b5822d10de20bc873803e810f1b7c6f286d900e21b5c049836b0aea08b4437882f014602bc0489379010d02be1b582df1bca0a5c6ef92c504990246065809101ca35ea051c6d900e2028c0af8086814721745a14091851a032c066924513ad021e36b86d900e2024c043843f0121024e17e8d5281231b7c1b58575045a21b439d82d9222d021e69486451a49008e011806680b738b402d800c80cf056c36b820919263852011c6c5057a008c99c85de80471b5436b815b04120ad401187170d7e1b1436c806100ce021c0e48dc1294236c4181814f02a604f409f8d811b92048c07694c529d21c22033c15b0daa1b5c10480670bfe3732033c15b0046018436b80db170a1b5c16f80230daa019c2ff8dde80cf056c36b809d097208f4033861d238a067c1478797118d019e36a86d90c7e019c7188981099d019e36b86d50bfd018636a86d704120c346e08001039208f44618b5a80b757dc93c839f1c2500c61cc8df480470a5c119801d0062008a025c6d705de12346e08dff1be237ec38f80da80471b5c36a86d90e2a00341bc85ff1c2646041ca8e1e801b008c00680a30e61008e01180a32b6e024a011c02305be012c0488c52809702e402580611fdd012e011800d00960854627404b80b6008c025806718a1012e011800d015e085402540af82420032025c0c9009617e405d80b9015e0562025c0bb0096008c0068b5722060c140bd84ad022a2e5c78583a7083202fc5704121842a2b82064c0bb27ba008a05dc0230cce0032025c04b004602ec00640b98046012c00680b90177085462b40b9801a0484051800d291e008c1d285f30ed2008437786d50172205cb0d860e8173014c2c081cd045e081cb0d8bc081272b84030c0670045016e0118067025e2b82011c00d00b6008c03081590146523c1d281f906ae06640bd8007095a052c006802300c205642f9887312d20b845eb4061801a1b540e7805b001a001c264832500c1016e570805b05da142405193050019016e6148c5300b6317c011809302b22f1416686e501721eec05d40b9817220540978c51087e435439d83a7105a0aac2cf8357145d02ee3728bc5017220c442482ab08be27a205cc5730aee3164008890d026a314431f83a7111102be05c8c58812742045e240238096315c0258c3f00b6024c0258afd0096327c0068007095a333c65a86e501461b54ac68cab0a2205ec08a94151f2e38f440083a7035a442c5ef802327b20be2049c0a32b6e02ba02dc04b0126315c006805b012605f2057c04b15f9024e025809317be003402d8021232e001a049c00d000e016c0518cd90789024600682151875012e09d804b15fe06cc064864d027602bc0068215159e024c003804b017616e40518057043a0004386809102b200842b0906c81230324326813b015e003410a8acf0126028c16d8091057217e209dc0a3253a0032097c0a3288a0032088c5b90275032605d8c5f019202ec0258cd50afa028c00686d52b1a095410a95b716c6310c6538cbd087e0704400941502f5032605d8b04809704440648093017616e42a0800d04ae188c9ce80230632031414c879b0aae395c02588ff21c9044600681510126003436a960715f10326049800d0042) (q (ReplayFast.packedGroup 6 0x3401886d50db2010401c804b073e0e5402c8e188097003401c86d900621b5402c804a808300c436a86d9009a386c02080598ab6133a020c6d90daa133c0018de90db21b5c00680591c2e0d141e68c7900f209040204059806215746da85411c3200740018de901b21a1c1f7913d0fea0b0c700404d8dae1b6438a800d006200741cc804d00b610cc2ae805f0ebe388c1fb806100b2371a030c6d7142101666db80031bd60074343824100b2380a02fcdb7000637ac36b86d9068a35c463c8d8d1b8e053c1d48e0280b71b6400683990e6e0136018801d0d7e1b0c7148e31086601342538025164d013600e803b8d321afc39540318d7e1b0c01d8031094100e657783a10736382a018c039003a10cc02f801d0072003401d804d00621a6402d840500c21b5c36a90ec80c31a1c36a86d9071e16e434780d91c660b1c7024031806238c2026c05f007600e400e868700061c5c36b86d90e2a0f5c8938343061e35c463c804d00ba033c0308d771b1e38ec100827f21fa36e202fc03b001a00e400e80030dae1b646f6839b00ce37a41a18433009a018202ec24100ba17646e6405b8072007436a86d900b63eac717405b801a00e400e86d907420e6c7088e1d1c6a0f5c2028d6d1f0e10cc6bc805d0536208201dc0391c12007201cc03b0072007400187150d562dfc34386bf0daa1b64361937500be01d40068399073e01bc39384a11c3a37a426783f30a82380402d842680eb000c5bf8e29092238640068e2b07fa37dc0018deb26ea1c5c36b86d50db20e542678e0d0ada2e6c9618ddb1c0608fc141819f1dba4ea2037ce0f0922012a02fcda311f20034393839f1b3d016e3fa82850155012e70583991c1900ee095801d00061c543558b7f0dae1b5447c85d10bfd00e638b84ad0ad2008e36a86d90d1d007600186d70daa022436a805f010e016c02580230dae00ec00e86031c59007600193750e2a1b5c10489bb03ae0074748803f0b721c5c36c8075011a01bc01c81251b06197c0d187fb0ba2362a046c7470e9e47a43da95e7054e0a046e840758dae1b5430195ec80bf012c03a86d70daa017a03ac00300e902263018dee80bf08fc02f4087810e499401181e7271e014c38a871707d5021e001803b00eb57e46f7403b8daa012c36b803b00bf180c6ef403b80b61b54025805d007e021c01d85b900461b5caf4879523d21d543a3894d00ea180c716805f03c23d32043c5b90096008c6de8dc70ff61a246e28dcd0ba2373a02ec05d048208fc6de405d800636fc11e8dd280b7012c01180030dae1b542fd8def1c5a377c11f803f0d12016c71b404b8046000c36b86d50e2a084c02e85fb296237bc716804b1b9a09dc12081c916c22d745ad868904b5012e00186d70e2a07940254079abfa371a03ac0230dae1b5430195f680bb1b5436b805d0046180c03c405d80ea008c2ec85e11c5a38dc344803f048237f46e695ed00ba381c6d3819b057d01e6afb800c80eb000c6f785d90006008c6f58de90732003202fcdcd000637bc0448d7a8047008cafc8dfd00061b5440e92688083000c6f48e01240635ca011c0410dae1b5402f8023001a000c36a86d90e2a0e841cd8e0b07ae09f45fa4041abf20102033c0030742379a030c00d0db2299460640419c621c5c38a800d00625774028845d0cbd008e020802280bb000c36b871503ca0bbca3d804b93760822011c00d2bf204ccafc800d00061b5c35f8715080a37bc01880d91c620824508838f0912124471a8da7033a008c2f08ddf047e012c1fc8e27078e09e4396899e80970a0c0b94023833a000c6f780d90e2e1b0435f87151c6e179c1438401004602b432f9153028a0c02020c05300061b5c38a8209271e0f5c0a640318742384a011c04f0855000e030804100061b5c36086d500ba01840118031009604fc00186d70daa0e3430186a5120e240a030c02300621b1402086bf05f60cb402580030e2e1b0436a86d90bd6124424e856b0d1e38c202ece7b0d36180a025c0410062000c36295b0808300c401180030d8a1b0c02085d30bb20184025872900ce01746ca81451afe1b5c36a86d9001a180c2aa86a51e8d017636a86d901ae05246d08da91b3a0ffc149819104b21e1c02e81b68097010401880230dae1b54177804b1b820464104404b80620bbc01180030082174caa486d70daa07e408c860302da012c16840618062084c15086d500c205bc0ef879f0459019e196942a80c3010401186d70daa046404e405d8a82133a020c03105be008c6fe832d05de381c6dd8da70322052409b87730f1634ba018c6d700820824018922d1fa6008c36a830d1b82027403082971e8a01740748db280bb1c5c38a814f0292029c8f08d9a8083008c36b86d502322b7a018c6d5061a010400686a50d36008cae986d702b6082436a86d91b8237fc6fb81c911862fb425a8df90062008c36b815b0412370415e85df01b612246fd871f1be101066fe86d50619008e03386d50dae180c7f440038dae1b5401185fb20be37f41968dbb1c0e064436a800304da008c360871500f20ac404680c72b4601d4254805d1c6e30440438d7b1b9a010406880910c8e194c6b440918526484a046d05f000601e401195d30d7e1b1478f809527a201d203cc6d70daa0f9a03ac6d50ac21cf471b40038046000c03a80910d82) (ReplayFast.packedGroup 6 0x400a055c00302e9029e0018d2a814b000c11040a380063e6204ec0030a4502560018c768127000c89b408d8006277a03ec0031ff9018e0018c0880c3000cadf404980061b4a023c00310a1005e00195708027002c00f86fd002e004c030804680271bf400f80650092002c009800d061a005c2d78691099e520c54b873f01ea3522030c691099d005e37e830d001a005c00584c1096a29949f28a008027003400984c103bd004e005804903f2019400f86fd001a00fc00980610d2228b4382886f0f72018c43b8829006e107c0a7855280c727a45db4013a1021a4418680c302460a54009406180e2018436e86e117850186038826b0d2228f40308a30802f007c00b85390259005e0058071002e01240fc803d011a3ffa00bd0db001702740248065003e1bf4006863906e2141c23a800b002e018c8c7846f061a03dc30091ad2145002e0018371131e160c300800b1f7205a437b95308017002c1b8830d08ea00347ca809501262a5c03e887a813b000c00f863926bd0256001961922ae112c0bf4049803e18e402480918a1601d6001871a8093007c032800d0092000c2c1937d00e2119c1b683570c72412cb02853900762aec56584b5247a21bc855880321420242024c01f00921eac43486fd00ca1802024c01f001a012425a80650dfa18e44cc8357013e19d41ba80950e0a21bc4019253008213f43488ff508c610f45a080f68093003400f80490d222992024c0651622007c0068065013e1bf431c899906ae01d458a80030c72012420f910f006d01d6587809f189a1c0443687c310de200c25a8b4315b22d1c55682cd0d222ca4497846308d601d42218441022e07ec11e82b2812b027c00f80650dfa18046258fc90ae60254380887510da20fc3e18b4315b22d1c5568b3b2a46466438f924c812b027c62587011f46019437e801f0c7226643008fc90d9e027c625800d012a1a4405180a50542027413e40a58f8a4f8c20f854e814700fc56d8b4b06fe2cf204ec3dd27a5025604f8c4b0e0221bc422869100e501fe27e804080e735f456291711fbd0196032801f017a345464a800d08e6299403f86bd06ae0094039870480ff007c03280bd1a2a32540068473153629940388c4b0dfe21d441f8ac515962b0c1bf8ab480e721bc4018a650129019600f8195003e160c68a8071192a00342398a650c6601942f8807f0dfe027407d804115762b2c0398abe813b003400f84731a2a299403285f1192a01fc37f886f10060d5c01280958082494c55d4065803e063400f8d15001a11cc53280650c7e01c4625898f06ae11cca038703008221bc436880322160252032c5830c6604140328e7c812b01c492980372afa2fda049c00d061a2a5c08687e88123494c020408d8dba1b8461c401f801e004600f8bcd20c6007c00686fd00e204b46328147179a12d400880910082063c437401f811a007c46180191582305c36e8a3317da4bbc02084db0a6d007e461808d0dfa007c0898ac0803f230c00f808d001a34b400c88c30082305c5608c050a5a43dc609401f9186023400f8537158102468d38c46803f023400184fb0e36113400f8825038e058c1e894ca811b021c00c88c316720034048804f010e023446180930082029400684bb166a107c02490e11665024e25d91a710da442c461890521ee55f420c863f11962cd2048c04f010e230c592408d91862c94532801911862ce48d38877105218f4044804113a643dc0d693d916690226001919a810f000cb03407980064caa020c0030082581c29190b517f501de19187cd030901d636e870110da442c289887710521f0c43a874110de1ee420f84bb13d233fc9f191bb0aa6192c38f827301e6050c111406f800615ea033d23d10da442c43a87410dba22dca4e93f928720c8418f82ac80c31b7491e886d2216144c43b88290976107c86b91bb27c6154c325851501ba05ca02fc0152476409c16793f32a964214608816103de10d202ec63f0c8a0a7a02dc00313c101661ae800c80af1404154911a809f000c888404d8b2203aa025c6f3135501060258b2115ca280c55e8041009a2a94003800d163207fc256880b20c60762026c00715a6236c010863b232e2c7c11b8aa50a722c7432182e10ac22c6c02b8111043a1c34836404b80822af40ed8b19009614e458e404b957a01040ed8b19032a2c7c5728019046e2b4c37086430e0221d43a0800d19fe1a4458b404195ca02c410a8b1d1642012c00c8041046d012e58c8ae5003201b411b8b1d0dba15dc9628aa480832af4116886f108a0b3c8b880e1163500ee12e82d5062900e616f80e28063000c31e96070e36140c592402380060b3c37a93f300ee1b4a00ecfd1006d000e0018023006200341cd83a3003a10cc70c400380620034011801d0866000c38a8b7f0d561c9caf54023804600c601880030dae1b6401c8411007601046f68e0f1e4e0d0c892849d1aee35c463c8da51b1e01741ac4041891200c201dc0390062000c01d84891bd900ee01c800d073e0104018801d00061c5c36b86d90e2a0c3c21984891c62127401d804b138e0f1c3cd85b90bb235dc6ee823f01a637242f6804f072220840988de2809700c401c800d073e010400e84891c6212746d286991c66036436b86d51c4a17fc1fd85b90bb237748908e04808300c42448e288073))) (q (ReplayFast.packedGroup 6 0x24610400b801207d485a80be80130024007801f01621bf4167800b1f823e9a007d0b5001e006400586fd0022011430040118012003c4c78e7d003242dc2c18ff32c0a02dc009400f801e0044004800f01622ba200ccab700120064058806480332b1c0608acb0d0e002c004800f15821a442c18ac3157e428401c924c8017003c0058019002100c62c4947b046219c47704019859e002400c858900fa345c37c8049087a00242c4862f008201c4116886d221621bc409800b001e021c59c88a90061008e2c48083016a031412887d48033002431785890016345c007807d0df2012421e8019004601bc5604023801e301200cc0090c5e16240208071045a002c0079161182d002e34880090c5a5814009800d045a21bc4098f8b0df20b7c2c485b9001639f44c7810506de299444f8171016e183c0538063188a498c0eb822f015e10f44518041074e3e8483a906709be0a246a0400b8012004c7c5858900163fcc00c85d103da3e2cb02803308d203ac8444019809a3c82005c0130016042400480130dfa0894188400b801218b42c489e50be255ec082826f24c5002600980190046002c00482cf0b02038403e81d480134fcc16793392a9601dc01e801900160024a58807300aa1b1c181940723cd01ce116886f108a079c0398205020e2c0202ac6fd00a901de00c81f70015019e20f800c807b002c64a800b0012008c045822d10da442c00c80b3004a27940208ac515962afc6408ac28047008c00c800b017a3a0a011c0090016008c01e9081025a03845798aed0f8e2baa01ec00b00460024096822d10de211407082cf191900e6288804080473a0c00cc6910017002c00c800f1581002e00580090032003c59c400b8032002c0078b32801700640078023166a48f4436910b10ea1d0436e801900161bf48be949d27f2190c45b82a505460fcc0cf806706460b7c87580388047008c2818060804700640078b250032008c91e88771052003c01e861d0c7e01dc8318b0a80ef003c258855115d100f628880c2804748f4436910b10ea1d0436e800b0046007c16f803d22fa52749fc88b70a2a01da033c7cb015900f600c800f1669008e00c800f16490066005800f00f2006401186dd247a21bc43a886d10261d04885801f05be00f4033954b2b5a0554020807b011234d48be949d27f222dc28c8077854601da044c811279a190c05c407ba47a21bc409800f1a664f348318cf680cf01e400c801f002a00f602794d300bd008e03c8009001e00f40118011001e013c69c80411aaa08b443780bb019633f201ec00f0012305a011d5ad003d0066004800f19161b7403c812d045a21b488588750e820b7c007800b190a321ca4e93f9116e45f4151809880130064007802300e200f4004885317990026038802300321bf48318008807b00f4011c07120c6030404f807100321bf4167960f062e058461780230622474a01ec00f01f1002e03d803d00162d9201ec00b00322d42005c03d00ce42d403d8ab300e24f74005403d80ce01ec044800b059e0b4c7e0803d17561bd4840835b020500f6044800b045a21d43a0806705a6003405e803f007a3b0c8408aaa8113019c03d9081011101ee033940700ce01ec36e803d0082144404880bd011a00fa048c0410a22390431f82e70e8901ee01e854100f6010429b8a9a80f700f4173807b007a14440338541234e241443f874510de21dc20c83f50c7e0a4c409882913a6037c0c88091074e136426e844702ae47b40564091a2f63c8400a8aa280f700f403386390962469c43788771006204c41480a11535019e01e800f019a01ec5d08091007e019c02090f70019019e0078aa900f62e84048803f165e56b45ce806716d101ee01e8541001e1bf400c807108b6007c0858d15173a01ec00440cd85ce00f2048c00f00f22aa2044c071156501b630b804080ab18047e4403d801e00f45ca804f16b500f685a8691154d00d6aa584fb249e06840da400f80aa1bf4007863d045a21bc436880322160034044807100da016c0128a650082412401a803d0572338c5c6806914e100f6a87803c8113418c02a406d80aa18f40488055009e18f49b1807100aa18f404482291bb2431413a806d14150226007822d10de0bc40ff8aa7001e08b443782f103fe2a8c007822d10de200c02a863d1c720222065c4b1031d02368dd800c80ab0154046809d15890236036808c80ab0234461822d10de20bc00c859529aa036c02a808d118608b4437882f29aa21141679171013a07ac7354055804a0234461822d10da442c4378845105e0b7c00c80cb00aa15dca6a8fdd0dba190c45784e9116e0d84286819f03c60e9c39d843d09a6401c0204055811a230c02a893300be2b1202ac08d00aa230a044c0890081032e04688c3045a21bc417862929aa015460f408d956e07d40658ab70a0a165437e808c8197032c0388bd5156e2f1c0078bcb1d0608b41678897165e0102065c5950dfa345400440c9823a36aa063c4cb000d02360468008817f2cdc60a804f017e34da061c025008102fe2a080468177116c03dc0b920c601ec67e86430176005e00b8040817701ec67e80370a22187467d821518c902e605c906319f102e605c909d18d6427416782151a1a08b4070801910de3404a3e8d0e8173354c84e8d068007000c86340af8006) (q (ReplayFast.packedGroup 6 0x1c341258053000606ac091803507a601640028ef31e460364157875a8017002c0018027001a011c500400d80d2002c0018027008e2a8a005c00b022a003c02d800c801f00240058001022a077c001805b022e1a1c003870d060a1c2c31e8087279e007446b804300fe10fc00b952b0f5a25ac00c8a0b0076095c007802300622a0c4dd94412c26018487485ef065a0f3c288818b122224244558e96803300240ef81ff000e12b402c835e802f002400083050006021c02182cd11ae077c29c82e114163fdc50486e729fd002e0088087003200440048007095a005c63d88031046201c3a0804f012601fc0048007095a01a455380670aa6152c3458693036206bc287800a802f10fc00b40198022021c004800103be0c14003870d095a000c09189fb11360b343df8a0705c20cec7fb8ef08023009c006804700d22a6a006c04713f100060088009002a0034034821502723fdc0004011802a00345558015002200fc10c8a9a8023005400181ab0246003402586871e0e17f454d8ab3038a1914784400d80122d5c0068029007d003600a8003001a004400c801f1545006600680151536013c55340118012003451b80151551003600681ff002200240ff8a3700120054a788b24802300240fc8a37009600540338011104e1d0456086930d16440415086430aae2cca008c00900ce001c2568553035a0cca006c009000e12b400d801100ce0034178801880230044006c009003653dc51b804b002a000c0918ed1041229ac00685d100d224347848c2b15110046004801b042a005400384ad0006004441a883710121f044f482dd0d761192008c009003628dc00a8007095a000c008803702463b44027820880370054001805b003a00ac00480670006085451b8015005a007c9d18abb161e2b4448686e50c7e006c8ba402d800654aa015c009146e000c02580151672007c58a4029802a01a45064027818e002200fc00900ce001c2568059286e00664118790802b002400384cb008d004e1ea83d300e900468c487be80170a1c0b940098112002400580628013004c01480850012002c00c802b007a012400a8011003e095c318805d005a0adc019890d1eda009c18c827b02aa01040fc88110f6e27a2016c085002a00ac0088257004e492a015c04f010900560148015001600e2014c07d0099006e286851100d9004e0058065009a012c004830c801f18c403c80fd00e900360068efe80130b3c10a800b2a964fcc05880290df20024134801b00ea1cb439590bf010202aca9085db020d002610a800b00520114b0793f3059e02c41298245002600242c080a8801301dc004800e805308549f9800b2a960b3c00b94b10df6041c18181a72a41006e9f982532c1e0b3c00d820d0b02025200dc01b27e607e4043824500260814007c0770052003a008c01b0026021c00f8073007a00acaa581550006004403880171d365052015c087007a003c043801f0032019c2738016805301cc41c402784ae22ca00dc0870099000e8318003010900560098084800713240038003060e46e2001c0150422418c0158051005a0054001802929ba00bc08d94d306dd000e00d802b00a2418c22580030e3211fc03d811e8007112c83186fb002a00ac00d800312f200a42da8587004d014600a86fb20c6112c0019140803700a44bc801a805700542258377019201ba014d06300a9005683180150a1202242648007156d009e9f980b10052416412f4015a0c6009c49680830112446c017844b20c6014408d80150106022488d802f1906218c37d955d1a2a17f2013d06300ae020c044911b00a2132400386fb0896009c017811b005500561be81cb002900ae74182cf0149009e015802680af0224041809d00ad0226831808580160192041d0631e6a019479a800a80df418c032400b808e002c317806e8017021c005407d810e0152006c00d1e01017e31b807c80b7016c4e0804f1bad016e087805b038e141486c856d07b601ba02dc10f038e016c0418085091a01c475f804f29a6017c18640858996020e0e3833521b21ec40e38505030606a421680e727ca001c7b9400d872a0032034c069001901060b3804081031394020405f8162017a03ec085002500be028802e80f73b140804045a69a011203cc025011d01869f990b880a758240094045804a438a019c68705c5009603c832b0066476401286f300a61cb2019c03301020b02019c061008a00cc37a86e90026051a019c72b00c21a64019867c80c301f4030807b0c6e1a9c33486af2b4625ca03ec07d00b601ec3748235005901f631a805b00f608d4741807b0d5e07f411a91d90e5a0af493580f080f7568c03d86f303f901ee9358cca80c30594a71405381461caa019c0bd29c63a44508809b024e00cc04b805307c5004e0278012806b18dc1ec8074802700d4006808b00ee18dc03884cf0d1e01d40438063024601a4009901906ba07e40c98f16806b214c030905b0069018615c80ef00c100d6030808b27e6552c12793d9006a45640d08382801300245584077801202fa02ec00900b900b6004802c80e700240944071801205ba032c0091591018e0048d6680ab00245e9404d80122bc2024c00911d900f60048b2c807300245a4401f80122d3200cc00915b9004e0048b8a80230024589400f801e021c0048b44801f) (ReplayFast.packedGroup 3 0xc043800500d20002001c00300d2001a002c003010e0012000c00113f9001e0008a28800b000454f400396a200060048001000600540918005000e1c3418284ad0022002c00b802500be4edc02982b9001a00dc31f800f132e010c6ec86e500fe3fac194400b801200440008003002a048c002800b000e1c3400c802104964edc15c800d0026003c4cb952b022e045402c905500d6423200cc005001600a200bc003002a002c588400f80120004182880e801b002415c800700021c34002830521e62d7a002c009001600fc9118009001600fc0108aa91536000c55180090002002c01f82b9000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41933 : (runProg 6 (evenMask 217) (s41933,get4 s41933 0) p41933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h76 h84 h90 h93 h95 h100 h102 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41933 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,Z7517,(R u1 Z4 1)⟩,⟨(R Z887 u22 22),(R (R Z4741 u14 14) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1997 7),(R Z5290 u22 22),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6574 u95 95),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R (R Z7695 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4885 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,(R Z5636 u32 32),Z2188,Z2188⟩,⟨Z2875,(R (R Z6999 u28 28) u52 52),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z421 65),(R Z4150 u84 84),(R Z7852 u52 52),(R u65 Z421 65)⟩,⟨(R Z1392 u95 95),(R (R Z4999 u14 14) u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2386 126),Z5780,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7130 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4504 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R Z5136 u84 84) u100 100),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u121 Z2535 121),Z6114,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3446,(R Z7258 u95 95),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7559 u52 52),(R u65 Z25 65)⟩,⟨Z932,(R (R Z4765 u76 76) u84 84),Z932,Z932⟩,⟨Z2048,(R Z5308 u22 22),Z2048,Z2048⟩,⟨(R Z2766 u125 125),Z6650,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3990 u76 76),(R Z7744 u28 28),(R u7 Z305 7)⟩,⟨Z1182,(R (R (R Z4909 u14 14) u84 84) u100 100),Z1182,Z1182⟩,⟨(R u107 Z2236 107),(R Z5668 u100 100),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2917,Z7042,Z2917,Z2917⟩⟩,⟨⟨(R Z488 u76 76),(R Z4222 u22 22),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1572,(R Z5034 u14 14),Z1572,Z1572⟩,⟨Z2429,Z5829,Z2429,Z2429⟩,⟨(R (R Z3232 u61 61) u64 64),Z7153,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4583,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u4 Z1833 4),(R Z5182 u84 84),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6206,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3515,(R Z7288 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3791,(R Z7593 u28 28),(R u1 Z41 1)⟩,⟨(R u4 Z982 4),(R (R Z4801 u76 76) u100 100),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2091 57),(R Z5452 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2826,Z6888,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),(R Z4044 u76 76),(R (R Z7768 u28 28) u52 52),(R u71 Z328 71)⟩,⟨(R Z1230 u84 84),(R (R Z4931 u14 14) u22 22),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2262,(R Z5694 u100 100),Z2262,Z2262⟩,⟨(R u121 Z2951 121),Z7074,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4319 u32 32),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1677 1),(R Z5050 u14 14),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2454,Z5848,Z2454,Z2454⟩,⟨Z3335,Z7183,Z3335,Z3335⟩⟩,⟨⟨Z794,Z4666,Z794,Z794⟩,⟨(R u102 Z1951 102),(R Z5220 u22 22),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2632,(R Z6362 u28 28),Z2632,Z2632⟩,⟨Z3570,Z7416,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3831,Z7623,(R u4 Z156 4)⟩,⟨Z1103,(R (R Z4847 u76 76) u100 100),Z1103,Z1103⟩,⟨Z2151,(R Z5609 u32 32),Z2151,Z2151⟩,⟨Z2854,Z6912,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z344 7),(R Z4099 u14 14),Z7812,(R u7 Z344 7)⟩,⟨Z1353,(R (R (R Z4979 u14 14) u32 32) u100 100),Z1353,Z1353⟩,⟨(R Z2321 u61 61),Z5764,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z3022 57),Z7096,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4459 u32 32),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1732,(R (R Z5070 u22 22) u84 84),Z1732,Z1732⟩,⟨Z2491,Z5867,Z2491,Z2491⟩,⟨Z3384,Z7219,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z827 1),Z4710,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1971 102),(R (R Z5254 u22 22) u100 100),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2658,Z6446,Z2658,Z2658⟩,⟨Z3645,Z7465,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R Z7523 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4746 u14 14) u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z5294 u22 22),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2732,(R Z6598 u95 95),Z2732,Z2732⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3885,Z7707,(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1141 7),(R Z4890 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2220 107),(R Z5641 u32 32),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z2888,Z7016,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R Z4174 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5014 u14 14),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z5784,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3106,(R Z7136 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R Z704 u94 94),(R Z4511 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5154 u84 84),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R u121 Z2544 121),Z6138,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3470,Z7268,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z7565,(R u65 Z29 65)⟩,⟨(R Z942 u3 3),(R (R (R Z4771 u22 22) u32 32) u76 76),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2055,(R (R Z5431 u32 32) u100 100),Z2055,Z2055⟩,⟨(R Z2771 u125 125),Z6674,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4010 u76 76),(R Z7749 u28 28),(R u7 Z315 7)⟩,⟨(R Z1205 u22 22),(R (R Z4915 u14 14) u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u107 Z2240 107),(R Z5681 u100 100),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2926 u128 128),Z7048,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4230 u22 22),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1578 u32 32),(R Z5038 u14 14),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u107 Z2433 107),Z5834,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7157,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4627,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1893 u38 38),(R Z5187 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2596,Z6230,Z2596,Z2596⟩,⟨Z3522,Z7372,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R Z7598 u95 95),(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),(R (R Z4828 u32 32) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2105 u43 43),Z5501,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z2833,(R Z6892 u95 95),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4055 u14 14) u22 22),(R Z7778 u95 95),(R u71 Z332 71)⟩,⟨(R Z1234 u84 84),(R (R Z4935 u14 14) u22 22),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2271 107),(R Z5698 u100 100),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z2956 121),Z7079,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4355,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1695 65),(R Z5054 u14 14),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z5852,Z2472,Z2472⟩,⟨Z3352,Z7197,Z3352,Z3352⟩⟩,⟨⟨Z804,Z4679,Z804,Z804⟩,⟨(R u102 Z1955 102),(R (R Z5239 u22 22) u32 32),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2640,Z6386,Z2640,Z2640⟩,⟨Z3609,Z7436,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3840,Z7629,(R u4 Z161 4)⟩,⟨Z1109,(R Z4863 u76 76),Z1109,Z1109⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5613 u32 32),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2859,Z6925,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z368 71),(R Z4114 u14 14),(R Z7817 u52 52),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R (R Z4985 u14 14) u32 32),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,Z5768,Z2332,Z2332⟩,⟨(R u121 Z3045 121),Z7101,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4476 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1738 u38 38),(R Z5096 u84 84),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2501 u128 128),Z5872,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3390,Z7224,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),Z4718,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1975 102),(R Z5269 u22 22),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2662,Z6506,Z2662,Z2662⟩,⟨Z3656,(R Z7472 u52 52),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,Z7539,(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4750 u14 14) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z5299 u22 22),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6618,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z288 102),Z3915,Z7714,(R u102 Z288 102)⟩,⟨(R u7 Z1148 7),(R Z4896 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2224 107),(R Z5647 u32 32),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7020 u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4182 u84 84),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5018 u14 14),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2404,Z5788,Z2404,Z2404⟩,⟨(R Z3119 u128 128),Z7145,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4563,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z5170 u84 84),Z1819,Z1819⟩,⟨(R u121 Z2551 121),(R Z6162 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3495,Z7273,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z7583,(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R (R Z4777 u22 22) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2064,(R Z5438 u32 32),Z2064,Z2064⟩,⟨(R u126 Z2807 126),(R Z6694 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4023 u76 76),(R Z7753 u28 28),(R u71 Z319 71)⟩,⟨Z1210,(R (R Z4919 u14 14) u84 84),Z1210,Z1210⟩,⟨Z2254,(R Z5686 u100 100),Z2254,Z2254⟩,⟨(R u57 Z2939 57),Z7055,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4239 u22 22),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5042 u14 14),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u107 Z2438 107),Z5838,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R (R Z3263 u95 95) u125 125),Z7164,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z776,Z4639,Z776,Z776⟩,⟨(R u102 Z1899 102),(R Z5192 u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2607,Z6294,Z2607,Z2607⟩,⟨Z3546,Z7398,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3822,Z7608,(R u65 Z70 65)⟩,⟨Z1053,(R (R Z4836 u32 32) u76 76),Z1053,Z1053⟩,⟨(R u121 Z2119 121),(R (R Z5590 u32 32) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2839,Z6896,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4076 u14 14) u100 100),Z7798,(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z4956 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z5702 u100 100),Z2295,Z2295⟩,⟨(R u121 Z2963 121),(R Z7085 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4422 u32 32) u100 100),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1703 65),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2479 u64 64),Z5856,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3359,(R Z7206 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z808,Z4691,Z808,Z808⟩,⟨(R u102 Z1960 102),(R (R Z5244 u22 22) u32 32),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2645,Z6402,Z2645,Z2645⟩,⟨Z3613,(R Z7448 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3860,(R Z7645 u28 28),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1118,(R Z4867 u76 76),Z1118,Z1118⟩,⟨Z2171,(R Z5625 u32 32),Z2171,Z2171⟩,⟨Z2864,Z6954,Z2864,Z2864⟩⟩,⟨⟨Z387,(R (R Z4123 u22 22) u84 84),Z7827,Z387⟩,⟨Z1376,(R (R Z4989 u14 14) u32 32),Z1376,Z1376⟩,⟨(R Z2342 u125 125),Z5772,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 Z3055 121),(R Z7105 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z682,(R Z4487 u100 100),Z682,Z682⟩,⟨(R u102 Z1755 102),(R (R Z5119 u32 32) u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2506 u128 128),(R Z6066 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3424,Z7241,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),Z4727,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),(R Z5273 u22 22),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2693,(R (R Z6534 u28 28) u95 95),Z2693,Z2693⟩,⟨Z3668,(R Z7491 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z7548,(R u65 Z20 65)⟩,⟨Z922,(R (R Z4758 u76 76) u84 84),Z922,Z922⟩,⟨Z2030,(R Z5303 u22 22),Z2030,Z2030⟩,⟨Z2755,Z6634,Z2755,Z2755⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z3975 u14 14) u76 76),(R (R Z7736 u28 28) u95 95),(R u102 Z293 102)⟩,⟨(R u71 Z1165 71),(R Z4903 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2230 107),(R Z5652 u32 32),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2910,Z7035,Z2910,Z2910⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4203 u22 22) u32 32),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R Z5030 u14 14),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2417,Z5821,Z2417,Z2417⟩,⟨(R u126 Z3207 126),Z7149,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4574,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u4 Z1825 4),(R Z5175 u84 84),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6190,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,(R Z7589 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,(R (R Z4781 u22 22) u76 76),Z969,Z969⟩,⟨Z2076,(R Z5442 u32 32),Z2076,Z2076⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6884,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4034 u76 76),(R Z7760 u28 28),(R u71 Z324 71)⟩,⟨Z1223,(R (R (R Z4925 u14 14) u22 22) u100 100),Z1223,Z1223⟩,⟨Z2258,(R Z5690 u100 100),Z2258,Z2258⟩,⟨(R u57 Z2946 57),Z7068,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4247 u22 22),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1659,(R Z5046 u14 14),Z1659,Z1659⟩,⟨Z2443,Z5842,Z2443,Z2443⟩,⟨Z3321,(R Z7170 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R Z783 u32 32),Z4647,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u102 Z1905 102),(R Z5214 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2613,Z6334,Z2613,Z2613⟩,⟨Z3564,(R Z7409 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,Z7612,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z4842 u76 76) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2126 121),(R (R Z5594 u32 32) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2850,Z6900,Z2850,Z2850⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4091 u14 14),Z7804,(R u7 (R u4 Z340 4) 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z4962 u14 14),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5706 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7091,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4439 u32 32),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1714,(R (R Z5066 u22 22) u84 84),Z1714,Z1714⟩,⟨Z2484,Z5863,Z2484,Z2484⟩,⟨Z3376,Z7211,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1965 102),(R (R Z5250 u22 22) u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2649,Z6422,Z2649,Z2649⟩,⟨Z3635,(R (R Z7459 u52 52) u95 95),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R Z7690 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4881 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2183,(R Z5630 u32 32),Z2183,Z2183⟩,⟨Z2869,Z6966,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4138 u32 32) u84 84),(R Z7844 u52 52),(R u1 Z401 1)⟩,⟨(R Z1388 u95 95),(R (R Z4995 u14 14) u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2377 126),Z5776,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u121 Z3059 121),Z7123,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z689,(R Z4495 u100 100),Z689,Z689⟩,⟨(R Z1762 u100 100),(R (R Z5125 u32 32) u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2515 57),Z6090,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3430,(R Z7249 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z864,(R (R (R Z4734 u14 14) u22 22) u76 76),Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z5285 u22 22),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2713 u100 100),(R Z6554 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3691,Z7498,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z7518,(R u1 Z5 1)⟩,⟨Z897,(R (R Z4743 u14 14) u76 76),Z897,Z897⟩,⟨(R u71 Z2007 71),(R Z5291 u22 22),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6582 u95 95),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R Z7696 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4886 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2216 107),(R Z5637 u32 32),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z2876,Z7009,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z422 65),(R Z4162 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1393 u95 95),(R (R Z5000 u14 14) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5781,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7132 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4506 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1788 u3 3),(R (R Z5137 u84 84) u100 100),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2538 121),Z6118,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3447,Z7265,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,Z7560,(R u65 Z26 65)⟩,⟨Z935,(R (R Z4766 u76 76) u84 84),Z935,Z935⟩,⟨(R Z2052 u38 38),(R Z5309 u22 22),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2767 u125 125),Z6654,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3998 u32 32) u76 76),(R (R Z7746 u28 28) u52 52),(R u7 Z306 7)⟩,⟨Z1189,(R (R Z4911 u14 14) u84 84),Z1189,Z1189⟩,⟨(R u107 Z2237 107),(R Z5669 u100 100),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2920,(R Z7043 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4223 u22 22),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5035 u14 14),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2430,Z5830,Z2430,Z2430⟩,⟨(R (R Z3233 u61 61) u64 64),Z7154,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4586,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u4 Z1836 4),(R Z5183 u84 84),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2587,Z6214,Z2587,Z2587⟩,⟨Z3517,(R Z7290 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R Z7594 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4807 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2093 57),(R Z5453 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2827,Z6889,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z329 71),(R Z4046 u76 76),(R Z7769 u95 95),(R u71 Z329 71)⟩,⟨(R Z1231 u84 84),(R (R Z4932 u14 14) u22 22),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2264 u43 43),(R Z5695 u100 100),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u121 Z2952 121),Z7075,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z547,(R Z4322 u100 100),Z547,Z547⟩,⟨(R u65 Z1689 65),(R Z5051 u14 14),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z5849,Z2459,Z2459⟩,⟨Z3337,(R Z7192 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z798,Z4667,Z798,Z798⟩,⟨(R u102 Z1952 102),(R Z5221 u22 22),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2633,(R Z6366 u95 95),Z2633,Z2633⟩,⟨Z3572,Z7418,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3833,(R Z7625 u52 52),(R u4 Z158 4)⟩,⟨Z1105,(R (R Z4848 u76 76) u100 100),Z1105,Z1105⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5610 u32 32),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2855,Z6917,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z362 71),(R Z4103 u14 14),(R Z7813 u52 52),(R u71 Z362 71)⟩,⟨Z1358,(R (R Z4981 u14 14) u32 32),Z1358,Z1358⟩,⟨Z2323,Z5765,Z2323,Z2323⟩,⟨(R u57 Z3029 57),(R Z7097 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4463 u32 32),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1734 u38 38),(R (R Z5071 u22 22) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2493,Z5868,Z2493,Z2493⟩,⟨Z3385,Z7220,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z828 1),Z4711,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1972 102),(R (R Z5255 u22 22) u100 100),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2659,(R Z6454 u28 28),Z2659,Z2659⟩,⟨Z3647,(R Z7466 u52 52),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3715,(R Z7526 u28 28),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R (R Z4747 u14 14) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5295 u22 22),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2735,Z6602,Z2735,Z2735⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z3895 u76 76),Z7708,(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1143 7),(R Z4891 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2221 107),(R Z5642 u32 32),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7017,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4176 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5015 u14 14),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5785,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3107,(R Z7138 u95 95),Z3107,Z3107⟩⟩,⟨⟨Z705,Z4559,Z705,Z705⟩,⟨(R u107 Z1805 107),(R Z5155 u84 84),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2547 121),Z6142,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3471,Z7269,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7568 u28 28),(R u65 Z30 65)⟩,⟨(R Z943 u3 3),(R (R (R Z4772 u22 22) u76 76) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z2056 u38 38),(R Z5433 u32 32),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u126 Z2800 126),Z6678,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4018 u76 76),(R Z7750 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z4916 u14 14) u84 84),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u107 Z2241 107),(R Z5682 u100 100),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2928 u128 128),Z7049,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z493,(R Z4231 u22 22),Z493,Z493⟩,⟨(R Z1579 u29 29),(R Z5039 u14 14),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2434 107),Z5835,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7158,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4631,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1894 u38 38),(R Z5189 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2598,Z6246,Z2598,Z2598⟩,⟨Z3524,(R Z7381 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,(R Z7601 u95 95),(R u65 Z67 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z4831 u32 32) u76 76),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5502,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2834,Z6893,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4070 u14 14) u32 32),(R (R Z7780 u52 52) u95 95),(R u71 Z333 71)⟩,⟨Z1235,(R (R Z4936 u14 14) u22 22),Z1235,Z1235⟩,⟨(R u107 Z2274 107),(R Z5699 u100 100),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 Z2957 121),(R Z7080 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z553,Z4358,Z553,Z553⟩,⟨(R u65 Z1698 65),(R Z5055 u14 14),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5853,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3353,Z7198,Z3353,Z3353⟩⟩,⟨⟨(R Z805 u76 76),Z4682,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u102 Z1956 102),(R (R Z5240 u22 22) u32 32),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2642,Z6390,Z2642,Z2642⟩,⟨Z3610,(R Z7442 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3854,(R Z7630 u52 52),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1112,(R Z4864 u76 76),Z1112,Z1112⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5614 u32 32),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2860,Z6927,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z369 71),(R Z4115 u14 14),Z7823,(R u71 Z369 71)⟩,⟨Z1369,(R (R Z4986 u14 14) u32 32),Z1369,Z1369⟩,⟨Z2334,Z5769,Z2334,Z2334⟩,⟨(R u121 Z3046 121),Z7102,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z647,(R Z4482 u100 100),Z647,Z647⟩,⟨(R u102 Z1743 102),(R Z5099 u84 84),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2503 u128 128),Z6030,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3413,(R Z7225 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z847 65),Z4719,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1976 102),(R Z5270 u22 22),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2663,Z6514,Z2663,Z2663⟩,⟨Z3661,Z7479,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,Z7541,(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z4751 u22 22) u76 76) u84 84),Z917,Z917⟩,⟨(R u71 Z2022 71),(R Z5300 u22 22),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6622 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z289 102),(R Z3927 u100 100),(R Z7716 u52 52),(R u102 Z289 102)⟩,⟨(R u7 Z1149 7),(R Z4899 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2225 107),(R Z5648 u32 32),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7029 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4183 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u93 Z1490 93),(R Z5019 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2409,Z5817,Z2409,Z2409⟩,⟨(R Z3120 u128 128),Z7146,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4564,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R Z5171 u84 84),Z1820,Z1820⟩,⟨Z2556,Z6166,Z2556,Z2556⟩,⟨Z3498,Z7274,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z7584,(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z4778 u22 22) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z2070 102),(R Z5439 u32 32),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z2809 126),Z6698,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4026 u76 76),(R Z7754 u28 28),(R u71 Z320 71)⟩,⟨Z1212,(R (R Z4920 u14 14) u84 84),Z1212,Z1212⟩,⟨Z2255,(R Z5687 u100 100),Z2255,Z2255⟩,⟨(R u57 Z2940 57),Z7060,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z4240 u22 22),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5043 u14 14),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u107 Z2439 107),Z5839,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3317,(R Z7165 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4642,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u102 Z1900 102),(R (R Z5209 u22 22) u32 32),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2608,(R Z6310 u28 28),Z2608,Z2608⟩,⟨Z3547,(R Z7402 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7609,(R u65 Z71 65)⟩,⟨(R u93 Z1054 93),(R (R Z4837 u32 32) u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5591 u32 32) u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2842,Z6897,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z337 7),(R Z4082 u14 14),Z7799,(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z4958 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2306,(R Z5703 u100 100),Z2306,Z2306⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7086 u95 95),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4423 u32 32) u100 100),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1704 65),(R (R (R Z5061 u22 22) u84 84) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5857,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3372,Z7207,Z3372,Z3372⟩⟩,⟨⟨(R Z809 u76 76),Z4695,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1961 102),(R (R Z5245 u22 22) u32 32),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2646,Z6406,Z2646,Z2646⟩,⟨Z3620,(R Z7449 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3861,Z7660,(R u4 (R Z166 u3 3) 4)⟩,⟨Z1121,(R Z4877 u76 76),Z1121,Z1121⟩,⟨Z2173,(R Z5626 u32 32),Z2173,Z2173⟩,⟨Z2865,Z6958,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4124 u22 22) u84 84),(R Z7828 u52 52),(R u1 Z389 1)⟩,⟨Z1377,(R (R Z4990 u14 14) u32 32),Z1377,Z1377⟩,⟨(R Z2344 u125 125),Z5773,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7120,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z683,(R Z4490 u100 100),Z683,Z683⟩,⟨(R u102 Z1756 102),(R (R Z5121 u32 32) u84 84),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2507,Z6074,Z2507,Z2507⟩,⟨Z3425,Z7243,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),Z4730,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R Z5274 u22 22),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2694,(R Z6538 u28 28),Z2694,Z2694⟩,⟨Z3670,Z7494,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R Z7550 u52 52),(R u65 Z21 65)⟩,⟨Z924,(R (R Z4761 u76 76) u84 84),Z924,Z924⟩,⟨Z2035,(R Z5305 u22 22),Z2035,Z2035⟩,⟨Z2757,Z6638,Z2757,Z2757⟩⟩,⟨⟨Z294,(R (R Z3976 u14 14) u76 76),(R (R Z7737 u28 28) u95 95),Z294⟩,⟨(R u71 Z1167 71),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2232 107),(R Z5665 u100 100),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2911,Z7038,Z2911,Z2911⟩⟩,⟨⟨Z473,(R (R Z4206 u22 22) u100 100),Z473,Z473⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5031 u14 14),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2423 u43 43),Z5822,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7150 u52 52),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4575,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u4 Z1827 4),(R Z5176 u84 84),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6194 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3505,Z7283,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,(R Z7590 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z971,(R (R Z4782 u22 22) u76 76),Z971,Z971⟩,⟨(R Z2081 u100 100),(R Z5447 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z2816 126),Z6885,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4038 u76 76),(R (R Z7761 u28 28) u52 52),(R u71 Z325 71)⟩,⟨Z1224,(R (R Z4927 u14 14) u22 22),Z1224,Z1224⟩,⟨Z2259,(R Z5691 u100 100),Z2259,Z2259⟩,⟨(R u57 Z2947 57),Z7069,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z531,(R Z4250 u22 22),Z531,Z531⟩,⟨(R u1 Z1663 1),(R Z5047 u14 14),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2444 107),Z5844,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3323,(R Z7172 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4654,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1911,(R Z5215 u22 22),Z1911,Z1911⟩,⟨Z2625,(R Z6342 u52 52),Z2625,Z2625⟩,⟨Z3566,Z7410,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,Z7613,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1064 93),(R (R Z4843 u76 76) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2136,(R (R Z5595 u32 32) u100 100),Z2136,Z2136⟩,⟨Z2851,(R Z6907 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4092 u14 14),Z7808,(R u7 (R u4 Z341 4) 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z4963 u14 14),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5707 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3018,Z7092,Z3018,Z3018⟩⟩,⟨⟨Z626,(R Z4443 u32 32),Z626,Z626⟩,⟨Z1720,(R (R Z5067 u22 22) u84 84),Z1720,Z1720⟩,⟨Z2485,Z5864,Z2485,Z2485⟩,⟨Z3378,Z7212,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z817 1),Z4703,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1966 102),(R (R Z5251 u22 22) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2652,Z6430,Z2652,Z2652⟩,⟨Z3641,Z7461,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R Z7691 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R Z4882 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,(R Z5631 u32 32),Z2185,Z2185⟩,⟨Z2872,Z6985,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4139 u32 32) u84 84),Z7847,(R u1 Z402 1)⟩,⟨(R Z1389 u95 95),(R (R Z4996 u14 14) u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2380 126),Z5777,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7124,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z691,(R Z4498 u100 100),Z691,Z691⟩,⟨Z1765,(R (R Z5131 u84 84) u100 100),Z1765,Z1765⟩,⟨(R u57 Z2516 57),(R Z6094 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3441,(R Z7250 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z4736 u14 14) u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u7 Z1993 7),(R Z5286 u22 22),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2714 u84 84),(R Z6558 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3694,(R Z7499 u52 52),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,Z7519,(R u1 Z6 1)⟩,⟨Z909,(R (R Z4744 u14 14) u76 76),Z909,Z909⟩,⟨(R u71 Z2010 71),(R Z5292 u22 22),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,(R Z6586 u95 95),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R Z7698 u95 95),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4887 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2217 107),(R Z5639 u32 32),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2877,Z7011,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z424 65),(R Z4170 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R (R Z5001 u14 14) u100 100),Z1427,Z1427⟩,⟨(R u126 Z2390 126),Z5782,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7133 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4508 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5150 u84 84),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R u121 Z2541 121),Z6126,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3449,Z7266,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7562 u52 52),(R u65 Z27 65)⟩,⟨(R Z938 u3 3),(R (R Z4767 u76 76) u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z2053 u38 38),(R Z5310 u22 22),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2769 u125 125),Z6658,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4002 u76 76) u100 100),(R Z7747 u28 28),(R u7 Z310 7)⟩,⟨Z1201,(R (R Z4913 u14 14) u84 84),Z1201,Z1201⟩,⟨(R u107 Z2238 107),(R Z5670 u100 100),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2923,Z7045,Z2923,Z2923⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4226 u22 22),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1575 u29 29) u32 32),(R Z5036 u14 14),(R (R Z1575 u29 29) u32 32),(R (R Z1575 u29 29) u32 32)⟩,⟨Z2431,Z5832,Z2431,Z2431⟩,⟨(R (R Z3234 u61 61) u64 64),Z7155,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4587,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1839 u52 52),(R Z5184 u84 84),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2589,Z6218,Z2589,Z2589⟩,⟨Z3519,(R Z7322 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R (R Z7595 u28 28) u52 52),(R u1 Z44 1)⟩,⟨Z1023,(R Z4811 u76 76),Z1023,Z1023⟩,⟨(R u57 Z2100 57),Z5486,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2830,Z6890,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z330 71),(R Z4047 u76 76),(R Z7773 u95 95),(R u71 Z330 71)⟩,⟨Z1232,(R (R Z4933 u14 14) u22 22),Z1232,Z1232⟩,⟨(R Z2266 u43 43),(R Z5696 u100 100),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u121 Z2953 121),Z7077,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4339,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1692 65),(R Z5052 u14 14),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z5850,Z2461,Z2461⟩,⟨Z3341,Z7194,Z3341,Z3341⟩⟩,⟨⟨Z799,Z4670,Z799,Z799⟩,⟨(R u102 Z1953 102),(R (R (R Z5235 u22 22) u32 32) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2635 u52 52),Z6374,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3606,Z7419,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3835,Z7626,(R u4 Z159 4)⟩,⟨Z1106,(R Z4861 u76 76),Z1106,Z1106⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5611 u32 32),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2856,Z6920,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z363 71),(R Z4107 u14 14),Z7814,(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R Z4983 u14 14) u32 32),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2325,Z5766,Z2325,Z2325⟩,⟨(R u57 Z3031 57),Z7099,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4467 u32 32),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1735 u38 38),(R (R Z5072 u22 22) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2495,Z5869,Z2495,Z2495⟩,⟨Z3386,Z7222,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),Z4714,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1973 102),(R (R Z5256 u22 22) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2660,(R Z6486 u52 52),Z2660,Z2660⟩,⟨Z3649,Z7469,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R (R Z7529 u28 28) u52 52),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4748 u14 14) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z5296 u22 22),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2738,Z6610,Z2738,Z2738⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R Z3899 u14 14),(R Z7710 u52 52),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨(R u7 Z1145 7),(R Z4892 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2222 107),(R Z5644 u32 32),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7018,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4178 u84 84),Z436,Z436⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5016 u14 14),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z5786,Z2401,Z2401⟩,⟨Z3117,(R Z7141 u95 95),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z707 7),Z4560,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1808 107),(R Z5156 u84 84),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2548 121),Z6150,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3472,(R Z7270 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7578 u28 28),(R u65 Z31 65)⟩,⟨Z956,(R (R Z4774 u22 22) u76 76),Z956,Z956⟩,⟨(R u102 Z2058 102),(R Z5435 u32 32),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 Z2803 126),(R Z6682 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4020 u76 76),(R Z7751 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1207 u32 32),(R (R Z4917 u14 14) u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2242,(R Z5683 u100 100),Z2242,Z2242⟩,⟨(R Z2929 u128 128),Z7050,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z496,(R Z4232 u22 22),Z496,Z496⟩,⟨Z1649,(R Z5040 u14 14),Z1649,Z1649⟩,⟨Z2435,Z5836,Z2435,Z2435⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7160,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z758,Z4634,Z758,Z758⟩,⟨Z1897,(R Z5190 u84 84),Z1897,Z1897⟩,⟨Z2599,(R Z6254 u28 28),Z2599,Z2599⟩,⟨Z3525,(R Z7390 u52 52),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,Z7605,(R u65 Z68 65)⟩,⟨(R Z1049 u29 29),(R (R Z4832 u32 32) u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2115 121),Z5505,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2836,Z6894,Z2836,Z2836⟩⟩,⟨⟨Z334,(R (R Z4071 u14 14) u32 32),(R Z7790 u95 95),Z334⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z4953 u14 14) u32 32),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2280,(R Z5700 u100 100),Z2280,Z2280⟩,⟨(R u121 Z2961 121),Z7082,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4362,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1700 65),(R Z5056 u14 14),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5854,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3355,(R Z7200 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R Z806 u76 76),Z4683,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u102 Z1957 102),(R (R Z5241 u22 22) u32 32),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2643,(R Z6394 u52 52),Z2643,Z2643⟩,⟨Z3611,(R Z7445 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3858,(R Z7632 u52 52),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1114,(R Z4865 u76 76),Z1114,Z1114⟩,⟨Z2164,(R Z5615 u32 32),Z2164,Z2164⟩,⟨Z2862,Z6929,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z370 71),(R Z4116 u14 14),Z7824,(R u71 Z370 71)⟩,⟨Z1370,(R (R Z4987 u14 14) u32 32),Z1370,Z1370⟩,⟨Z2336,Z5770,Z2336,Z2336⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7103,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z679,(R Z4483 u100 100),Z679,Z679⟩,⟨(R u102 Z1744 102),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2504 u128 128),Z6042,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3415,(R Z7238 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),Z4722,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z5271 u22 22),Z1977,Z1977⟩,⟨Z2664,Z6518,Z2664,Z2664⟩,⟨Z3663,(R Z7481 u52 52),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3737,Z7543,(R (R u1 Z18 1) u3 3)⟩,⟨Z919,(R (R (R Z4755 u32 32) u76 76) u84 84),Z919,Z919⟩,⟨(R u71 Z2023 71),(R Z5301 u22 22),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6626,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z291 102),Z3955,Z7723,(R u102 Z291 102)⟩,⟨(R u71 Z1158 71),(R Z4901 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2226 107),(R Z5649 u32 32),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2905,(R Z7032 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u26 Z456 26),(R Z4187 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R Z5020 u14 14),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2411,Z5819,Z2411,Z2411⟩,⟨(R u126 Z3204 126),Z7147,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4567,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u4 Z1822 4),(R Z5172 u84 84),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2560,Z6174,Z2560,Z2560⟩,⟨Z3500,Z7275,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3782,(R Z7586 u52 52),Z35⟩,⟨(R Z967 u84 84),(R (R Z4779 u22 22) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z2071 102),(R Z5440 u32 32),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6702 u52 52),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4030 u76 76),(R Z7755 u28 28),(R u71 Z321 71)⟩,⟨Z1217,(R (R Z4922 u14 14) u22 22),Z1217,Z1217⟩,⟨Z2256,(R Z5688 u100 100),Z2256,Z2256⟩,⟨(R u57 Z2941 57),Z7063,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R Z4243 u22 22),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5044 u14 14),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u107 Z2440 107),Z5840,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3318,Z7167,Z3318,Z3318⟩⟩,⟨⟨(R Z780 u14 14),Z4643,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u102 Z1902 102),(R (R Z5210 u22 22) u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2611,Z6322,Z2611,Z2611⟩,⟨Z3550,Z7403,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3824,(R Z7610 u52 52),(R Z87 u68 68)⟩,⟨Z1056,(R (R Z4839 u76 76) u100 100),Z1056,Z1056⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5592 u32 32) u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2848,Z6898,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),(R Z4083 u14 14),Z7800,(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4959 u14 14),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2308,(R Z5704 u100 100),Z2308,Z2308⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7088,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,(R Z4431 u32 32),Z599,Z599⟩,⟨Z1706,(R (R Z5063 u22 22) u84 84),Z1706,Z1706⟩,⟨Z2481,Z5859,Z2481,Z2481⟩,⟨Z3373,Z7208,Z3373,Z3373⟩⟩,⟨⟨(R Z810 u76 76),Z4698,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1962 102),(R (R Z5246 u22 22) u32 32),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2647,(R Z6410 u28 28),Z2647,Z2647⟩,⟨Z3632,(R Z7450 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3862,(R Z7683 u52 52),Z194⟩,⟨(R Z1123 u94 94),(R Z4879 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2175,(R Z5628 u32 32),Z2175,Z2175⟩,⟨Z2866,(R Z6961 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z392 1),(R Z4130 u84 84),(R Z7830 u52 52),(R u1 Z392 1)⟩,⟨Z1381,(R (R Z4992 u14 14) u100 100),Z1381,Z1381⟩,⟨(R Z2345 u125 125),Z5774,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u121 Z3057 121),Z7121,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z685,(R Z4492 u100 100),Z685,Z685⟩,⟨(R u102 Z1757 102),(R (R Z5123 u32 32) u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2509 57),Z6082,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3427,Z7244,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),Z4731,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z5275 u22 22),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2697,(R Z6542 u28 28),Z2697,Z2697⟩,⟨Z3689,Z7496,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7557,(R u65 Z22 65)⟩,⟨Z926,(R (R Z4762 u76 76) u84 84),Z926,Z926⟩,⟨Z2038,(R Z5306 u22 22),Z2038,Z2038⟩,⟨Z2758,Z6642,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3978 u76 76) u84 84),(R Z7741 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R (R Z4906 u14 14) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2233 107),(R Z5666 u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2914,Z7039,Z2914,Z2914⟩⟩,⟨⟨Z484,(R Z4214 u22 22),Z484,Z484⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z5032 u14 14),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R Z2426 u43 43),Z5823,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3211,Z7151,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z723 7),Z4579,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,(R Z5179 u84 84),Z1829,Z1829⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6198 u95 95),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3506,(R Z7285 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R Z7591 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4783 u22 22) u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2083,(R Z5448 u100 100),Z2083,Z2083⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6886,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4042 u76 76),(R (R Z7764 u28 28) u52 52),(R u71 Z326 71)⟩,⟨Z1228,(R (R Z4929 u14 14) u22 22),Z1228,Z1228⟩,⟨Z2260,(R Z5692 u100 100),Z2260,Z2260⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7071,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4251 u22 22),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1666 1),(R Z5048 u14 14),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2446 107),Z5845,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3326,Z7180,Z3326,Z3326⟩⟩,⟨⟨Z787,Z4655,Z787,Z787⟩,⟨Z1914,(R Z5216 u22 22),Z1914,Z1914⟩,⟨Z2629,Z6350,Z2629,Z2629⟩,⟨Z3568,(R Z7413 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,Z7614,(R u4 Z153 4)⟩,⟨(R u93 Z1067 93),(R (R Z4844 u76 76) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2140,(R (R Z5596 u32 32) u100 100),Z2140,Z2140⟩,⟨Z2852,Z6909,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z342 7),(R Z4095 u14 14),Z7809,(R u7 Z342 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z4964 u14 14),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5762,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u57 Z3019 57),(R Z7093 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4447 u32 32),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1726,(R (R Z5068 u22 22) u84 84),Z1726,Z1726⟩,⟨Z2487,Z5865,Z2487,Z2487⟩,⟨Z3380,Z7214,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z823 1),Z4704,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1968 102),(R (R Z5252 u22 22) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2655,Z6434,Z2655,Z2655⟩,⟨Z3642,Z7463,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R Z7693 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R Z4883 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,(R Z5632 u32 32),Z2186,Z2186⟩,⟨Z2873,(R Z6994 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4142 u84 84) u100 100),(R Z7849 u52 52),(R u65 Z415 65)⟩,⟨(R Z1390 u95 95),(R (R Z4997 u14 14) u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5778,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3071,(R Z7126 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z693,(R Z4500 u100 100),Z693,Z693⟩,⟨Z1768,(R (R Z5134 u84 84) u100 100),Z1768,Z1768⟩,⟨(R u57 Z2518 57),Z6098,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3443,(R Z7252 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1995 7),(R Z5288 u22 22),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2715 u84 84) u100 100),(R (R Z6562 u28 28) u52 52),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3696,(R Z7512 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R Z7520 u52 52),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4745 u14 14) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),(R Z5293 u22 22),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2731,(R (R Z6594 u52 52) u95 95),Z2731,Z2731⟩⟩,⟨⟨Z247,Z3884,Z7705,Z247⟩,⟨(R u7 Z1139 7),(R Z4889 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2219 107),(R Z5640 u32 32),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2878,Z7012,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4172 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5013 u14 14),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5783,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3105,(R (R Z7135 u28 28) u52 52),Z3105,Z3105⟩⟩,⟨⟨(R Z703 u94 94),(R Z4510 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5153 u84 84),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u121 Z2542 121),(R Z6130 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3469,Z7267,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7564 u52 52),(R u65 Z28 65)⟩,⟨(R Z940 u3 3),(R (R Z4769 u22 22) u76 76),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z2054 u38 38),(R Z5312 u22 22),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2770 u125 125),(R Z6666 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4004 u76 76) u100 100),(R Z7748 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4914 u14 14) u84 84),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u107 Z2239 107),(R Z5671 u100 100),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2925 u128 128),Z7046,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4228 u22 22),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5037 u14 14),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u107 Z2432 107),Z5833,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3254,(R Z7156 u52 52),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z742 71),Z4623,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R Z5185 u84 84),Z1871,Z1871⟩,⟨Z2590,(R Z6226 u52 52),Z2590,Z2590⟩,⟨Z3521,Z7370,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,(R Z7596 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z4826 u32 32) u76 76) u100 100),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u57 Z2102 57),Z5498,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2831,(R Z6891 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4050 u14 14) u84 84),(R Z7777 u95 95),(R u71 Z331 71)⟩,⟨(R Z1233 u84 84),(R (R Z4934 u14 14) u22 22),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 Z2269 107),(R Z5697 u100 100),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 Z2955 121),Z7078,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z550,Z4342,Z550,Z550⟩,⟨(R u65 Z1694 65),(R Z5053 u14 14),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z5851,Z2463,Z2463⟩,⟨Z3351,Z7195,Z3351,Z3351⟩⟩,⟨⟨Z800,Z4675,Z800,Z800⟩,⟨(R u102 Z1954 102),(R (R Z5237 u22 22) u32 32),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2637 u52 52),Z6382,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3608,(R Z7421 u52 52),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3837,(R Z7628 u52 52),(R u4 Z160 4)⟩,⟨Z1108,(R Z4862 u76 76),Z1108,Z1108⟩,⟨(R Z2160 u58 58),(R Z5612 u32 32),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2858,Z6924,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z364 71),(R Z4111 u14 14),(R Z7815 u52 52),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),(R (R Z4984 u14 14) u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2330,Z5767,Z2330,Z2330⟩,⟨(R u57 Z3033 57),Z7100,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4474 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1736,(R (R Z5089 u32 32) u84 84),Z1736,Z1736⟩,⟨Z2498,Z5871,Z2498,Z2498⟩,⟨Z3388,Z7223,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),Z4715,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1974 102),(R (R Z5257 u22 22) u100 100),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2661,Z6502,Z2661,Z2661⟩,⟨Z3651,Z7470,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R Z7532 u95 95),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R (R Z4749 u14 14) u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2019 71),(R Z5297 u22 22),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6614,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R Z3903 u84 84),Z7713,Z287⟩,⟨(R u7 Z1146 7),(R Z4893 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2223 107),(R Z5645 u32 32),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7019,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z440,(R Z4180 u84 84),Z440,Z440⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5017 u14 14),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2403,Z5787,Z2403,Z2403⟩,⟨(R Z3118 u128 128),(R (R Z7143 u52 52) u95 95),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4562,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1814 u100 100),(R Z5169 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2550 121),Z6154,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3489,Z7272,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,Z7581,(R u65 Z32 65)⟩,⟨Z958,(R (R Z4776 u22 22) u76 76),Z958,Z958⟩,⟨(R u102 Z2059 102),(R Z5437 u32 32),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6690,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4022 u76 76),(R (R Z7752 u28 28) u52 52),(R u71 Z318 71)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4918 u14 14) u84 84),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2253,(R Z5685 u100 100),Z2253,Z2253⟩,⟨(R Z2930 u128 128),(R Z7051 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z499,(R Z4235 u22 22),Z499,Z499⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5041 u14 14),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2437,Z5837,Z2437,Z2437⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z7163,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z765,Z4635,Z765,Z765⟩,⟨(R u102 Z1898 102),(R Z5191 u84 84),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2602,Z6270,Z2602,Z2602⟩,⟨Z3545,(R Z7393 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,Z7607,(R u65 Z69 65)⟩,⟨(R u93 Z1051 93),(R (R Z4834 u32 32) u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2117 121),(R (R Z5588 u32 32) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2838,Z6895,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4074 u14 14) u100 100),(R (R Z7792 u52 52) u95 95),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z4954 u14 14) u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5701 u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z2962 121),Z7084,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4367,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1701 65),(R (R Z5058 u22 22) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5855,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3357,(R Z7205 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z807 u76 76),Z4687,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u102 Z1959 102),(R (R Z5243 u22 22) u32 32),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2644,Z6398,Z2644,Z2644⟩,⟨Z3612,(R Z7446 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3859,(R Z7633 u28 28),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1115,(R Z4866 u76 76),Z1115,Z1115⟩,⟨Z2166,(R Z5616 u32 32),Z2166,Z2166⟩,⟨Z2863,Z6931,Z2863,Z2863⟩⟩,⟨⟨(R Z386 u68 68),(R Z4119 u14 14),(R Z7825 u52 52),(R Z386 u68 68)⟩,⟨Z1375,(R (R Z4988 u14 14) u32 32),Z1375,Z1375⟩,⟨Z2339,Z5771,Z2339,Z2339⟩,⟨(R u121 Z3048 121),Z7104,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z680,(R Z4486 u100 100),Z680,Z680⟩,⟨Z1746,(R (R Z5117 u32 32) u84 84),Z1746,Z1746⟩,⟨(R Z2505 u128 128),(R Z6062 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3422,Z7240,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),Z4723,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R Z5272 u22 22),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2665,(R Z6526 u52 52),Z2665,Z2665⟩,⟨Z3665,(R Z7484 u52 52),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,Z7547,(R u65 Z19 65)⟩,⟨Z921,(R (R (R Z4756 u76 76) u84 84) u100 100),Z921,Z921⟩,⟨Z2024,(R Z5302 u22 22),Z2024,Z2024⟩,⟨(R Z2745 u61 61),Z6630,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z3974 u14 14) u76 76),(R (R Z7734 u28 28) u95 95),(R u102 Z292 102)⟩,⟨(R u71 Z1161 71),(R Z4902 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2228 107),(R Z5651 u32 32),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2908,(R Z7034 u52 52),Z2908,Z2908⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4202 u22 22) u32 32),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R Z5029 u14 14),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2415,Z5820,Z2415,Z2415⟩,⟨(R u126 Z3205 126),Z7148,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4571,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R Z5174 u84 84),Z1823,Z1823⟩,⟨Z2570,Z6182,Z2570,Z2570⟩,⟨Z3501,(R Z7276 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3783,(R (R Z7588 u28 28) u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u84 84),(R (R Z4780 u22 22) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z2072 102),(R Z5441 u32 32),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z2813 126),(R Z6710 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4031 u76 76),(R Z7759 u28 28),(R u71 Z322 71)⟩,⟨Z1222,(R (R (R Z4924 u14 14) u22 22) u32 32),Z1222,Z1222⟩,⟨Z2257,(R Z5689 u100 100),Z2257,Z2257⟩,⟨(R u57 Z2945 57),Z7065,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z4246 u22 22),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5045 u14 14),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2441,Z5841,Z2441,Z2441⟩,⟨Z3319,(R Z7168 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4646,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u102 Z1903 102),(R Z5212 u22 22),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2612,Z6330,Z2612,Z2612⟩,⟨Z3563,Z7407,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,Z7611,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1058 93),(R (R Z4841 u76 76) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5593 u32 32) u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2849,(R Z6899 u52 52),Z2849,Z2849⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4084 u14 14),(R Z7801 u52 52),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4961 u14 14),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2310,(R Z5705 u100 100),Z2310,Z2310⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7090,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4432 u32 32),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1712,(R (R Z5065 u22 22) u84 84),Z1712,Z1712⟩,⟨Z2482,Z5861,Z2482,Z2482⟩,⟨Z3375,Z7210,Z3375,Z3375⟩⟩,⟨⟨Z811,Z4699,Z811,Z811⟩,⟨(R u102 Z1963 102),(R (R Z5248 u22 22) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2648,Z6418,Z2648,Z2648⟩,⟨Z3633,(R Z7454 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R Z7689 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4880 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,(R Z5629 u32 32),Z2177,Z2177⟩,⟨Z2868,Z6964,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z398 1),(R Z4131 u84 84),(R Z7838 u52 52),(R u1 Z398 1)⟩,⟨Z1387,(R (R Z4994 u14 14) u100 100),Z1387,Z1387⟩,⟨(R Z2346 u125 125),Z5775,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7122,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z687,(R Z4494 u100 100),Z687,Z687⟩,⟨Z1758,(R (R Z5124 u32 32) u84 84),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6086,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3428,(R Z7246 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z859,(R (R (R Z4733 u14 14) u76 76) u84 84),Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z5276 u22 22),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2703,(R Z6550 u28 28),Z2703,Z2703⟩,⟨Z3690,Z7497,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,Z7558,(R u65 Z23 65)⟩,⟨Z928,(R (R Z4764 u76 76) u84 84),Z928,Z928⟩,⟨Z2047,(R Z5307 u22 22),Z2047,Z2047⟩,⟨Z2761,(R Z6646 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3982 u22 22) u76 76),(R Z7743 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2234 107),(R Z5667 u100 100),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2916,Z7040,Z2916,Z2916⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4215 u22 22),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1571,(R Z5033 u14 14),Z1571,Z1571⟩,⟨(R u107 Z2428 107),Z5824,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3231,Z7152,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z725 7),Z4582,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u4 Z1831 4),(R Z5180 u84 84),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6202,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3512,Z7286,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R Z7592 u28 28),(R u1 Z40 1)⟩,⟨(R u4 Z976 4),(R (R Z4800 u32 32) u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2089 57),(R Z5449 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2825,Z6887,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R Z4043 u76 76),(R Z7765 u28 28),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R (R Z4930 u14 14) u22 22),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2261,(R Z5693 u100 100),Z2261,Z2261⟩,⟨(R u121 Z2949 121),(R Z7072 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4252 u22 22),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1672 1),(R Z5049 u14 14),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,Z5846,Z2451,Z2451⟩,⟨Z3328,Z7181,Z3328,Z3328⟩⟩,⟨⟨Z788,Z4659,Z788,Z788⟩,⟨Z1923,(R Z5218 u22 22),Z1923,Z1923⟩,⟨Z2630,Z6358,Z2630,Z2630⟩,⟨Z3569,Z7415,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3830,(R Z7616 u52 52),(R u4 Z155 4)⟩,⟨Z1072,(R (R Z4845 u76 76) u100 100),Z1072,Z1072⟩,⟨Z2145,(R (R Z5597 u32 32) u100 100),Z2145,Z2145⟩,⟨Z2853,Z6910,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z343 7),(R Z4098 u14 14),(R Z7810 u52 52),(R u7 Z343 7)⟩,⟨Z1341,(R Z4965 u14 14),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z5763,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3020 57),Z7094,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,(R Z4455 u32 32),Z629,Z629⟩,⟨Z1727,(R (R Z5069 u22 22) u84 84),Z1727,Z1727⟩,⟨Z2489,Z5866,Z2489,Z2489⟩,⟨Z3382,(R Z7217 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z825 1),Z4707,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1969 102),(R (R Z5253 u22 22) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2657,(R Z6442 u52 52),Z2657,Z2657⟩,⟨Z3644,Z7464,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R Z7694 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z4884 u76 76),Z1129,Z1129⟩,⟨Z2187,(R Z5634 u32 32),Z2187,Z2187⟩,⟨Z2874,(R Z6996 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4144 u84 84) u100 100),(R Z7851 u52 52),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z4998 u14 14) u100 100),Z1391,Z1391⟩,⟨(R u126 Z2384 126),Z5779,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7129 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z696,(R Z4502 u100 100),Z696,Z696⟩,⟨Z1771,(R (R Z5135 u84 84) u100 100),Z1771,Z1771⟩,⟨(R u57 Z2525 57),Z6110,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3445,(R Z7253 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4739 u14 14) u76 76) u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1996 7),(R Z5289 u22 22),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6566 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3701,Z7515,Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41933 ok41933)
