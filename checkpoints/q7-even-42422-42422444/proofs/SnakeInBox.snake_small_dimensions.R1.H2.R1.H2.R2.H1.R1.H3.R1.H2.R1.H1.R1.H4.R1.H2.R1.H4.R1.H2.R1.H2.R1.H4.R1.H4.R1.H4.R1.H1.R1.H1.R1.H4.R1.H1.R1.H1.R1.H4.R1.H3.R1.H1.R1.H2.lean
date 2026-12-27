import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s34776 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008889888475185176) (lf 8191020976244990836744) (lf 155653)) (node (lf 12148056197) (lf 981868287690981400) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 7822338321638029361206) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 1117009263874359380) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83572078723204) (lf 954863182198259723) (lf 7305703368091958116372) (lf 83572078723204)) (node (lf 792728653582860428) (lf 864785691287486508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 136347495497786) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 1103464381204840456) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108257235091) (lf 125353386082390) (lf 7969885242734605287460) (lf 117108257235091)) (node (lf 101716973625493) (lf 819754093999734836) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584173080) (lf 8265060184905422045248) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3277083) (lf 134702523662358) (lf 3277083) (lf 3277083))) (node (node (lf 14832279693) (lf 810731502924365848) (lf 8781541996272953114686) (lf 14832279693)) (node (lf 96111964126363120197550110) (lf 1080962874132316212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843423) (lf 125351037157448) (lf 1843423) (lf 1843423)) (node (lf 3440987) (lf 134702523875376) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 864785690750451723) (lf 7969786148149640167432) (lf 1204359)) (node (lf 12282355879) (lf 1008889887871205400) (lf 12282355879) (lf 12282355879)) (node (lf 981896882577490058) (lf 954863185017077814) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 24696987696) (lf 1035953265466703958) (lf 24696987696) (lf 24696987696))) (node (node (lf 13758472325) (lf 119856096297018) (lf 7231871356900223533078) (lf 13758472325)) (node (lf 11879702699) (lf 1035922479140896812) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522515988) (lf 123151745466426) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563509310) (lf 1130511267736879112) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84022336846697872777953286) (lf 1026943869403299936) (lf 7969885243834116915238) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 1035926877187293236) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224209946) (lf 1026926274868330560) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260715) (lf 138001058578458) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 83567716024344) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272048) (lf 1026919678201331764) (lf 106115624272048) (lf 106115624272048)) (node (lf 195719848542276) (lf 1117018059967332424) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457381) (lf 134703463465030) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 1116987274648551468) (lf 8191246156226359771144) (lf 2483134469)) (node (lf 1351817) (lf 7822230229749414133804) (lf 1351817) (lf 1351817)) (node (lf 14832738501) (lf 8486529194683838267446) (lf 14832738501) (lf 14832738501)) (node (lf 2007219) (lf 1026940570264436826) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 105562176553024) (lf 7969849206241004863510) (lf 1695879)) (node (lf 62126769446929) (lf 1026915279752052780) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106587207) (lf 123152416636986) (lf 48934106587207) (lf 48934106587207)) (node (lf 3547567) (lf 1103478675124649996) (lf 3547567) (lf 3547567))) (node (node (lf 10330573011789929414664) (lf 126452293746699) (lf 7231979457584931782704) (lf 10330573011789929414664)) (node (lf 16711622839) (lf 864790092957876276) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 9150593972437638709312) (lf 1810645) (lf 1810645)) (node (lf 3547567) (lf 1103490771363348516) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 8412580072309605793816) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715075) (lf 100061329965110) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577847527) (lf 1080976068271849548) (lf 16577847527) (lf 16577847527)) (node (lf 3441009) (lf 1130534361105285182) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1105927) (lf 98961818288139) (lf 882806691430170636) (lf 1105927)) (node (lf 94569476931722) (lf 8412535047308448284716) (lf 94569476931722) (lf 94569476931722)) (node (lf 1827023) (lf 1008911876090232890) (lf 1827023) (lf 1827023)) (node (lf 8523817079) (lf 8855473108646722584676) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 126450682888203) (lf 7969885237237047148570) (lf 14161191059)) (node (lf 1466419) (lf 8486529189186280128556) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1117024657037197370) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 1103478675661520916) (lf 3293455) (lf 3293455))) (node (node (lf 7969822186296669536392) (lf 8486276976612030644248) (lf 999906881764573252) (lf 7969822186296669536392)) (node (lf 34638576115755) (lf 8486421107193269551156) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025195727) (lf 981896874993221704) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375437) (lf 1130514568285077542) (lf 3375437) (lf 3375437))) (node (node (lf 55528894341157) (lf 7822338305145354944536) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 8486367065097252634678) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355549855972) (lf 1080980466318360660) (lf 136355549855972) (lf 136355549855972)) (node (lf 3187075) (lf 1130534361910591562) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 1035911486507892760) (lf 7305586267904576503816) (lf 286731)) (node (lf 125906229502117) (lf 83569997955096) (lf 125906229502117) (lf 125906229502117)) (node (lf 50032947060803) (lf 8412634131997808754742) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833839) (lf 1117009264277127252) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 352267) (lf 1116992772475125814) (lf 972878684514615316) (lf 352267)) (node (lf 1062946280693858444) (lf 8412580083304722071596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151171) (lf 1008918473160097850) (lf 5839151171) (lf 5839151171)) (node (lf 16711884985) (lf 1130493675550572552) (lf 16711884985) (lf 16711884985))) (node (node (lf 12147957909) (lf 136348502523990) (lf 855785095410728998) (lf 12147957909)) (node (lf 1098979476296204436) (lf 8486322028001467220020) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136904298930329) (lf 8855355995265201438784) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195173) (lf 1130511268676403222) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 819738698957897752) (lf 7969885260326791331908) (lf 4228112411)) (node (lf 106115691372719) (lf 8412697181293080428596) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 8456421448) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 1130511270421233712) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 954857688062918700) (lf 909828288926007304) (lf 1335435)) (node (lf 12416508069) (lf 9150611964845915668504) (lf 12416508069) (lf 12416508069)) (node (lf 182524098199620) (lf 100062672371766) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175177905) (lf 125352782102614) (lf 16175177905) (lf 16175177905))) (node (node (lf 253969) (lf 126452897726522) (lf 7453250300183650320406) (lf 253969)) (node (lf 11745452199) (lf 94566456295468) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 131948912230458) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 1130514566271811592) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 1117015860944044043) (lf 972878685991010346) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 98964502691892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1116998268757917760) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244337) (lf 1130514567479771162) (lf 3244337) (lf 3244337))) (node (node (lf 1581215) (lf 981868287690752024) (lf 1581215) (lf 1581215)) (node (lf 5033746499) (lf 8855473082258443518004) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 126452293746760) (lf 15906676933) (lf 15906676933)) (node (lf 3457383) (lf 134704671424600) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630814725) (lf 819754091852234759) (lf 828744804203675660) (lf 4630814725)) (node (lf 1515657) (lf 8412526040109193527340) (lf 1515657) (lf 1515657)) (node (lf 15906480269) (lf 1035927978309894198) (lf 15906480269) (lf 15906480269)) (node (lf 2056419) (lf 1080983764853407834) (lf 2056419) (lf 2056419))) (node (node (lf 927837191354269830) (lf 105562176667712) (lf 8781532967083465801750) (lf 927837191354269830)) (node (lf 91882494649641645491191824) (lf 1116987273641639980) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470535) (lf 1035953265466703930) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 1130507969470382092) (lf 3227913) (lf 3227913))) (node (node (lf 10268893321) (lf 8456585227) (lf 7969876242132420296752) (lf 10268893321)) (node (lf 12416622745) (lf 981883680853655604) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 8855464081656258527296) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342661) (lf 1130525563267301412) (lf 3342661) (lf 3342661))) (node (node (lf 6644097059) (lf 9150449835259330035736) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 1035927976698921014) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 8486529206778466173004) (lf 15503777959) (lf 15503777959)) (node (lf 3359091) (lf 1130525565414785092) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 1026919680415924276) (lf 7969849200743446724620) (lf 581639)) (node (lf 3288703019) (lf 94562832302124) (lf 3288703019) (lf 3288703019)) (node (lf 16040714443) (lf 1080969471201902650) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 1080989263351119972) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1035940071326973963) (lf 828755800930730020) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 1035922479409578028) (lf 3959840787) (lf 3959840787)) (node (lf 48934106505241) (lf 954868679756546112) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293461) (lf 1130507970007253012) (lf 3293461) (lf 3293461))) (node (node (lf 10404368998033136959498) (lf 774702707247513624) (lf 999907981276201030) (lf 10404368998033136959498)) (node (lf 532539) (lf 8265096207105371308084) (lf 532539) (lf 532539)) (node (lf 1008928926708908190) (lf 1117004865827602504) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490125) (lf 1130534359494672422) (lf 3490125) (lf 3490125))) (node (node (lf 10773348927599370608674) (lf 8486421091800106762264) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 56630687899719) (lf 864791192469504054) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545428901930) (lf 1008922871877861460) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3383707) (lf 1130534362850115672) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 83571944439832) (lf 6272631650169745866760) (lf 548899)) (node (lf 1368103) (lf 8265123213309972791320) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 918834387998048310) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361574202983892762670) (lf 1080983764853276758) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1400971) (lf 4832313355) (lf 7969885233938512265236) (lf 1400971)) (node (lf 4228259887) (lf 9150449846254446313516) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1008922871206674490) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 1130496974085505032) (lf 2056413) (lf 2056413))) (node (node (lf 12147925125) (lf 1035947767908483083) (lf 972878685722574886) (lf 12147925125)) (node (lf 34638307581975) (lf 864790088797077556) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204568) (lf 8412670166292385923136) (lf 136354006204568) (lf 136354006204568)) (node (lf 3211559) (lf 1103500666028621846) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 819738700836945944) (lf 7969903275824812474438) (lf 6375858207)) (node (lf 105565935485086) (lf 9150566944242804670516) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181492323) (lf 1117012562409111624) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 1103500667773452336) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 94567328825388) (lf 7231979435594699227144) (lf 1597603)) (node (lf 11879637129) (lf 1116976278525526040) (lf 11879637129) (lf 11879637129)) (node (lf 182524098150412) (lf 8265123229802647207990) (lf 182524098150412) (lf 182524098150412)) (node (lf 811091) (lf 131949851967574) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 7114014731) (lf 855785094336987158) (lf 647199)) (node (lf 16040452263) (lf 8412670155297269645356) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 1026940568519524410) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260675) (lf 1130525561388253192) (lf 3260675) (lf 3260675))) (node (node (lf 819742003801809030) (lf 1117018060974129252) (lf 7969849217236121141290) (lf 819742003801809030)) (node (lf 9076653868811560468630) (lf 864790090273521716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 8486484164185122619456) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 1130494776941264932) (lf 3359031) (lf 3359031))) (node (node (lf 15101075615) (lf 83569997725720) (lf 15101075615) (lf 15101075615)) (node (lf 15235326147) (lf 98964503085108) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365639) (lf 1117024657037197384) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457387) (lf 134706147819630) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221568645) (lf 98965375107124) (lf 7010501415318493364236) (lf 13221568645)) (node (lf 58827831861283) (lf 9150395803058917769260) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 9150666024534118629430) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 1117012562812010586) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 105560230330375) (lf 828755800259641370) (lf 1204243)) (node (lf 132503030849709) (lf 981879283881033772) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 125352782102586) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 1130514566540247052) (lf 3195149) (lf 3195149))) (node (node (lf 10268876937) (lf 6641602569237720039448) (lf 891817192172601406) (lf 10268876937)) (node (lf 16711688377) (lf 98963160629300) (lf 16711688377) (lf 16711688377)) (node (lf 52232909938767) (lf 1035933475868033088) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260743) (lf 1130500274633703462) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 83568655663128) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 100064014319670) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892581) (lf 1080976068272013388) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 1103500669249847366) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 1080962874132037643) (lf 8191246158425383026700) (lf 1630343)) (node (lf 3288703013) (lf 981879282807029804) (lf 3288703013) (lf 3288703013)) (node (lf 15101190349) (lf 116553870278714) (lf 15101190349) (lf 15101190349)) (node (lf 7986798647) (lf 1117019159881777254) (lf 7986798647) (lf 7986798647))) (node (node (lf 29138736029701) (lf 116554004594699) (lf 972878685588357156) (lf 29138736029701)) (node (lf 12282388643) (lf 94566456573996) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332377) (lf 1026926274868215872) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277079) (lf 1130514567077117972) (lf 3277079) (lf 3277079))) (node (node (lf 14698111123) (lf 810731500642664472) (lf 999917876880851032) (lf 14698111123)) (node (lf 532525) (lf 8855392017465150701620) (lf 532525) (lf 532525)) (node (lf 193520556818520) (lf 1008922871206674504) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473749) (lf 1130507971483648042) (lf 3473749) (lf 3473749))) (node (node (lf 12148056227) (lf 8043735262827291246616) (lf 12148056227) (lf 12148056227)) (node (lf 113263053914246) (lf 981884780365283382) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175177901) (lf 8486529211176512684116) (lf 16175177901) (lf 16175177901)) (node (lf 3506559) (lf 7305541231908302716936) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 819749699509993516) (lf 7969741112153366380552) (lf 1204357)) (node (lf 10847144912192639614982) (lf 8412724187497681911832) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410282221763) (lf 8486457137089800208438) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407076245678) (lf 1035951066443415638) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9887797105876965343236) (lf 5771837451) (lf 6272631657866327261206) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 94563771940908) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1080980466318344250) (lf 14698569875) (lf 14698569875)) (node (lf 137455329968348) (lf 138001058430984) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 7822230218758660702340) (lf 1117012563684425818) (lf 7969849215037097885734) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 98961818337332) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 9150539929242110165056) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 1130493676758532122) (lf 3326247) (lf 3326247))) (node (node (lf 1826975) (lf 8855256894083166552088) (lf 1826975) (lf 1826975)) (node (lf 106115691389105) (lf 1008905279691817012) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 1117015860944044104) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 1130534360165761072) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 1035922479140667403) (lf 7305793433487435923464) (lf 1409359877)) (node (lf 1368201) (lf 810742494819418156) (lf 1368201) (lf 1368201)) (node (lf 13758980237) (lf 8412724203990356328502) (lf 13758980237) (lf 13758980237)) (node (lf 2023669) (lf 1008926170412744794) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 136348770959418) (lf 972878684648833046) (lf 1433739)) (node (lf 35737416622125) (lf 9150539918246993887276) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406036) (lf 1117012562409111610) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3416479) (lf 1130488178260787212) (lf 3416479) (lf 3416479))) (node (node (lf 48929945346069) (lf 1080990361923141643) (lf 891813893100847152) (lf 48929945346069)) (node (lf 136901614297269) (lf 8486367063997741006900) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305045) (lf 8412724209487914467392) (lf 15101305045) (lf 15101305045)) (node (lf 3211583) (lf 138001058660388) (lf 3211583) (lf 3211583))) (node (node (lf 15101075609) (lf 864774696171208728) (lf 15101075609) (lf 15101075609)) (node (lf 14161633475) (lf 864791188308705334) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 954875278302806092) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3285391) (lf 1130514569895690302) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 918833285130780683) (lf 7010528436916257636364) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 819749695013699628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 918839882200645690) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 1035951068054077536) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 116557292929096) (lf 909828290133966874) (lf 1812127763)) (node (lf 16174686381) (lf 8412724198492798189612) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348821) (lf 126452293746746) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 1130485979774369812) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007061) (lf 774702704563159064) (lf 1071961177267748926) (lf 119309428007061)) (node (lf 4228341811) (lf 7822338320538517733428) (lf 4228341811) (lf 4228341811)) (node (lf 69825364418639) (lf 9150666030031676768320) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490121) (lf 1103489671985922086) (lf 3490121) (lf 3490121))) (node (node (lf 8338730055520019054755) (lf 83569997840408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 864791189785149494) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712081637) (lf 1008922871206690900) (lf 16712081637) (lf 16712081637)) (node (lf 3449251) (lf 1130534361642156102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9739988966106397196292) (lf 100064886734902) (lf 7305649324896429572116) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 94565114003500) (lf 95119232770189) (lf 95119232770189)) (node (lf 16107815116) (lf 125351037042746) (lf 16107815116) (lf 16107815116)) (node (lf 16577781943) (lf 1103458883646619656) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981044251920580612) (lf 1080980467862077524) (lf 7305766427282834440228) (lf 10182981044251920580612)) (node (lf 3557187621) (lf 7084369478396991160372) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769417) (lf 1116998268757803072) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490073) (lf 1130493676490096662) (lf 3490073) (lf 3490073))) (node (node (lf 10403094669) (lf 8043591147639215128600) (lf 7969876249829001691198) (lf 10403094669)) (node (lf 35738356244511) (lf 1008905279020646452) (lf 35738356244511) (lf 35738356244511)) (node (lf 23623114840) (lf 1117009263874179144) (lf 23623114840) (lf 23623114840)) (node (lf 3424599) (lf 1103500667370799146) (lf 3424599) (lf 3424599))) (node (node (lf 125906229436579) (lf 954846691000483864) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177349128326) (lf 100062672257078) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080994217999302828) (lf 8855473099850629562452) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 864774700399067160) (lf 7010429355525432049672) (lf 864774700399067160) (lf 864774700399067160)))))) (node (node (node (node (node (lf 286725) (lf 1026904287253135384) (lf 828744803935240200) (lf 286725)) (node (lf 15369412773) (lf 1008889885857857560) (lf 15369412773) (lf 15369412773)) (node (lf 1477229061188665412) (lf 918834385313693750) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 69826572574767) (lf 116556689129556) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1138699) (lf 1026920777309929483) (lf 855785094202769428) (lf 1138699)) (node (lf 1062946280693907620) (lf 7822284272944942678060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 8456306746) (lf 5839167571) (lf 5839167571)) (node (lf 25233924184) (lf 1130485978969063432) (lf 25233924184) (lf 25233924184))) (node (node (lf 12147925139) (lf 126452897726550) (lf 828755801064947750) (lf 12147925139)) (node (lf 1098979476296319140) (lf 8043600170231632674868) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930389) (lf 8412634137495366893632) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293467) (lf 138001058545686) (lf 3293467) (lf 3293467))) (node (node (lf 120956615032972) (lf 8855247886883911794712) (lf 7969903271426765963326) (lf 120956615032972)) (node (lf 96114251527134608856825886) (lf 1116991671688151092) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305049) (lf 7114244168) (lf 15101305049) (lf 15101305049)) (node (lf 3473755) (lf 138001058758704) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335431) (lf 94567060275244) (lf 855785093397463048) (lf 1335431)) (node (lf 15503646887) (lf 8486529178191163850776) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 1008906378532274230) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974511) (lf 125351439925334) (lf 1974511) (lf 1974511))) (node (node (lf 13758734477) (lf 123154631229498) (lf 7305658333195195957270) (lf 13758734477)) (node (lf 11879702695) (lf 94565114118188) (lf 11879702695) (lf 11879702695)) (node (lf 12544182333624451366932) (lf 125351037157434) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884026638398) (lf 1103490769484300296) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517438318590189256710) (lf 1035951068658057312) (lf 828759099868315690) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 98963160514612) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 1035933474257289280) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309867) (lf 1130507970409906202) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 918817891968040984) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 8855464075059188760628) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 125352782102600) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506533) (lf 138001998348358) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630618117) (lf 1116987273641295883) (lf 8191327221019652587528) (lf 4630618117)) (node (lf 12416589961) (lf 810742496698466348) (lf 12416589961) (lf 12416589961)) (node (lf 15906480325) (lf 1026920777712959542) (lf 15906480325) (lf 15906480325)) (node (lf 2056439) (lf 1035947768177016922) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 918839882200645639) (lf 8191210135125922136086) (lf 1433759)) (node (lf 11215908654132681342992) (lf 1035922479141011500) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 1080987063388209210) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 1130500272888872972) (lf 3383707) (lf 3383707))) (node (node (lf 1261056275853246472) (lf 131948912394247) (lf 7969849220534656024624) (lf 1261056275853246472)) (node (lf 136901614297241) (lf 918833285130944564) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810637) (lf 1008911878103760960) (lf 1810637) (lf 1810637)) (node (lf 3178821) (lf 1130512369127571492) (lf 3178821) (lf 3178821))) (node (node (lf 3422855203) (lf 8486367048604578218008) (lf 3422855203) (lf 3422855203)) (node (lf 46734412161093) (lf 981884780365168694) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 8265123241897275113548) (lf 16040911047) (lf 16040911047)) (node (lf 3457393) (lf 1103490773510832196) (lf 3457393) (lf 3457393)))) (node (node (node (lf 73735) (lf 981883680853491723) (lf 891813890684928012) (lf 73735)) (node (lf 95668988559498) (lf 819749697295401004) (lf 95668988559498) (lf 95668988559498)) (node (lf 1958095) (lf 1026926274868150330) (lf 1958095) (lf 1958095)) (node (lf 8121147495) (lf 1035953267077333092) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 136348502523976) (lf 6272640672762163413028) (lf 10403111059)) (node (lf 3691421747) (lf 1026915280154820652) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 131949851967546) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 1130500273425743892) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 774702705905336344) (lf 1071964475802632260) (lf 1269787)) (node (lf 34638576050203) (lf 8855355988668131672116) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373646) (lf 1035940071326974024) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391821) (lf 1103500667102363686) (lf 3391821) (lf 3391821))) (node (node (lf 55528357404677) (lf 918817892639277080) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026937276964839556) (lf 864791191127326774) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 1117009263874195540) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 1103503968992739416) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 1080947482513244184) (lf 7969669054559328321544) (lf 548875)) (node (lf 125905692565637) (lf 1080947480969527320) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 8486421108292781178934) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 1026940568519524438) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 614411) (lf 100064014286859) (lf 1071957876316946452) (lf 614411)) (node (lf 1433647) (lf 8486367059599694495788) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 1035940071326974010) (lf 5839151123) (lf 5839151123)) (node (lf 1121531563521802424) (lf 1103473177297993736) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295441557) (lf 8456421387) (lf 882806693175001126) (lf 14295441557)) (node (lf 1499191) (lf 819754095341912116) (lf 1499191) (lf 1499191)) (node (lf 136354476007636) (lf 918839885556187200) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227941) (lf 1103490770423824406) (lf 3227941) (lf 3227941))) (node (node (lf 6375596059) (lf 7084369463003828371480) (lf 8191246189211708604484) (lf 6375596059)) (node (lf 106115691372703) (lf 8486484157588052852788) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 1008926169741606984) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 1103490772168654896) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 954857684640038923) (lf 972878683709308936) (lf 1597579)) (node (lf 11208532105) (lf 1026904286380720152) (lf 11208532105) (lf 11208532105)) (node (lf 1495237412451287052) (lf 1080963973643943990) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974449) (lf 126450951569494) (lf 1974449) (lf 1974449))) (node (node (lf 385041) (lf 126450682773515) (lf 8191120063133374562326) (lf 385041)) (node (lf 12819226795) (lf 918828890439909420) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 136347495612474) (lf 119311307530389) (lf 119311307530389)) (node (lf 3219847) (lf 1103500665089097736) (lf 3219847) (lf 3219847))) (node (node (lf 6715326495144419672198) (lf 123154631475296) (lf 999900283755282474) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 864790089333997620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 105561572687936) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309873) (lf 1130522264061280282) (lf 3309873) (lf 3309873))) (node (node (lf 1843359) (lf 1008889885857628184) (lf 1843359) (lf 1843359)) (node (lf 13356277955) (lf 1035926878798266420) (lf 13356277955) (lf 13356277955)) (node (lf 15369543845) (lf 131948912394312) (lf 15369543845) (lf 15369543845)) (node (lf 3359083) (lf 138003206307928) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9463472261) (lf 819754091852234763) (lf 7305586270103599759372) (lf 9463472261)) (node (lf 828759099600830600) (lf 8486313016404165951532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886822541) (lf 1080963973644107830) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 1117012562409242714) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 1026926274868150279) (lf 7969885235038023893014) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 94566456410156) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641470487) (lf 125351439925306) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 1130511268005314572) (lf 3293449) (lf 3293449))) (node (node (lf 12416393367) (lf 9329164394) (lf 7969885249331675054128) (lf 12416393367)) (node (lf 16711622837) (lf 1008905279020531764) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 1026926276613275712) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162439) (lf 1130534359360454692) (lf 3162439) (lf 3162439))) (node (node (lf 3422904355) (lf 864774699795087384) (lf 3422904355) (lf 3422904355)) (node (lf 97926090784102505085681668) (lf 100062672142390) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 9150611993433217990732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 1103512763743715396) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122439) (lf 1035926877187244043) (lf 7969876222341210996748) (lf 1122439)) (node (lf 26941055131661) (lf 918828887084318764) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1116998268757737530) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 1117018060370149476) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 112159515033676) (lf 7010528450110397169700) (lf 1220629)) (node (lf 12282405043) (lf 9150620983040286703660) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 105558888218688) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 1103489670777962516) (lf 3162391) (lf 3162391))) (node (node (lf 10404369013426501148682) (lf 6715425574329711493144) (lf 1071965575314260038) (lf 10404369013426501148682)) (node (lf 483381) (lf 8412670159695316156468) (lf 483381) (lf 483381)) (node (lf 123160269275294) (lf 112158642372680) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375445) (lf 1130500274902138922) (lf 3375445) (lf 3375445))) (node (node (lf 10773348923200854310916) (lf 918817893981454360) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 918834384642572342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630361895557480490) (lf 8855446078252865290324) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408255) (lf 1130534363252768862) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572212875288) (lf 828752500516749320) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 8412697165899917639704) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385855918090) (lf 954863182332723254) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436235982) (lf 1117012562409111638) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1663115) (lf 9328721978) (lf 8191246162823429537812) (lf 1663115)) (node (lf 7449485359) (lf 864785694911365164) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1026937269984591930) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 1103478674856214536) (lf 2007277) (lf 2007277))) (node (node (lf 14295408773) (lf 1035947770391609434) (lf 999900283486847014) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 98960878813236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007576) (lf 8486457142587358347328) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227943) (lf 1130522263792844822) (lf 3227943) (lf 3227943))) (node (node (lf 1302683) (lf 8264961083723387158552) (lf 8191327255104513048646) (lf 1302683)) (node (lf 105015575691422) (lf 981883683269722164) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181459523) (lf 119855223881800) (lf 7181459523) (lf 7181459523)) (node (lf 3440993) (lf 1130522265537675312) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 1008900880973791243) (lf 7305766411889671651336) (lf 7158066364012550996100)) (node (lf 1450151) (lf 9150666008041444212760) (lf 1450151) (lf 1450151)) (node (lf 13758980293) (lf 8412697182392592056374) (lf 13758980293) (lf 13758980293)) (node (lf 811059) (lf 136347898544214) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 9329000506) (lf 882806692101259286) (lf 647215)) (node (lf 16040583343) (lf 8486457131592242069548) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 1035947767908483130) (lf 119311307415701) (lf 119311307415701)) (node (lf 3285391) (lf 1103512759717183496) (lf 3285391) (lf 3285391))) (node (node (lf 819742003734659206) (lf 125352782102539) (lf 8781505956480817807402) (lf 819742003734659206)) (node (lf 106115288719541) (lf 8043645206227906461748) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853205) (lf 981890278997311552) (lf 14832853205) (lf 14832853205)) (node (lf 3424567) (lf 1130496975964553252) (lf 3424567) (lf 3424567))) (node (node (lf 1581209) (lf 1080947480969297944) (lf 1581209) (lf 1581209)) (node (lf 13624729795) (lf 9150666023434607001652) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 131949851967560) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506539) (lf 138004682702958) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000375941) (lf 864790088797028363) (lf 828753600296828940) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 810742499382820908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1080963974583681078) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 8855464099248444571744) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 105560230330379) (lf 855785094605422618) (lf 1543675923)) (node (lf 12953460911) (lf 8855419034664868462636) (lf 12953460911) (lf 12953460911)) (node (lf 103367511405016791359471638) (lf 126450951569466) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244301) (lf 1103500665357533196) (lf 3244301) (lf 3244301))) (node (node (lf 12416393365) (lf 774702702684110872) (lf 909831590682116158) (lf 12416393365)) (node (lf 136902151184537) (lf 1080962874132201524) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825364451415) (lf 1080969471202246720) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293511) (lf 134702523793446) (lf 3293511) (lf 3293511))) (node (node (lf 11476983971) (lf 1008889885857742872) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 864791188845625398) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081639) (lf 1117004865827848268) (lf 16712081639) (lf 16712081639)) (node (lf 3375481) (lf 1130522267014070342) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 1116991671687872523) (lf 828744804740546580) (lf 1122313)) (node (lf 26941055082509) (lf 1008900880973905964) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174932173) (lf 5771952186) (lf 16174932173) (lf 16174932173)) (node (lf 7986667575) (lf 1117024657037197418) (lf 7986667575) (lf 7986667575))) (node (node (lf 46730922074117) (lf 1008922873824018516) (lf 999900283352629284) (lf 46730922074117)) (node (lf 12282388627) (lf 9150666019036560490540) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 1035933474257174592) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 1130525562193559572) (lf 3293463) (lf 3293463))) (node (node (lf 981871590588432522) (lf 7527082313574408159256) (lf 1071975470918910040) (lf 981871590588432522)) (node (lf 434221) (lf 9150539922645040398388) (lf 434221) (lf 434221)) (node (lf 193520556818520) (lf 1035944469373550664) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490133) (lf 1130511270018580522) (lf 3490133) (lf 3490133))) (node (node (lf 15369281699) (lf 8265096191712208519192) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 1008906378532159542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 1026937270387376212) (lf 15906676941) (lf 15906676941)) (node (lf 9060401163) (lf 7969624018563054534664) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1335429) (lf 94561892663303) (lf 828759097586614280) (lf 1335429)) (node (lf 10847144912193109417990) (lf 8486511163792654336024) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 954863183674900534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 1080987063388209238) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 9328836666) (lf 7305649325995941199894) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 981879282807144492) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1117009263874179130) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 1103486371437723656) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 119855223881735) (lf 8781505954281794551846) (lf 1237015)) (node (lf 105015777091735) (lf 981883680853540916) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 954868682575216704) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 1130494776270176282) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 9150404799263056248856) (lf 10671579287) (lf 10671579287)) (node (lf 12953575609) (lf 8855446060660679245876) (lf 12953575609) (lf 12953575609)) (node (lf 15504007331) (lf 123153758814280) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 134702926594110) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483101701) (lf 1035922481624170540) (lf 7969876220142187741192) (lf 2483101701)) (node (lf 1450149) (lf 7084360466799689891884) (lf 1450149) (lf 1450149)) (node (lf 112713566560397) (lf 1008906379203444790) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 8855446081551400173658) (lf 2056437) (lf 2056437))) (node (node (lf 1695883) (lf 9060728890) (lf 999900282413105174) (lf 1695883)) (node (lf 35737416605713) (lf 954857687458938924) (lf 35737416605713) (lf 35737416605713)) (node (lf 9002984002601856041108) (lf 119855223881786) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 1130493675819008012) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 1117019160485757030) (lf 972878686393663536) (lf 48929945346057)) (node (lf 12953526455) (lf 864790091615698996) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 8486511185782886891584) (lf 15101305037) (lf 15101305037)) (node (lf 3244351) (lf 1130507971080994852) (lf 3244351) (lf 3244351))) (node (node (lf 123158188507288) (lf 7527136356769936703512) (lf 123158188507288) (lf 123158188507288)) (node (lf 15235375299) (lf 100060390441014) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 9150539935839179931724) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309935) (lf 1103500668712976446) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 954862082686615563) (lf 828759097855049740) (lf 13221666949)) (node (lf 783720904639398026) (lf 7822239236948668891180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 954868679756480570) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 1080987064327864416) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 9060401224) (lf 972878684917268506) (lf 10134659219)) (node (lf 132504104607917) (lf 1008900881645305900) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603593) (lf 131948912394298) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 1130488178797658132) (lf 3211535) (lf 3211535))) (node (node (lf 12416393353) (lf 8043555118842196099096) (lf 891820490707484740) (lf 12416393353)) (node (lf 4228341803) (lf 918833285802065972) (lf 4228341803) (lf 4228341803)) (node (lf 105784551419033653416149022) (lf 1080969472141819968) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162443) (lf 1130511269750145062) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 1080947480969412632) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839618) (lf 8043645207327418089526) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1974501) (lf 1026937269984608340) (lf 1974501) (lf 1974501)) (node (lf 3473785) (lf 1103500669518282826) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618414134) (lf 828753600833699860) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 1080958476085575724) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429406412) (lf 126450682888250) (lf 131956429406412) (lf 131956429406412)) (node (lf 2039929) (lf 1130480481410842632) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840614172431630340) (lf 1117009264881107028) (lf 7969849213937586257956) (lf 83418980840614172431630340)) (node (lf 3557072917) (lf 819754093060210740) (lf 3557072917) (lf 3557072917)) (node (lf 53332287234073) (lf 105561572573248) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522841) (lf 1130494776001740822) (lf 3522841) (lf 3522841))) (node (node (lf 1220749) (lf 8264952076524132401176) (lf 8781532989073698357310) (lf 1220749)) (node (lf 69823350956091) (lf 1026919677798563892) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321437) (lf 116556688949320) (lf 15101321437) (lf 15101321437)) (node (lf 3490135) (lf 1130522265135022122) (lf 3490135) (lf 3490135))) (node (node (lf 12148121765) (lf 8855392002071987912728) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 1080963973643829302) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 9150621005030519259220) (lf 1957999) (lf 1957999)) (node (lf 83571943997464) (lf 7231790284410349322248) (lf 83571943997464) (lf 83571943997464)))))) (node (node (node (node (node (lf 548869) (lf 1035911486239457304) (lf 7010438362724686807048) (lf 548869)) (node (lf 15369281669) (lf 1026904284635775000) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 8043699250522946633782) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 9150666041026793046100) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 106507) (lf 1035927976698888203) (lf 882806691967041556) (lf 106507)) (node (lf 1062946280693907596) (lf 864785692227010604) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 954875276826345530) (lf 6107603027) (lf 6107603027)) (node (lf 16712130745) (lf 1130488177992351752) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295408787) (lf 126450683002891) (lf 7453250308979743342630) (lf 14295408787)) (node (lf 1098979476296319124) (lf 8264961099116549947444) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622493337) (lf 8486421113790339317824) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326235) (lf 1130507970141470742) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 9150395792063801491480) (lf 8191327250706466537534) (lf 1302559)) (node (lf 96114251527134608588390430) (lf 98964502921268) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843421) (lf 131948912230472) (lf 1843421) (lf 1843421)) (node (lf 3490139) (lf 1130507971886301232) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 94562832187403) (lf 882806691161735176) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1026904285038542872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1026920777310191670) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 1080989262411497558) (lf 16175194289) (lf 16175194289))) (node (node (lf 918828891447050372) (lf 125351036928011) (lf 7969741119849947774998) (lf 918828891447050372)) (node (lf 12819243183) (lf 1080958476085690412) (lf 12819243183) (lf 12819243183)) (node (lf 1531270608053633044) (lf 126450683002938) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 1130512367248523272) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546404981246148614) (lf 1035951066443415563) (lf 7010555475006696325162) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 1080962874132086836) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 105560230510656) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178801) (lf 1130511268944838682) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 954846689523875864) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 1026919679543509044) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 126450951569480) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 134703731900490) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 8781623031379431981064) (lf 2483200005)) (node (lf 1515697) (lf 8043591158634331406380) (lf 1515697) (lf 1515697)) (node (lf 13758931085) (lf 8855464076158700388406) (lf 13758931085) (lf 13758931085)) (node (lf 2023635) (lf 8855473103149164445786) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 954868679756480519) (lf 7305793441184017317910) (lf 1695903)) (node (lf 11216124835161333678124) (lf 94565114232876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232775720983) (lf 1117015860944044090) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 134702523580428) (lf 3178761) (lf 3178761))) (node (node (lf 10268893333) (lf 136348770959466) (lf 8781505959779352690736) (lf 10268893333)) (node (lf 12953526453) (lf 954862082686779444) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 8486529200181396406336) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 1130514568150859812) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 864774698452910104) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1008906378532044854) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 981896876067078220) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 1103500669115629636) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 981883684142137396) (lf 909828289194442764) (lf 188423)) (node (lf 1417261) (lf 819749698637578284) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1035933474257109050) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 1080989262411546724) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 112159246434380) (lf 828753601907441700) (lf 12013723795)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 136347898544186) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178773) (lf 134702523645972) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 8855211858086892765208) (lf 909835988728627270) (lf 50031738740763)) (node (lf 32439015923739) (lf 918833288486420532) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926708908190) (lf 112157300195400) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440973) (lf 1130522264866586662) (lf 3440973) (lf 3440973))) (node (node (lf 55528894275589) (lf 8043699234030272217112) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 116556688965716) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 1130525566756962392) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 1080947482781679640) (lf 828747002958528520) (lf 286739)) (node (lf 125906229436549) (lf 1116976278525362200) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 918834386655871030) (lf 58829979639883) (lf 58829979639883)) (node (lf 110620845065368920025317422) (lf 1035947767908483158) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155211) (lf 105557411708939) (lf 7305766418486741418004) (lf 1155211)) (node (lf 3288719403) (lf 864785693569187884) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 112157300195386) (lf 6107586627) (lf 6107586627)) (node (lf 2056411) (lf 1130494775062216712) (lf 2056411) (lf 2056411))) (node (node (lf 117108257235077) (lf 1008926172627337306) (lf 891813892429758502) (lf 117108257235077)) (node (lf 34638307680295) (lf 8855256909476329340980) (lf 34638307680295) (lf 34638307680295)) (node (lf 123159866671256) (lf 954868679890862144) (lf 123159866671256) (lf 123159866671256)) (node (lf 3309861) (lf 1130512368188047382) (lf 3309861) (lf 3309861))) (node (node (lf 4228112407) (lf 819738699897421848) (lf 8191327254005001420868) (lf 4228112407)) (node (lf 105565935550638) (lf 981883681927544884) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181475939) (lf 1026940568519524424) (lf 7181475939) (lf 7181475939)) (node (lf 3342687) (lf 1130512369932877872) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335443) (lf 94567060389932) (lf 999900281473581064) (lf 1335443)) (node (lf 1368229) (lf 1035911484293300248) (lf 1368229) (lf 1368229)) (node (lf 182524098199564) (lf 1116992771199778870) (lf 182524098199564) (lf 182524098199564)) (node (lf 974947) (lf 126452293746774) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 7114014727) (lf 828759098526138390) (lf 253963)) (node (lf 16040452267) (lf 954857684774584364) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 8456421434) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 1130522262853320712) (lf 3227907) (lf 3227907))) (node (node (lf 711652314142883974) (lf 1035953267681312868) (lf 7231979454286396899370) (lf 711652314142883974)) (node (lf 9076626847213796245654) (lf 7527136372163099492404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029609626) (lf 8265123235300205346880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391797) (lf 1130525562596212762) (lf 3391797) (lf 3391797))) (node (node (lf 12953313433) (lf 1026904284635545624) (lf 12953313433) (lf 12953313433)) (node (lf 13624713411) (lf 1080962874132480052) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 136347495776328) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391851) (lf 134705074077790) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000343173) (lf 819754097556504628) (lf 7969669056758351577100) (lf 10000343173)) (node (lf 1400875) (lf 810742498040643628) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1116992771199942710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 119855224012890) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 1026926274868150283) (lf 8781623039076013375510) (lf 3288473613)) (node (lf 11216124835161333661712) (lf 8412697176895033917484) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232641372183) (lf 1080989262411497530) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 1103490769752735756) (lf 3326217) (lf 3326217))) (node (node (lf 14563877015) (lf 1117024658312331376) (lf 8781623053369664536624) (lf 14563877015)) (node (lf 136901614280857) (lf 1026919677798449204) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825498701911) (lf 1035933474525855808) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211591) (lf 1130496976098770982) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 918817891968155672) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943859833552900) (lf 1080963973643714614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870067985174806694) (lf 1035940071595622476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424627) (lf 1130534361507938372) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 98963160465419) (lf 7453376395475658784780) (lf 1237127)) (node (lf 3020251173) (lf 954857684640153644) (lf 3020251173) (lf 3020251173)) (node (lf 16040714439) (lf 105561572507706) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 1117019159479009382) (lf 8523800631) (lf 8523800631))) (node (node (lf 29138736029715) (lf 1117004867103031372) (lf 7305676355290286866468) (lf 29138736029715)) (node (lf 12148170915) (lf 1035922480751755308) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 981890277923422272) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211543) (lf 1103490770289606676) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 810731499703140376) (lf 972888582535184458) (lf 85232590957989897410068490)) (node (lf 483373) (lf 8486457135990288580660) (lf 483373) (lf 483373)) (node (lf 122610177917086) (lf 116554004594760) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391829) (lf 134702523826218) (lf 3391829) (lf 3391829))) (node (node (lf 10773348927599370608644) (lf 918817895323631640) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 98531217785703672605851654) (lf 954863182198407222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 9150593983432754987092) (lf 16175177957) (lf 16175177957)) (node (lf 3441023) (lf 828739306377019400) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 810742494416699403) (lf 7305649318299359805448) (lf 1106053)) (node (lf 10846928735012479320070) (lf 8486484142194890063896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 8265096208204882935862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235950) (lf 119855223881814) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1155085) (lf 112155286781963) (lf 8191327227616722354196) (lf 1155085)) (node (lf 3154468903) (lf 918828887084433452) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1035944469373550650) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 1130500272620437512) (lf 2007261) (lf 2007261))) (node (node (lf 14295670933) (lf 119853881704455) (lf 1071957877524906022) (lf 14295670933)) (node (lf 11437512784544503578646) (lf 918833285130829876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554264) (lf 954868681233039424) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260711) (lf 1130525562327777302) (lf 3260711) (lf 3260711))) (node (node (lf 1302679) (lf 8412535036313332006936) (lf 1302679) (lf 1302679)) (node (lf 1581121) (lf 8412724202890844700724) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1026943867054456904) (lf 15369789635) (lf 15369789635)) (node (lf 3473761) (lf 1130525564072607792) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1089541) (lf 1026915282100977708) (lf 7969849198544423469064) (lf 1089541)) (node (lf 12416508041) (lf 1116976278928293912) (lf 12416508041) (lf 12416508041)) (node (lf 14832738507) (lf 981884781439172662) (lf 14832738507) (lf 14832738507)) (node (lf 679987) (lf 8412724223781565628506) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 131948912001035) (lf 891813891356016662) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 954857686116761644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 119853881704506) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 1130534357481406472) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 126450951569415) (lf 7969885246033140170794) (lf 1253401)) (node (lf 12416639157) (lf 8265006135112823734324) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 8855419045659984740416) (lf 14832853197) (lf 14832853197)) (node (lf 3522871) (lf 1130500274499485732) (lf 3522871) (lf 3522871))) (node (node (lf 1843353) (lf 1116976278525132824) (lf 1843353) (lf 1843353)) (node (lf 14161600707) (lf 1080962875072053300) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780391) (lf 136347898544200) (lf 65428391780391) (lf 65428391780391)) (node (lf 3162479) (lf 1130511271360757822) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074117765) (lf 98965106786356) (lf 7305658327697637818380) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 819749694074175532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1116992771602710582) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 9150612004428334268512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 105562445267008) (lf 882806692369694746) (lf 1812111379)) (node (lf 16174686383) (lf 9150566939844758159404) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215052822) (lf 1080990361923141690) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260685) (lf 1130525561656688652) (lf 3260685) (lf 3260685))) (node (node (lf 14563877013) (lf 7084324427007554584600) (lf 972881985465417790) (lf 14563877013)) (node (lf 16711622809) (lf 1116991671688036404) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451407) (lf 1116998268758081600) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342663) (lf 138001058676774) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 1026904284635660312) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 7527136373262611120182) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974503) (lf 112158642618444) (lf 1974503) (lf 1974503)) (node (lf 3408249) (lf 1103503967784779846) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40133852209157) (lf 1116991672963498036) (lf 7010438369321756573716) (lf 40133852209157)) (node (lf 97318390292645) (lf 1026915279751823404) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079629) (lf 119852807815226) (lf 16175079629) (lf 16175079629)) (node (lf 16712130791) (lf 136347898544234) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 1035944471588290644) (lf 1071957877390688292) (lf 46732801155093)) (node (lf 819754100241744018) (lf 1116987274044571692) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48933972287513) (lf 105560230395968) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326231) (lf 1130534358286712852) (lf 3326231) (lf 3326231))) (node (node (lf 1269909) (lf 7822230218754297856024) (lf 1071978769453793374) (lf 1269909)) (node (lf 1564735) (lf 954862085505450036) (lf 1564735) (lf 1564735)) (node (lf 23623114846) (lf 116555346772040) (lf 23623114846) (lf 23623114846)) (node (lf 3539285) (lf 1130512369530224682) (lf 3539285) (lf 3539285))) (node (node (lf 99517413499043) (lf 8412670144302153367576) (lf 99517413499043) (lf 99517413499043)) (node (lf 126457193447558) (lf 1026920777310076982) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676909) (lf 9150611997831264501844) (lf 15906676909) (lf 15906676909)) (node (lf 774702707851493400) (lf 5534689829625983565832) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 1597573) (lf 94561892663307) (lf 7231916385199915925512) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 8855446045267516456984) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 8855392018564662329398) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 24696987758) (lf 1117015860944044118) (lf 24696987758) (lf 24696987758))) (node (node (lf 9887797121270128132100) (lf 119855827861562) (lf 7969732112650693017622) (lf 9887797121270128132100)) (node (lf 7449468967) (lf 1008900880974020652) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 116556688949306) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640414) (lf 1130507969201946632) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47830433718291) (lf 119855828156506) (lf 7305793449980110340134) (lf 47830433718291)) (node (lf 101717107859607) (lf 1008905279020417076) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 981890277923536960) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 1130496975293464602) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 819738703521300504) (lf 12819095707) (lf 12819095707)) (node (lf 12953575601) (lf 9150593965840568942644) (lf 12953575601) (lf 12953575601)) (node (lf 1035953273856082082) (lf 125351439925320) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391845) (lf 138001461477438) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630585349) (lf 94565113888779) (lf 8191237149027105013768) (lf 4630585349)) (node (lf 12416491657) (lf 810742495758942252) (lf 12416491657) (lf 12416491657)) (node (lf 121509793849485) (lf 9150593966940080570422) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 9150593986731289870426) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 8456192011) (lf 1071957876451164182) (lf 1302663)) (node (lf 62126769446957) (lf 981879282807259180) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 1026943867054456890) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 1130494775330652172) (lf 3482023) (lf 3482023))) (node (node (lf 48929945329673) (lf 1117019159478976523) (lf 999900284157935664) (lf 48929945329673)) (node (lf 136902151184567) (lf 8855301945472603127860) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843421) (lf 1008911876761583680) (lf 1843421) (lf 1843421)) (node (lf 3277119) (lf 1103489671851704356) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 7822284261949826400280) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 918834384642457654) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238163494748198) (lf 981896874993303628) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375473) (lf 1130522266477199422) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221798021) (lf 98961818288135) (lf 7010555458514021908492) (lf 13221798021)) (node (lf 783720904639398026) (lf 819749695953223724) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695947) (lf 105558888153146) (lf 1695947) (lf 1695947)) (node (lf 2007221) (lf 1117015861346893920) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 123154362794056) (lf 999900282681540634) (lf 10403094675)) (node (lf 16174817457) (lf 9150593961442522431532) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882133) (lf 136347495776314) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 1130494775867523092) (lf 3244303) (lf 3244303))) (node (node (lf 14563877001) (lf 8264916047727113371672) (lf 909834889216999492) (lf 14563877001)) (node (lf 4228341787) (lf 8043699249423435006004) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424664121374) (lf 1116998269160849472) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195211) (lf 1103490771497566246) (lf 3195211) (lf 3195211))) (node (node (lf 55528357404707) (lf 1116976278525247512) (lf 55528357404707) (lf 55528357404707)) (node (lf 954875284410613892) (lf 8265006136212335362102) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2040037) (lf 1035944469373567060) (lf 2040037) (lf 2040037)) (node (lf 3506553) (lf 1130522267282505802) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205138888510980100) (lf 100064886849590) (lf 7231871355800711905300) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1116987273641410604) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107962574) (lf 7114129466) (lf 16107962574) (lf 16107962574)) (node (lf 206716307161176) (lf 1103463281693196296) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981059645083369476) (lf 119855827861590) (lf 8781505953182282924068) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 7527091336166825705524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769369) (lf 7822338327135587500096) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162395) (lf 1130496975025029142) (lf 3162395) (lf 3162395))) (node (node (lf 1810581) (lf 8412526029114077249560) (lf 7969885257028256448574) (lf 1810581)) (node (lf 69823350956087) (lf 1035926877187522612) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321433) (lf 119852807929928) (lf 15101321433) (lf 15101321433)) (node (lf 3178841) (lf 1130525563669954602) (lf 3178841) (lf 3178841))) (node (node (lf 11611185285) (lf 9150539907251877609496) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 1116992771199664182) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 1035944470984310868) (lf 62129856929895) (lf 62129856929895)) (node (lf 83571944112152) (lf 7305577260705321746440) (lf 83571944112152) (lf 83571944112152)))))) (node (node (node (node (node (lf 286727) (lf 1035911484024225803) (lf 7231799291609604079624) (lf 286727)) (node (lf 99517413499013) (lf 1035911484024733720) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033081294923) (lf 8265060179407863906358) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076833871) (lf 1080980467258097748) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 221195) (lf 100064618692662) (lf 891813891221798932) (lf 221195)) (node (lf 1062944631225090188) (lf 8265006130714777223212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 981896874993221690) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 1103472077786349576) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117110136283283) (lf 131950455947350) (lf 828759099599880230) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 8412535051706494795828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762026649) (lf 918839884214009920) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178789) (lf 1103489670912180246) (lf 3178789) (lf 3178789))) (node (node (lf 2080595991) (lf 810731504266543128) (lf 8781623061066245931070) (lf 2080595991)) (node (lf 96114251522628260181950494) (lf 8265123228703135580212) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843417) (lf 136347495612488) (lf 1843417) (lf 1843417)) (node (lf 3211615) (lf 1103489672657010736) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1204363) (lf 918828887084204043) (lf 891813890416492552) (lf 1204363)) (node (lf 11879637157) (lf 8855464059666025971736) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 1035927976699150390) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974509) (lf 1117018059967332438) (lf 1974509) (lf 1974509))) (node (node (lf 139275) (lf 125353654517818) (lf 828755799991205910) (lf 139275)) (node (lf 16040468655) (lf 1116987273641525292) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522401300) (lf 7114244154) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 1103492968507588616) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 1117015861950873696) (lf 882806693443436586) (lf 84023517546408279848181766)) (node (lf 7010591510958326464662) (lf 1116991671687921716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1080969471202082880) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 1130512368456482842) (lf 3211569) (lf 3211569))) (node (node (lf 1302681) (lf 83568655548440) (lf 1302681) (lf 1302681)) (node (lf 5033730115) (lf 1035926877456089140) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 1080990361923141704) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424615) (lf 138002266783818) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630683653) (lf 94567329153068) (lf 7305577262904345001996) (lf 4630683653)) (node (lf 1450121) (lf 8264952087519248678956) (lf 1450121) (lf 1450121)) (node (lf 14832738445) (lf 1026920779055136822) (lf 14832738445) (lf 14832738445)) (node (lf 2023603) (lf 1035947769519194202) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 954868683179196480) (lf 7969876227838769135638) (lf 1695919)) (node (lf 11216124826914795126800) (lf 1080958476085805100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 123153758814266) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 138001058463756) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 9060728938) (lf 7305793455477668479024) (lf 101715094462613)) (node (lf 136902151184565) (lf 98961818452020) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 1026926275271098432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293509) (lf 1103500666968145956) (lf 3293509) (lf 3293509))) (node (node (lf 3422871587) (lf 8855301930079440338968) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 1026920777309962294) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781959) (lf 1008918473831350348) (lf 16577781959) (lf 16577781959)) (node (lf 3506545) (lf 1103503967650562116) (lf 3506545) (lf 3506545)))) (node (node (node (lf 319495) (lf 1026919677798285323) (lf 972878683977744396) (lf 319495)) (node (lf 26941055131685) (lf 864785690750566444) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 105560230330426) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 125352782151780) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1026932871938015243) (lf 7305658340891777351716) (lf 14161207443)) (node (lf 3959873587) (lf 1026915281496997932) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 918839882200711232) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 138001058529300) (lf 3195157) (lf 3195157))) (node (node (lf 10404224882845061103626) (lf 9150359763266782461976) (lf 972886383511928902) (lf 10404224882845061103626)) (node (lf 11584834533905444192282) (lf 954862082821095476) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123160269373598) (lf 1080976068271767624) (lf 123160269373598) (lf 123160269373598)) (node (lf 3457357) (lf 1130525563401519142) (lf 3457357) (lf 3457357))) (node (node (lf 10773132750418740527108) (lf 8412634115505134338072) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630151028807) (lf 9150449851752004452406) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098538) (lf 8412724220483030745172) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359103) (lf 1103512765085892696) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 1116976279532273688) (lf 7305604282303086018568) (lf 548883)) (node (lf 8412526040113556504708) (lf 83571340132376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 8855355989767643299894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332299202606) (lf 119853881704534) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269899) (lf 9060286522) (lf 7969849205141493235732) (lf 1269899)) (node (lf 3288719399) (lf 8855301941074556616748) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 116554004594746) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 1103475376321282056) (lf 2056429) (lf 2056429))) (node (node (lf 117110136316053) (lf 1035947770123173978) (lf 909828290939273254) (lf 117110136316053)) (node (lf 30239992635415) (lf 819754096684089396) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454554264) (lf 8265096213702441074752) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162407) (lf 1130514567211335702) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 7822239225953552613400) (lf 8781623064364780814404) (lf 6375596055)) (node (lf 105565935550622) (lf 8855419039062914973748) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778806339) (lf 119853881704520) (lf 6778806339) (lf 6778806339)) (node (lf 3375457) (lf 1130514568956166192) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 94563771711499) (lf 1071957875511640072) (lf 1597587)) (node (lf 12416589991) (lf 1035911485635477528) (lf 12416589991) (lf 12416589991)) (node (lf 1495237412451287052) (lf 100064014549046) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 136347495776342) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 9060565050) (lf 7969786155846221561878) (lf 385055)) (node (lf 12819226791) (lf 8265096202707324796972) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 1008926169741606970) (lf 121510599237829) (lf 121510599237829)) (node (lf 3252619) (lf 1103503963624030216) (lf 3252619) (lf 3252619))) (node (node (lf 819738705199775878) (lf 1035953265466703883) (lf 7453340383171314171946) (lf 819738705199775878)) (node (lf 9076653869361651826838) (lf 7822284277342989189172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 8412697187890150195264) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522869) (lf 1130534358689366042) (lf 3522869) (lf 3522869))) (node (node (lf 15100797081) (lf 1035911484024504344) (lf 15100797081) (lf 15100797081)) (node (lf 14161584323) (lf 1116991671688314932) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 8456585288) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 138003608961118) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074084997) (lf 98959939239947) (lf 828752500785184780) (lf 11074084997)) (node (lf 58827831877675) (lf 8855247897879028072492) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 100064014712886) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 1080983765792981082) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 1035933474257109003) (lf 828753601236353050) (lf 3288473609)) (node (lf 11879702701) (lf 8486484153190006341676) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 1117018059967332410) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 1130512367516958732) (lf 3178765) (lf 3178765))) (node (node (lf 119307280507017) (lf 136348771008632) (lf 882809992917844030) (lf 119307280507017)) (node (lf 12953526425) (lf 1035926877187407924) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 8855473088855513284672) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227975) (lf 1103478676869480486) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 954846689523990552) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 1116992771199549494) (lf 117111747289283) (lf 117111747289283)) (node (lf 16711999717) (lf 1035940072937799756) (lf 16711999717) (lf 16711999717)) (node (lf 3506547) (lf 1130514570432561222) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1368199) (lf 98965375500340) (lf 7969885229540465754124) (lf 1368199)) (node (lf 24741897609229) (lf 94563771826220) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 112155286896698) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 9150666050922397696102) (lf 7986798679) (lf 7986798679))) (node (node (lf 46730922074131) (lf 116557292945492) (lf 7010555471708161441828) (lf 46730922074131)) (node (lf 12148170899) (lf 1116987273641803820) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 1008911876090298432) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 1130512368053829652) (lf 3227927) (lf 3227927))) (node (node (lf 14698143899) (lf 7084360455804573614104) (lf 999910180299456586) (lf 14698143899)) (node (lf 532533) (lf 954862084163272756) (lf 532533) (lf 532533)) (node (lf 1843297) (lf 981901273039798344) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 138001058709546) (lf 3424597) (lf 3424597))) (node (node (lf 11611185315) (lf 954846689658306584) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 100061330079798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177933) (lf 1008922873220038740) (lf 16175177933) (lf 16175177933)) (node (lf 3473791) (lf 7231754255613330292744) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 810742500255236140) (lf 828753600028393480) (lf 1138821)) (node (lf 10847144907794593103878) (lf 981868290106933272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 8412670160794827784246) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436039342) (lf 1026943867054456918) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 9887652990688889487364) (lf 116553870163979) (lf 828747003898052630) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 954857684640268332) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 116555346772026) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 134702523547656) (lf 1941725) (lf 1941725))) (node (node (lf 117110136283269) (lf 119856096428122) (lf 7231979452087373643814) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 954862082686664756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 8855392024062220468288) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 1130534358420930582) (lf 3309863) (lf 3309863))) (node (node (lf 1564831) (lf 8486322012608304431128) (lf 1564831) (lf 1564831)) (node (lf 4362592305) (lf 8486511179185817124916) (lf 4362592305) (lf 4362592305)) (node (lf 15369789603) (lf 123152416637000) (lf 15369789603) (lf 15369789603)) (node (lf 3490145) (lf 1103512762401538096) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 1026915279751708683) (lf 8191210127429340741640) (lf 872488965)) (node (lf 1515687) (lf 6715425585324827770924) (lf 1515687) (lf 1515687)) (node (lf 15906480331) (lf 981884782781349942) (lf 15906480331) (lf 15906480331)) (node (lf 1666396739890462770) (lf 8486511200076538052698) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302667) (lf 136347495383051) (lf 909828289865531414) (lf 1302667)) (node (lf 1450033) (lf 8855392013067104190508) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 1080983764853276730) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 1130485979237498892) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 126450951569419) (lf 882806693846089776) (lf 13745439023113)) (node (lf 101717107974297) (lf 8412580087702768582708) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810651) (lf 981890280339488832) (lf 1810651) (lf 1810651)) (node (lf 3391803) (lf 134702523777060) (lf 3391803) (lf 3391803))) (node (node (lf 1843393) (lf 83571339903000) (lf 1843393) (lf 1843393)) (node (lf 15235342531) (lf 1116991672091082804) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 8486457149184428113996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244399) (lf 1130512370872401982) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221601413) (lf 98960878764043) (lf 828755799320117260) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 7084369473998944649260) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 105557948629050) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 1026943868799320160) (lf 2040053) (lf 2040053))) (node (node (lf 3422724115) (lf 112155286896651) (lf 891813891624452122) (lf 3422724115)) (node (lf 12953460909) (lf 981879285223211052) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 1117019159478976570) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 1130534357749841932) (lf 3293453) (lf 3293453))) (node (node (lf 119307280490633) (lf 7822194189957278826520) (lf 999903583229689918) (lf 119307280490633)) (node (lf 9150449853405433594008) (lf 98964502806580) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364451359) (lf 105561572851776) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457353) (lf 1130507971215212582) (lf 3457353) (lf 3457353))) (node (node (lf 15235113123) (lf 1035911484024619032) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 7822284278442500816950) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040039) (lf 1117004866230616140) (lf 2040039) (lf 2040039)) (node (lf 3424633) (lf 1130525565549002822) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40133852274697) (lf 98964502642699) (lf 7231799298206673846292) (lf 40133852274697)) (node (lf 97318390292621) (lf 1035922479140782124) (lf 97318390292621) (lf 97318390292621)) (node (lf 15034073292) (lf 123151745351738) (lf 15034073292) (lf 15034073292)) (node (lf 16712130743) (lf 1117024657439916144) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836929063844724740) (lf 1035944469373550603) (lf 7231979450987862016036) (lf 10182836929063844724740)) (node (lf 1482805) (lf 819754092120686644) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 1080969471201968192) (lf 66526426865689) (lf 66526426865689)) (node (lf 3424537) (lf 1130488178931875862) (lf 3424537) (lf 3424537))) (node (node (lf 1269901) (lf 810731501582188568) (lf 7305793463174249873470) (lf 1269901)) (node (lf 35738356244535) (lf 981883680853770292) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818520) (lf 1080980466318344264) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359063) (lf 1130514568553513002) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565667) (lf 8486457120597125791768) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457663250566) (lf 1035927976699035702) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906480301) (lf 1035944469642133588) (lf 15906480301) (lf 15906480301)) (node (lf 83572212318232) (lf 828743704423596040) (lf 83572212318232) (lf 83572212318232))))) (node (node (node (node (lf 1138823) (lf 94567328596012) (lf 7305703361494888349704) (lf 1138823)) (node (lf 12282290339) (lf 9150593950447406153752) (lf 12282290339) (lf 12282290339)) (node (lf 981897982156300426) (lf 9150539923744552026166) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 202317723713584) (lf 123153758814294) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11610988677) (lf 119852807700491) (lf 828753600967917590) (lf 11610988677)) (node (lf 7449600047) (lf 1026915279751938092) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522516036) (lf 119852807929914) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1720444884563640382) (lf 1103489669972656136) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47832447000599) (lf 119856096591962) (lf 7969876236634862157862) (lf 47832447000599)) (node (lf 105015642841255) (lf 1026919677798334516) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275482) (lf 1008911876090413120) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 1130500273828397082) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 864774695634288664) (lf 14966579355) (lf 14966579355)) (node (lf 12953526449) (lf 1008905281033994292) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 1080989262411497544) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 134703329247300) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409392645) (lf 94567328989228) (lf 7969885227341442498568) (lf 1409392645)) (node (lf 1515685) (lf 7527082324569524437036) (lf 1515685) (lf 1515685)) (node (lf 130305886871693) (lf 1008906380545622070) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 1026940568922259546) (lf 2007251) (lf 2007251))) (node (node (lf 1433735) (lf 9329164346) (lf 7305766419586253045782) (lf 1433735)) (node (lf 62125695672337) (lf 1008900880974135340) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834291348) (lf 1035951066443415610) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 1130496974353940492) (lf 3514795) (lf 3514795))) (node (node (lf 1261056275853262868) (lf 126452897923174) (lf 1071957878195994672) (lf 1261056275853262868)) (node (lf 12416639129) (lf 9150449850652492824628) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 8855446067257749012544) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 1130511269615927332) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 864774697110732824) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 954863182198292534) (lf 1613893) (lf 1613893)) (node (lf 16040911075) (lf 112157300277324) (lf 16040911075) (lf 16040911075)) (node (lf 3408241) (lf 1130525565012131902) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7231862348606289805445) (lf 98965106901044) (lf 7305703363693911605260) (lf 7231862348606289805445)) (node (lf 95669055742090) (lf 8043600165833586163756) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695943) (lf 981890277923356730) (lf 1695943) (lf 1695943)) (node (lf 2023543) (lf 1035953265735155812) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 126452897726536) (lf 7969849208440028119066) (lf 12013707411)) (node (lf 1080969475564880044) (lf 1008900882987483180) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106603545) (lf 8456585274) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260687) (lf 1130496974890811412) (lf 3260687) (lf 3260687))) (node (node (lf 14564139161) (lf 8412490000317058220056) (lf 972885284000301124) (lf 14564139161)) (node (lf 3959775259) (lf 8265060178308352278580) (lf 3959775259) (lf 3959775259)) (node (lf 105785658223678075989245982) (lf 112155958018120) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244363) (lf 1130512369261789222) (lf 3244363) (lf 3244363))) (node (node (lf 55528894275619) (lf 83571340017688) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 8412580088802280210486) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2040049) (lf 116555346788436) (lf 2040049) (lf 2040049)) (node (lf 3539321) (lf 1130525565817438282) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205143286557491204) (lf 954863182198259719) (lf 7231916391796985692180) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 94566456180780) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107962572) (lf 131948912115770) (lf 16107962572) (lf 16107962572)) (node (lf 25233924214) (lf 1130484879457419272) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268876947) (lf 123154362794070) (lf 7969876235535350530084) (lf 10268876947)) (node (lf 101716973740181) (lf 7822239241346715402292) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426767385) (lf 918839882871832640) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 1130500273559961622) (lf 3195163) (lf 3195163))) (node (node (lf 1810573) (lf 8486313005409049673752) (lf 8191246185913173721150) (lf 1810573)) (node (lf 69823216705591) (lf 98963160743988) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321433) (lf 123151745466440) (lf 15101321433) (lf 15101321433)) (node (lf 3391835) (lf 1130534359763107882) (lf 3391835) (lf 3391835))) (node (node (lf 15369347237) (lf 954846692342661144) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 100064014434358) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574827) (lf 1080980466318524500) (lf 69826572574827) (lf 69826572574827)) (node (lf 83568655269899) (lf 7969660047360073564168) (lf 83568655269899) (lf 83568655269899)))))))
set_option maxRecDepth 524288 in
private def p34776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49963f186fea4c31a3c142828901220aac9305263851249860e68262a487065c346856d2486158a92fc4670ad949763f0874aa4b7065c152839d072102b60568fb295e71934321806d00de0cb457940ad815a495a92cc6a70d8a01e292bc197247b0e6c1c85227833a485a056c0ad2461468e06d812a815b48ec7bf80ad054a3e641338f4b04d63b5c1578f6906160c6c78b817702f6468a8d6c6f10f721c528d1cf2f01b2061c0338ef5047a3ad409b8039019e2b560908079159b1bac55fc7e10d890b963f186e6815b0e3c1c68acd0d1a0b9456b8197071e0e44157838d015a48ec7bf864d0c860dd478b832d244e0d0419f866b15aa256c34f91a723451a8e212840e85cb0b941c7c39b1f650b961c68acd24763dfc55f923d07220abc1c68af114fe02b4351838f0c9a190c78b832d244e0d0419a833f090e2bd452989690cca468c17291ad0fa649263f487c8a47b1a340d281a1033a3fac78b8f2f0a323f848f78fd9099a2b2a91dc09124752afe3469239011248f41ca8abf032e02b4906924907260c2c1918f6900ce071414a82150e261abc36e80b5073a01b47cc80cd019e3b5c75a92558096494e0a48080a493483434680b9018e0a2c15782a5245e3da47cc8f2f00ce48b428c80cd24923f82928c439083d48f691e8abea493107c21c8ed6a44f492406880d9244d2afe55f924f9fd6493634691c2957f3c5c0328197015a1a349068553157e022c28c8f2f011e05cc91d80d11efe49241ca924d07260cec7d9524d815a0a2c1528f99245a0334925c1771dad4926032838d07220c2c14582af02523da4923c6f3038a0854922c6b70e2d2afe2a58553032e1a347f0809324763dfc55f8a6f06be3cbc0b9802f0846490e06381b7072149063f587ad8fca1eb291fc717016a1adc370523d959a0e32917c68d245d48ee155825ea473470c7f540ad815a3cbc0c38f171f6648de18d923187360e32056c0ad015205d40bb8ef51dae00fc04b86d10d561c9c0c280af015248c41c88395073a0b0c7cc5235838a0852918c1850d1a02e40639231246715b47f552318d1a063c0c58f171e5e48be0718172a45b0b0c915c0b50e4a48a63f086d8a41b1a3422b845323f73f648f78fe095e702f405f83928d47177435147c38966046235ec6bd0f851a8e3518af506ea176c2e88af315d62b6633486c3a3f61a7a351c6a309ae0dd456486c30cc64832361c6a309ae19f43e986c306ea2b2456c920d8ba22bb256cc7a515522bc42c885b907d22b2a564c661241a1a7a351c5dd15b21a8c2ed8af28d471a3456c8ad515ea0dd430e87bd0d861f9c35185531591489e79792178d1a46a6047817295b30dd456c4ae788d615b256cc6bb15523fa42738aca8d7719848d4438f86ea2b9c1c78ae50cc21a7c3f386c30fa61aea566c31b1f651aee57386b98cc219fa1c7c6bb0d723fac2bf9217071d1ae63468acd24522b9a1c7c6bb15ce0dd4530866d244e2b941c787cb0d721fac34f46bb8d1a2b345738ad90a963fac0d286bb018e15a2914c55315810e3e1c68a7514c20b9c573866d0d1a2b3457186430c76175c57085910c6e12141a88ab10a061a2a1c6c38f01860e32913ca6115ce0dd433691a8a44b0acc30c80c507211cd627c91f88d77069435d83928d831b0439a46bf8ee61a0435f87dca43f483c906d21f0fcd1aee1ba8ad90a8a1aec5728ae70cc248843f386c30fa64832911c6630cf9488633086a08e5b1f94396521b8cba486a90fc6c30fa61a0235dd21709ae2b041ba854515ce19ac35087ed0d761de43d38a9f15ce487c2eb8ae0a43f19ac1f4921d0c6216e43028ae2a43b19bc1f484cea4370bac1825219818e15aa90bd21515132a241b48a74a42b19dc32b833d0d15484e3308680a4231dbc250520f8cda1a82398c7e90e61483634084f9153d482e08f8314a413195c1a8868a8f9b1f3431b476f8fb21dba37cc6bf0df11cce35d87330629481e267876b0eef1fa43bb5205805a00bc2ce52038ce61394900c11f09a1096e155825aa3ff0aa412e448f890a123c1e580130e861f8435251fd8d3a47ee30e87e70fd21ef28fcc67d23ef15c43eb87d90f2547d626d91f38906127a8f8c019005e0f728e5c3b3239547be04984650766108a8f6c2c723d71c3c8f4c7e10e490fc603883f082a301ac0a88080a3cf1d448f2c7b90de1074605d80c10065073e0e781d10ca9478e038846507e1478634491df82be14528eec46f0191476e0cc85648aeb152c2ba51d980d6475e0ae8080a3ab145c8e191c6a3a7055428a51d18bee1a628e7c581239b118423e51cb8126119420d51c98b0a1a628e3cea90a323ac28dec093075a46f22b3c45f00e20eac1f945638ace03142b151c588be11f28e1c199238316042308568a37f01ac04051bd8866117420d51bb88be0fc28dcc20d03f200ca8dbc66709fa1a028dac64b0c7e46ce2a18698a36319fc2d191af8faa1e763f2879ca35b163431b51ab8cc217342fd91a98cfe1a7c8d3c7d3234b1fa43f351a38cca13ac34045098c8a18fc1a185090d1537ae8d18deb09ba386a8d1c4e309de37828d0c6670d012ade68b8371156d467e2498495006546760e982a90449466e2a384870a3946662709194a32f465c27184e719dd465e67584f91a3d308e8cb8bef09f2308a8cbc4e309ce2fca8cac3e90805) (ReplayFast.packedGroup 6 0x59493880cf25864752561c1a1014e02b43468aeb1586116c22c91c31fad2bae03680cf019a39ec0a48081003204b2561d2611ef603a432186490b9a029c056923701124a7c0d0922f05261a34321863b23864ae41358acf15da2a8494292cf0d162bac561855309ce3f9295cc0891d7a3ae476a92b908254a16149868d159e29dc5748aed0bfe4a127bdc0e9253e190c32485cd034248bc05680a705261a3496492b31e9a3c747ba8e9108b2033c95e8ebf0e960ffc1fe8f7b1ee646f47bb91c3259e4aec7be851912254b3e0d0922f00da1a440a6858703760e248d18182a59b1b643f086cea57b4b3496480e925663a447ba808d257a0ff47b9844500ae0292966c0a7259203a49598e91019e02b47ba84591e9a4a7c1499261011a4af41ff83fd1ef63dcc22292bb018e4b2e2c38476a5670244155825f25664982964c1a1245e4b0a963c0cd04e60b1a962ccd90bfe334a961c06d24a61a44960c04b009a060a3a5c03724fe01f410b86c500221a9c3a583eca4a3117492852bf88aa11647e7527f8e1e1c5c35386b70d8a1d4c93f52bd81d24acc046929f015a029c1498f4d1eea3a4422c80cf2576031c9288f7707520fb43a587530d4e1adc362871700fa000c10b52bb834248bc78e927700da0e4c064830b08c2086c7be92b98e26062c95bc6af256b1b7405a52b3811a0684155825f072609e418d824aa55f02d436c86dd0d4e1abc362874f24ff49fc03e52ad8fa21d3a954c2ab1edd4a160d0922f07220e4c1ca830b05961c9435386d90e1e02d410d9284a54f1c5c3c58752a53f019c0348f5ea50b059478d5243842e20ee0de82628d6748dc7d74413838a085a053c0e9015a20ec94286b300da49547a881a1256a3dac0e2922f1e3e01b4053808d053a019c34692372386092c7ca805508261aac38892ad042e0c2c2d785b707263e3406383f688270234953871d0eba490c9288f8f0bc6146412a841304ca10940525251811a1a3492846b3a50a02a441d80ad01d23d4414e80671dfe065c95a8f6b038a4aa474a8177253e3c7c10a80d90e2a1acc3788121026e05ec77152a984923e0a942c197107602340748f51015a4acc95a8f6b256e02fc06392a9250a4aba954c1c5254e0a74033868d245e3c7c95c82170b5e16dc7c691ef25523e3c05a85e30db61aac3ae88471f2a146420a83a307e54ae69178f1f254e0a7403387130d5e1b7405a818b108e3e5295bc0e91ea202b441d92b51ed6071404692b3254e0a74033868d0c9a1924321839107260cec1858af3065a0854064922f0e263c7c35786dd016a062c7ca846b08ce17347c68f8f0b6e178c66981651c854ad6046864d0c860aac12f827907220e4c131833b0036008c196925304954ace04380891e3e3dac90b82ab256300b413152afa54e0a7403380b50dba1abc389929f255b019c10a9235037a3dac1558262a53f0c2c94f528582ee4a12955c1b70ad14aa6346922f1e3e062c2b68f94907720ec94fc38d07363e0a41dc0e9015a065c7a8926124763dac0e2829d00ce0c2c10a87130d5e1b747618085254e1934321883b016a032c74a929f04920cb2953c68d08aa1164952cf8f23de3e3294fcec3010a1a348e18f9508b602d40658e95245e1a440c18151809a0542921c45b08ba117c7c78f8d0bc60ea428c841490771a3441d922f1e3e062c8e18f94a45f023c91748478d1a15b241dceff031e490c7ca40e9815a0abc0749261253e211c0c2839107260cec19182231f060e540c280a905320224037868d1d8e09ac41d82c30e4a1c9c35386ab0e361b448e1928b019205d422e8097000600fc12a85e31de1211e056929f01d2498491d82af00de065c92b839107260c8c1118f831d8e0e5413592a3089e032441dc847107e181441d52a3811209ac0668006a54347bc7eb529f81d2498491d9278a53b034406c92271e394a6e79391ef1e514a6603c800102410b2616480b4a52f025c16192958da24a4e3f18726a52311740644d5b8fa21bba6a7cd5b1aa618146a7528f8dde4a363e886dc81d308b407442c98dc20b24395c6b70e554a2e9438f2d031e3bda943c18703163c5293fc00507d9001e149868d058648b4392800700ca01a43538efd1e1a1c6c8f782550bc63c3a93bc08701123c72074c2af011a49d403780ad0d1e1934325828324ee065c1c88393072a0c6419180c902ee05ec074927f1ede3c0c7c18f210532061c94352898c0a292a943c087089e0234325864900ca48b40678e990096117422f80a503a211141de5281a5024a0c13392859e3e061c77f52839e3a061c77e52819df2061c78c527f9f063ce41338f6ea4fb1d7420846eb8fc21baa914c079016a48a4362527b899a04a293cc2371edd49de157821f032e0e4a79fcf3f1d120ff47a1527583a6098a939c5af07dd49b61cc8319071909ee185839524d902b6056925b1f3102b613d80ad0d1e0adc14182ab24ae3eca938c28f00ce02d491686dd072a1abc1c687130616085213dc19704f549be91a839506160e3255fcabf0e1d49a6346922d241a48e21c7c187024109ee938830b24d202b413d8f9924de3ad4067806304f23dfc146838f07220abc0bd8f691dea48d401c870f0d4e1b1403c8fb3026e0c6c78b5271871e0e32937c23d1f6549b616191eb042949ae3f0870ea4d302b4933d25b24c1)) (q (ReplayFast.packedGroup 6 0x115404580a705264aec0c3926f04ce09ac11f8f1902ee3aea6a7cd4d1a9e18046ab526f838a019c12a871b0e3a1a9c35587250e2249bc16152bd869e0cfc1c652bb838a09a493852b3815a029c128808b08aa34cc946929325664b2495d923b253a019c149819724ae031c96781771d7e09cc95e52cf81161a349418f1d016a1b6c35586ff02d214642b68f7ca59348ec06780cd1d223afc035815b0c214aee91d92c925764a0a964d271037e4af611f8f32a57748ec0ce921701ba3b7c0338293073605dc1c68ebf061600fc04b86cf0da21a9c355870f0e4e086c16385fd0c022bc2959d28d0d1e4acc95cc23f05054ace12880e912294a4e9468d33015a094405380e925264aae48a8efca527022c149868f049a178c0e28249047e3a0c77c8283019e099c91b825515e2180438e9293058d4a361288f0301d209442a780c7032e190c326832d071a4a340c7868d25563eba946c0e904a2153c15586430c9a0cb41c683951a6602b422a808b014e0a4c3468f6f0bc64a8c76381771e4203648e18faf0a324a340678e99009647647d5929f898a383a946c067016a1b6c35586ff02d14a161338eba9a6703a46998f54a4fb00e403c522b8d1a063c9558f669a6702b407480a704a224547a685e30d1e0e6c11f82831e62099c53c836915192456155854f8c9a190c0cb9257065a0e4a128c0e91a660942162cf610b6e3f3a128c251034248bc05680a7052603a434692770a9e0b141b289151ec2024c71f85b50bfa494422e91bd1d7a107c7ad826b0086109416392950135392e3f186d0926b48ac16345b581d2029c71f80ad126a16d271fc0cd15a3494475e45b5815a03a434691ef1ebe116494f80a7052638fc16387250d4e16d4568925124c138fe1338f31047e3d5249ac60124a2498475e826b15e1245605680e9034248bc12882c506ca153c93b80a70d1a24548f7893504ce3d1411f8fa6922b02b42db81c500ce029c1498fcf1c7e181c12a871b0e3a1a9c35587250e2248d4185838d072a0b0c06689148c0f02b42db80a70d1a181c302925124c23b3c56b8a7f019a05949384e3f815a16dc053826b122b4944767451b861648d21b2c68d1e363ca42db91ef1e4d0b160d0922f04a216bc07480ad058a3c6c2db8f2700da38fa162c0ad0a9e068412880a701d20dd41b2922f24ee178c48a8f6723aa3d7c2d8929f0bc61154149868f0a3609a41af85b514f2337c353828303f618043928b2306de0b1228dc68f0d1a146c0ed826705062b4248ac4550b5e01b4149818b0a3224547af8e3f88be0fda48ac68d122a0ea420a875d0d561b6c05a80cf25863a322dac6d90e36095412b81c102ca3cc405a8241019e3a321b2c0ad0a9e0684917927704a2029c13483648a371a3472686011c92177c2ed8e4b1c7e168c91091a50f350d962d985b5038a019c2f182930d1e1a3412a871b0e3a1a9c35587250e2248d4185838d072a0b143008af11c9a337c14181ff0a360d940ed8e670b46492631b92490f3549561af8cb48a9f0684917927704a202b4053829301d21a347a68f1d00ce16dc7ba91ef23aa49547bb8f7d08aa062c28c80b50db21b6c36e86a70d561abc39286ff0e2649f410a830b071a0e5416586010bfa3932128c1a1245e02b4053829301d21a3412891ef23aa153c6998f4d1efa3c747bb845b2509495603680cf019a3a4492a8ebea50b06848ea8f7d0a32062c0458067245e4a1405a80cf25863a42942c08b00ce1b6c36e86ab0d5e1bfc389821724fb00340b44d3381220aac12f92b324c201b492a454f834209448ea922f015a029c14980e90a9e24d42f192371e3634cc7b352378112019c0e2841323db09543888f7b8fc61c72699c0ad01d2029c12881a10a9e24d42f18455049a0224149868f0d1a062c28c891515a20a0c11f82411a6602d436e86af1eaa1c4c2094d33819e3a6249ac0890342475434691ef245e01b47948f611fbe062c0e2845b24e2033c0668ea924aa3b42308c04b0101153e04491d50d1a47bc917829304ca099c13589350c360af415f854f1e523d847ef818b00ce104c22d923e8aaf4a34389454f8d1a11542f18f7b0a9e019c8f689148a9f11542f18f7b01121a342a786af0e26104c78d845f0a3234cc23e454f8d1a1b743db80b50c22153c2ab8e391a6706dc6994f7b81123b547a48f67011a015403380a50826109422287111f921aac1d3927c926b475491782931ef611542f1860d0f6e1abc38989351ece250e0338412926b1a344a185d5126a48dc72149438d1a250c7249237882647b628c8f1a9ef709ac04491d50d1a47bc1498ed11ec23f7c033841308b61c4438986ab0d5e1bfc3db860d049e3dea8eac46b108d3dee34691ef245e3ca422f88471fbe062c0b380d502f63bc2128c0a71ef609a41284ac3a3863cb2128cac31ef60224074929f034248bc05680a70526094478d81c508261c44355871d04aa178c9288f2895d717fc72342518d1e3dec126825105062b0c04480e9253e190c32485cd034248bc05680a70526494495f91d51ec2071420987110d561c7412a825323da4b0c57551ed8d1a17fc723824102ca3aa40679270a3ab178c1af8cd295d73d847548413019e47b2128cac31ef6022407486430c9217340d0922f014e02b43468acf14ee2ba457682510bc6182c9288f611e52) (ReplayFast.packedGroup 6 0x319a364c8af11661a3465a8cdf05a6064c06481b71982152c2308fae85730db466f864d0c86488494e819b25920ae47c288ad0d92319a456c265250a3dac0cd8eff1f0a4b2419d8bcb245e0c441148f5085734b2415c8c67068a0dcc59142b9a592066c66f864d0c860ae4364c37d179608dc19842b985760ae41329285033622c44568f051ee24a8c133826b1eae3cec76481c5047a05e412c8e9d1dd21c7c94181370fa21b2403c52c98336337c326864307420cac63392bd97964ace1be8f9ca53b3c8478f836d24423c8c4598cdf04ca1a3495980c3018e4a7478c826704e63c7475c8261055a006c79780a50d363cb42b4847519b60af40db8c66a53b0db49108f1f256622cc1328229047a3a14067929d1e36031c7918f1f052222c44568cdf1e3a0ad40e292bb84b21c7c38e87d10fc61c4c393923508260df42d782cb0c36184a959c36d1166099412f8f1d04ce08fc78c5221a502488492b8f20a4434a04132923b033a488491e8f82a55719ac2a686a0a44b489405352a3845208bc79d82671f094a160479284a53b07341305293a5024a360ce8392a50b098412f802d0186485a917c24d073e05dc3558ec304de3cd20cdc19b245d4a0e01b80391d9205e47745281856649f615280a6a4430674917864d0c860adc05382b3247a0e4c1968177045a1aaa3f3c7e90fce4882373c6e70fc61b1a93dcf1d0bc63ca28e3d1c71d0949c615b80a724df0acc91552318b861862915c4631d9d489e23180c8a3af0adc05382b3032e0e4c11186230c293f4e0328f7d1eea4a740c7927a8b67115c22985b29e87068418d83929e7f03749134f13818a3b3e30c85d50c2d3b2e15b80a68d571aac9428ebe9d771a347bb91ef1ee938fe04882ab04be098c13281bd24e12ba60339235043616dc7ba4ad18fa21c4a3a5cefd1dbe3a4435bc13702411abe06780cd1cf51aae139826b1e651a9e3e886c88c0f019c93e45b58bc63d822d9cf6123de3d7a160c065016a4a3c09442518d1a1aaa053c0e9015a1a34053829304a216cc1608f611df638fc04991ef00ca3d7c22c86070b6a3d3404486a7071a0c2c0cb9257018e108c01792271e36061c06c80b50dba1abc37781290d5713342b68f668d4f0b0407485b31ec202b405382510736181e34691ef1ebe116477d864d0c860cb41c681970a9e0e5406382ab24563d349518ad08583094405680a7052603a4346864d0c86019c1608af3065a0e342a780b9018e0aac30391ef0846007401783a3075a489c3538f0d1e123bf422c85b708261c5c35b875307da0ff41fd8e8323ae3c4a353c68d23de0e547b78fa31e4211640c392a324a23b1a303c2c10b663e9a160c23f058116d6049868d0556098c0188423018a48f2160d2bd00ce0b042d98251015a029c149868d049216d48f78f0f1e8a3aa40df80cf0076181c35582c7058617f41ca82170e1e1a9c362807902763f740cb89148d57019c39286a70e1e085418592308c0f0994133923b1eed16d612485b3015a029c14985b51e8a3d0c3db84590b6e3a247a180670d1a49448de8ebb1e7e1d2a2dac0ad014e16cc95e8067052603a40df85b51d520b1495f8fcf019e085c93f83ff15d23f722dac1bf015a029c12885b30b6a03a4160868d01261aac2db845d1a66108c0428273005e181c91383648d57029c3db81bf257a019c0568293042e1c3c35386c50d563a9401d807902763f4c574c197073624562c381ba8f6f033c06692511cf51aae05684590e1e1a9c3678093014e1a343db925108ba46f473d841f1d42021413980430d551ede38786a70d9e00ec93f83fd01261a34928845d237a3b2c20f808504e61aae212809a8b6b019c149868d1e1e3be47418f0d037e033c22c85b7042e49fc1fe91bd1e110b062d98251015a029c14980e90d1a19343218915071a0cb416085b51df63c3c8f7823f1e1a3be42db8267246d16d607480a704a216cc48a82c1049a0224321864d071a0cb418580ad0d1e1a3432480650f6e024c8f785cd0d5608fc92b82831e62031c133842315d200bc2da92271e351aae07486430d1a02b405385b3122a0e34185864d04a20cb416080650f6e47bc12680890526071491a87110d561c7412a826704d6092411f8ebb1e863a240bb8459019e4a0495d47b781120a4c7b081c5246a1c44355871d04aa099c11f8f4485833b3c9378065071a0c2c05682930d1a1924321809323de173494680c70556108c7a68f75005e11642db92271a9a24dc10d92830e261abc36e87b7016a0b04306528d8d1a47bc0498391018a0694211803104c64a347a64ecf8d1a3c3c77e80930556098c1c88031018a108a48ac25101d23b3c9558ecf0b66094407480ad0d1a1924321926f23de173494989151e994aa60628392a5271934321839b065a4aa434691ef01260e4c06281a5084600c4131928d9eea3df42db84cd1c5549be48a8f769d9f16cc1cd8fa701d209441cd854f018e02e41ca80ad014e1a34211802f244e1a348f7824d24a2470c9458ecf1a663f5c22d92a29d9f093422c92a31d8d34ce346809323de107c21c8ece8b674a341cd926f1a664acc0e280ad0bc64a3403384550116029c149838d06160d0491a87110e261aac357871d0f6e095413382bb057e35546ab8d530c1a19842ed85b32362351a937c0ad2566178c949928d1a66))) (q (q (ReplayFast.packedGroup 6 0x131426685511e563c9c0d380b50dba1f4438992c88a931f4494941a78d1a47bc0c980c50186033c0658f1f1d724b3c2c3927b08fa18947974077a5c6061404380d925fa0dec0d381ab133a30fc2a38549058201dc5ff52fd81b2021c0c28bd10aaa152c2a982c1178a06bc4c4807717750b2608d8193018a030c05b868d0c9a190c78d854f03320cc47ab8f67059234dc28c8f6123de108c7af8031099a098c7a6836317820df46564d378d1a4b8c1bb837d19750b260cc8f670b66030c08d854f1eae1934321833103263c6c0438185018a02dc031868d25fa3da430b861b25fe3d34131825f006209942118f610a322f6c16d8f51019e0a441644bdb8d1a2f6c69b837f18bd4bfe0cc8f670186046c2a78f5703263c6c3468363035231b462f855318b94bf60cc8f670186046c2a78f570c9a190c19881931e361a6c97e8f4d06c62f4463681ad136e047c65652fd83323d9c061811b0a9e3d5c34d829f0b66064c78d8087030a031405b80630d1a098c12f803104ca108c7b085191a6e3d541cf8f51019e48b297cc06325f14bee1b183808813030c05b81bd038a102297cc03b00f109d67bf82751e954bde0319228a5eb0a5c1468f84a4b3018c92c52f38b961862978c5e31fbd4bbe01b80391d7a05e476e45b38d1a16ca976c29f1efd3cce9598f6f04523cca939c0c5018602f405b868d1f7247bc2118fb700620e8c266927304494bae7a582291f654ba61fe83eca5cf031406185c58b8a186256ac06325321e2c38b8215001a000c56a529980c61b2c3799298a5cb116c90645578aae086a971c68d186e0dec5e152e1816a0e1436f92df8f721cf292cd2590db14b769678eb6a5b71a3422984571e1e47bc78652d99f0a0c4477f52d7854a4a32391c6e104a61e2c39152d5a5aa3cba13ac1cd04e94b561b18f7ea5a7073414252d185423d323aac73f0ea94b3e046827704bd4b361538886a5874b3405a52b99ed60d8c7c252b381220aa213ac09104ea0982951c1371dcd4a7635386d2a4eb0364090451f890e151c28f523d8a8e395a917c19d054a0e428f6c08904a547a61b791d786d22c8a79dc2a104c530d61b58ac386de319a39bc7e50e6d252e3c586d69293496c78f42a983a60aa413149478e46004c46ac78b0d6922be78a869b1e2d221e31286168eff1f943bf47d78fb21f5a3b6cf2303363c12364cf0306f3066c79042b98fca1db212bc2b90d92475c1bc8256907f3e7438dc2491d390de641f837903363c140328f850d1a064c0b98177005a00bc06e8ec91dd20214066803f012e1b4436787e30fc21b6c38d888704c6031c14582ad08463f047dc8455016a470c0c78fbe910f3b240428f851ee20a3412a81c503823d5c79d82291f3910261318f7086f3066c34783790812221c45783a102ee08fc1444409907e1934321868f06620cac110927504520cec141840886f320fc32686430d1e0e5420488ad06620cac11092752479095e8eb8f2306f2095c456c395245e22b466f42578572475c7918379110e1b2478f82910d1e22bc1d082571e3a49dc46a82831e3608f40e28e8504aa033c459c71b23d20b0a12bc6c923ae3c8c1bc88af07420d1412b82ad1e5e251c459836b176122ce34688b286f3095c3648f1f23ae3c8c14882b90c9a190c18582211e360ca419d8379055a3cbc78f868d072e22cc6ab49479e5e1a3466f88b38d362b0a204ca7915e20dec546437980ce3c7493b81c523da48d212bd1d71e461b2415c88b31e36095c1bc83a106761022459cf23107e49d446a88b314f22bc41bd8a8d06760e82459c68f11652356791868f110e22ce14182291e4122be9178c66910f4a7453c437985721b2441f91d70422095c1d0833b069e0de241fc68f01220234142883e88131a340ca819903623bdc7968311189e30d42a58c3a86f3475c791868d06f2221c62780c908c6470c797869b1e590de620486c923ae3c8c15c868f06fe0c44578894706f1102636491d71e460ae43478a79115e2f2c18883799dee04ac01682632571095e78d80670d923c7c8eb8f2305220ae4346868f06f2337c65a8a79116622c4633837d17964b2479087170e260cd419f878b0fa22c8c4d886b50e3e095c78e8263006206f40e6828902f6028c76d8421191a03c40768f290812004a1bcd2b323ae4a8c0368f1b0d923c7c79182b906f2033c9618e8486f348bc1858067052223541bd837912964b2438b878b0dc24b3c4a480b4a59f113c06452c980ce4b2246ac06711aa0b0c39487d10e264b2691a821510763c72959d1d7032a4a8e78d8f230c9a190c77b8331062248bc5e551d78d92475c9388f1ea5271c4c10a523d84520a0a8ebd2810c9a190c0cd9293033a48f419691d71f0548861cc8f208d930ae492d86c90c9a190c9108f2325660b5c917824525454af61228328a567488479186c90c9a190c578837b06fe2a34531833b254708cc194529d95e20dfc531522fa45e0ddc1bf8d56a45f313c1bd8be2a44309140cd86c90c9a190c195922105ae2bc49178a62a4431934321832b0d9248845f18d57245f0dfc7ce52218c9a190c19586c91f3a0dec1bb8c4e8d9319343218cdf14f20b5c633925b2442066c122832b25790ae6364925b05711b2615c836d0d9248861228f20915b0df45e546c999be1934321819b048a0cac5e586c92566) (ReplayFast.packedGroup 6 0x178c4a382271e914b6e7df8ec90a324b6a98ad30f24a23ada989cf7d1d7e14649288f769e1318947618f9524a23c224a3c063007607044a38258a6233c5c7e080d906c605b2978c69b25e11b8e37180b4a61f3c5428c8f0ea3f73fac28c91faa5ab4b9c96a51fb8d1a47ea986c68d1f6e3efc8f785191f714c2e75d85191ef94c262f18fb8a5ab3dc414c8fc0915f49dc34692d5197605b406c88aea5ab4b541b18efd1efa1a6c266855ea60702d436c87e10d8a01f2980c425083d4bfe09b8122800f01dc1198006a5fb1a3465d8cad0a32133478752ed80ee4acc0c992eb84ae49ec79752e98bc61052973c29725d94b8636c87e10d8a018c957c03d07fa01f2939c4231eed49b69368faea41b09640068166800f001c03b82371f053cce266869b1959001e03b92e7000d0d7e03192ae800f064c03b92b324ee061403180e92592001c0cc8f231f823dc47df81951e663c1405a80d90db649cc3f185190dfe0d7c0b64007a5c201dc95980e9259248340038f3388aa4ba2003c19900ee03a495992c925c248340c99277030a018c05a86d90fc21c94003869b1efa3ebc11492fd1e91001e0c98077256649dc07492c9030a018c05a86df0f721cf40ca92e10706001c77e83631ded001e0c98077256649dc07492c9030a018c05a86df0f721cf497083830db21f8439286c5032a48340038f6f1e6608a401d82c300f21aac09b817b1dbd001e0c98077256649dc0c2836304ae093c003520d832601dc9599277030a018c7bf81991fd6483405a86d90fc21c9497592fd84ce0b0a970c063032601dc07492b325920e5c97052e98d1a116c22c8199247d4b8e8f78fdea5c34acc93b818503323c8c7df819524ea3c1405a80d90db61f8c37f92730a3205a2939c18524ea02d436e87d10e9e1a347dc927323de0c2c7db84cd05814afe95f8fd908a23f8296ec6d901694b6e9288fb8a5934bd41488f70a5434b9c03bc19500ed4a6e0e28408a5271a342298457253549d6346845308ae3ee48f78fb6a4d30b6412f5255a4aa0a7414f8f56a4ab3da414d8fc0a47f4a847ef4f098a323e3a6a7c62b08f930c61ae8cba91171a347b88f770d36146472343858b6e104a0d3c5b725d104a62f18cb480ef066403b8193030a030c05b80631dee3bec78a808702524b6c0d38efd04c600c41c28f17053a222c20480cf01964b7477f488b818a02f42d785b707e63c321c2c07703263bdc0cc8f15016e031406181a71dfa3bec12f92db0252021c0c280630c32185c2d7838508120a3c16c8efe881348fc10b41a780ee066478a92db1df604a40c98ef7010e061406280c300c60a540d38f170c32185c2d782170e2e1e2c37080b5070b033c3128efe834f01dc77d829503323c5496d81931dee1a340d38f0f0a320b262f19254834f04a40c98ef7010e061406280b700c61a348f784231e1a0e8c1d685b71e1200f41fe83ed0e9a1d3c3f187d10d521b7400980b501aa032c76c817b1d6d04a606180b7037a07141318efc80ef1934321811b059201dc204837506220cc40d3926903320c4444580d906220a6c06280c3016e018c6a783630252086c10a85af037a18641318f7f0d3606a45f44129830a1a3438b87130f161f44379873b02520e142a6855317b606c4618488b9f5e3e541cf888b177149a6164807708120c4408d864d0c860dd419881a70536018c067927524d206647f5808705364b247be836317a24a4c5e552c9830a031406180b70d1a098c12f803104ca108c91684551fbd49a6031829b0622033c93a81a7010e064c0c280c3016e353c934869b08b64b82934d26925aa099412f5275818a030c30c86170b5e186c97f821a834f0a6c0c98185018a030c05b81a725921c3c38987e10fa21c9439d83850d363cbc30b861b260e3c7c06782ca9a9f1a3497e8bc28813064c9808f230592102408d864d0c860cc4061819925c601dc03192750352353c7e0930725b2033c9815307818a030c4434d4f9f3a064c79180870812046c0c2845b1a9e091496c53058bc63dc26a7c29d00c6033c05a86d90dba1f843e887250e260b2c10b861b0bfa16bc6a75303851e031406186190c2e16bc30d821725ff47ac16540778236064c061807703324bfc2a78f22a5ff030c08d807725c60b2406280b70c9a190c980833124ea4c0c1478295053a4bfc96c5303881203640319305042e1c5c3c58753260e3ee428c9302a60f031405b868d23de108c7db83a3099a115c1f75305818a030c05e85af0c323f042db83f71f6d4c0e04381850e0605a23e5c7e50f9618da93ac40901b20614031868d2606085438b878b0de649d4094813b099a3ef47db91ef1f72146461b854d0b0e30c2981c0c5018602dc1478295053a3e1497fcf711f824bfc12f53018236030c2a752ff85b2185a971c54f1f7d01de164811b0326061406180b700c61934321868f06ea0a6c1888331115a01dc0d380870332252c7ca80cf15aa04dc779929317a20d8c7be826304be05ec0e68288a527061406280c32526086c38b878b0dc202d43058ecf1fd54a4e06280c30b5e181430c8fea929709147d7488b810e0a6c06180b700c60d8c7be826304be4b3c0de82651daa08540658037012e15464a58716834f06647964077915a0c44971829b00ee069c1bd85531781069e0c98185018602dc031888b185e)) (q (ReplayFast.packedGroup 6 0x4acc98592e7016a46f49708f729e67024c00380cb2626098c01192908a93007c1ba92550d1a0e1c04992e50316021c03180b50db21f8436785490e76251e1318031117f117421148bb806e026a39dc69b003e190c346838723de19242e6930b1e9a16dc1ae8cd88a93024c043868d1efe097c1318265006207342108f4b084a10e401d809b1dad0e1e28c88bb264e146445f8f7711760a2c00f8fe125ca062c043806306c61a6c1c382a31f1e033c05a86df0f721cf41c1c39707050e1e00f85191fc21a6c45f8f7706c622ec14580bf0316001c7b081c5070e0c2c95d438780c60e1c2a4873a917f22ec14580bf0172007c28c8fe125ca062c043800700c60aac15482a11f723d847c7869b019e02d436d86df0fc61ee437f873d117e0e1c1858311261e3e9c0a5812b01a2059a45fc8bb0a320aac1ae8fb89177007c28c8fe125ca062c043800700c63ccc7bb8299128e22ec7dc88bf016a1b6c36e86df0fc61f443dc871d0e261cf49919320917f033c7ee48bb9eee0d8c34d88bf117603224a3c01f0a323f847998f7705324b940c5808700c6117c4a380b5019e3e3c92d8fb906c61a6c98f4947803e14647f08f331eee0a6400386dd0fa21c4c4a38fb907260c2c98e93231ec1251e36f87b90e7a117c7e780c11fc20a640c583630d360e1c4a3830b24e54c7e1198fe10c92190c9924f33803e14647f092e50316021c9948f33263d4ca606780cb1f1e4b3c7685327a5023ee2992c5cd058a3362991d25b01d14c8614c80071ec24c847dc839306164c72990cf61038a0a640c5808706c61a6c129837107054c7e03180910552098c7b08023006206f414e84090b5e0fcc162531d80c648d295dc311261e49ce7d3922b829604c2799c0c10176007c28c8fe125ca062c043800700c60aa41318f61005a06f40e6829d1e8a02d401d86d90dba1f843e886c50e2601e410a8135061604ac1c9930f06223ee200fc087000e018c346801f24e648ac04991ef08d232bc2118fd71efa0eb47e4803d07fa494476a80cb1e660a2c15382b11f2a3d9c13581c504a601f4353871e9e67024c234868d1e6548ae939801f010e018c7ef846324560a2c15382b105660ab47ca8f671f7e3df406781c503124c7420692bb19bd4c76231931b80c64c6694f8408a62b184c30d8269126947ae16591eb24694c261cc8faea543496c7ca5273810e1a340c58519245602e4063828b054e0ac415982ad24e63dc49868fb91f0a107c2198423019e0e8c950929f8b5e188c3095273a4560ab415882a70516031c05c85190316007c043868d253e47bc20f92510866108c1d191fb25da188c03186130b5e4a847af92731f194a860318457256e4a82976c0cf01963b0a950c0630e9e1c4c1f683fd08263d6a8fdc5190316021c03193131d763dcc065803708ae47ea94fc2ad05620a9c14580c700c63ddc7c78f61019e188c939c1c50c2616bc10b84090e2615543e88ce30e3e1cec12982bd070547ee1fe93029fd30ff41af4fbd8d1a3ef27eed25b1f1d3ef60498f33884600947994f498122098c0118f089e67024c0644f09812203220d6c07b02cb04d4096401f82ca007c05f82b31e123efa00fc01f1f7e495c7d7401f86c63c247be8023003e098a0b2c165010e018c0d68f3305160a9c15982ad25b63dc493a8f85019600dc13592c3012d3cce79984691d9d3cce0d685191f720acc92b8fa6835b14643468363035a008c00f8025017e030413192729e13001c1b18f7d01220ab491341ad8a32001c1b181ad261602441568caf1f9e3c1622f80c8995f0244156826300621a342348422844f16bc20441ad86c614640b28087000e018c346845708c601dc7bb93130126107c06580370192109404c828b258501de23182ad1d9d001e06180c50326001c06780cb00ee3c7c75c9251110e4bb203bc0070196033c03b80c501861a340cb8199044e34cc0d683431e1232bc7df8fdf1fd60d8c0944caf9e1206b400380cb018a089c69981970d1a3c1465a8cbb195e1a6c9844caf835a1a347828cbb0186031403b8007019e089c1a181951e2e327c262854d1fd2161c6574f059e12030c0628077000e033c1138343035a032c6998197032a1a341b18f051f823ee42f18f33253e3ef2799c197018a01dc00380cf25663ccc95c4f09818a01dc11392b3017a3dd4456c5c907ed0d0e30b92f30c4a3e320d6c007019603141138d330332065c0ca80cf00ee4acc061930d26164c541b18f0923f606b47ef869b06863f742628cac8687089c0628007019e032c69981ad1e663e3a0d6c2270332030c0628077000e033c0658f0923f64acc9858197261a0d8c0ca93150c9a190c28c85e31e923f94653813b136206b40d78c67198222b4271832b068633727a4c0070332033c7ca80c51e67161c6a74f099e12185a113c199032e065400380cb00ee4acc34692a1044e38547a48363196a327c65d93170bc61a6c4a38f331e294c5e7f584cd1e2d3d263468fbf1e0a3f0476484cd24a24c247074e158d1a3dc477e8f7d1efe133434d8e14844f4a840cc8195032e001c06580cf00ee4acc989931525b60d8c79989470a32089c7ca4f339e923ccc97ed2511da93d269288ed6928f3f847ef869b25f9089e03b92b3000e032c0cc9313032e4b6c1b18195262a036495080ab032649dc1d485191fd6) (q (ReplayFast.packedGroup 6 0x4c1448b4913815a3d5c34686490c860f942db85cd121e244c7218cb31c8e03242ff82a11c8a3dc4168824f159d353e41d8f57003e1a34324864308be118c7db85cd015a16dc7218e470bfe18ac722483b803e001c346883b089e15b4227868d1a9e4b947f5845908aa4b8c9504d4f889e4b3241dcf33003e001c346883b259a353c7b38f690d3632ec48e891f01920d8c9684d4f8312021c031883b259a495405a86df0f721e2400f868d250e47bc93e8d4f06c632d49788cba9a9f01c400392bb0312007c34d855d0ade353a943c01f000e1a3432486430b9a4a8494385b7121e32cc7238363259f1a6c95dcf091ef920ee23192551076117c934483b8312021c03180b50dbe1ee43c4801f0d1a192432183e50b9a20ec7b38f690abf1a6c2af8e4707d2364a41dc189010e018c05a86dd0fa21c4c06380bb003e1a3493e85b71966391c1b1837f0d363df441d821ca4fb06240438063016a1b6c3f186ff003e49f295bc74d255f1f8c3ae441f8126107a950c68d1fae3f6434d8cbb123a0d8c7ba8f0985423c2294dc063016a1b643f086c500fa000c2044c318d3630c2943c6db0fc61bfc0c4801f010e49f613a927386c605aa2afc69b0abd49a606380bb003e1a3432486431fae3f642e6869b1976393472383630bfa3dd49348e4e9d7b3d341c38ebca4db3b241c38f70a487003c0b452318312007c043800f075205b41b18258a41b02d49478122a3f70a2c7674fe986460e4a7eec68d1fa7024c2114af395e6032276bcf7f070e3b5a7e0c2b125e5089e03182269f7b0b1494d4f6588de3d6e15885c4908f001c423401f9e66007a7a1c0070d1a2b9c7af4f3183ce0dbc16147c381221b6c3f186a90db21f8438386c5010e018c12f826304ca006c01681bd039a3cc401d801300f2079c03e80d5026a0bdc1ff83fd1dba3d943e18f5a9153018c4544f33800e1a348e0494b88c215f42b442758dba1f4438986d90fc21b147bf809105523da41ba9255000e018c13a82a1037e4be41318215026a008c016830b062204ac78b46b386222b522a4c54900ee3dd22a4c45104b10e0e148829b1ea10d7e15692308533018c7af8f7501220ab492141a78d1a001c0d3425980ee3dda0d3c46f0ad9007e346801f034e09648f78fd706be0e0c0028fbf05321acc94342999fd6152414c8459010e018c0e288a98b6e1022002c383010e06241b180048707032c97e40059fd60a6434691ef1fae11640498063016a1b643f086cf000a3e54928845d19be3b52002c68d23de252c7f58fd708b20a6403180b50db21f8436286dd0fa21d3c38982331fd60a647eb8459000e018c32486431ece17340e285b7043a22a41f6830b0622001478a807b026a04c21afc01f034e3fac346825923de3f5c22c8093010e3df41548f67053a16dc79983831f7e06241af4f33834e3df412c80cf1e660a847ca435f92961a348f7835f1fad252e34691ef1fae0ff48de8fc884b3069c12c80cf12963e5239ec5b719a50e1e15092ce84b3069c7ef8259070e3efa2a4cf6724da03a21c3c01f034e029c00382a526120e421c1c00700c6024415482ab24763d9c13183930722099414e81bd06160e5410a870f0fc21c9416192a084b3007c0d38feb08aa021c0318189053e02d436d87e30dfe1c7412c92b31efa178c1b1920c84b3007c0d38feb08aa021c0c48063053e02d436d87e30e3a3d9c1c18f7d0bc60d8c0e282588707069c7b3801f1fd61154043818900c60a7c05a86df0f721cf41c38f950a92186c7a180c708f210941ae838308aa02d436d87e30eba17fc3008411002210227a1c091000e018c1318f49037a117c20485b71fad152614f80b50db21f84392839705950e1e04886d90fc21b3c0d3808705424b3c12f8ed504ca00dc04b41a7803e0e1c2a481a71e863ef4065932325b53ef62a4801f070e069c7a180ad0532024c972818b010e018c34680b50db21f843678fc101d23e147de92da99bf09ac66f4fc1870e069c00382a3128d3d0e1b18f43054609347e0869b24a21a3c1428a7f045a08dc3558f829f8308dc7d94fbd84d6117466fd3011175069e2a48387003e3ef466f81a701964b6c1529272834f007c1c385491f7a337c049868d018e108c1d683a305164b940c5808700c602d436e87d10e9e49f400f80ad00c64c347ab81a71f69337e34691ef049a0dd41b182b50c8619242e6873b0d36336466f85fd05aa338a7dec3871e87001c4a3c45d1f791cee1228fb28a93007c2a4873b25664c8c7b8473b803e1524056838701264b940c580870d1a1cec4a380c705160aac1508423261a3d5c7c283ad0b6e033c7f48fb4928f1cec1c3868d0126251a056c0ad1f811cee2a4868d070e47bc00f92e50316021c0318f7f1e9a3dc414e8f431e664adc39d4f43803e3dfc7a6829d070e024c34680c708460eb48fd473b8dde001c1c9830b1fa63bf47a18f6e8a930e1c049801f25ca062c04380630d1a1524063828b08460eb439d92b305464c2c7b98f6b007a0ff406793028e770e1c2a480c705161cec1508fdd24e749449764fdd803e190c346838723de19242e6809308460eb420f92e50316021c03180b50db21f843628fcd0d360d7466f8cd90bfa338c23a8cc70a8e32b27e6c0631fb24abc7e6473b803e1cec7bf4549870e007c972818b010e018c3468f330a92) (ReplayFast.packedGroup 6 0x470c91588ae863b4acc346831d0ada3852002c00d25663dc40948f7f24fa021c031829f04ea4b2405a86db0fc61d7400f868d08c230c400241298022003203bc08724e5004615884630b89003693e829f003e021c031868d00ee495405a86d90db61b743f087e30fa21b1439286ff0e3a1d743898385002200347db8f57015a47bc7dc841325d216bc1d385671f69003600f824d25b6495493e80870d1a0d8c65a816d001a094c1358d33025216d47b44129a4fa021c00f836302da0004068868d113a32ec0038063246a104c03c830b129604d4095931080230e1493e808700c601dc92a829f003e1a340948fb725aa3d5c7b8807123de3ee41fb8091016a1b6c3f1875d0b5e10240de801104c2103c1328425126a186c23c4129870a49f4043806300ee495405a86e10f161eec36f87b90f12007c0948f691ebe3d0c038845f0c1e3d9a094c38524fa021c031807724aa02d436c87e10e4a0a7c00f868d025202442af87c3017e031c2d788471116252c72685fd126a09941f9803104c1252e34686050c024bcc65a488b8dbe1ee43c486d90fc21c94003868d0c9a190c9268fd70d3639342ae85fd0ade0b2c1ca8d3706620ca40a581ba908f0fdc7ec4129870a01dc13a801f000e1a3415a8f7f1eea4b6c0388f3325c604a23e1c091016a1b643f087250aae102418581bd1a6e098413282c28abf0244445829e870b49f4043806300ee495405a86dd0fa21c4c36d87e30dfe157c3e183631eae0e1405647c3803e021c0b5455f8c8601dc32483e50b9a495493e829f003e021c031868d0abe3d5c7b880ad012216dc72184091c8e06f42ff86a384c2099449a455f803e01dc321864907ca173493e808700c6495405a86df0f721e2434686a31ed23d343e188470abe3d9a3e1c0c708ba1f0c1d48f608d47007c03b86430c920f942e6927d010e018c92a80b50dba1f4438986d90fc21c9414f86a312960244574861b126a0b2c1328d3704c20c2c0de821495d3190c32483e50b9a007c3468ae90b6e2bac41d4ae9803e0f940438063016a1b6c3f1875d0db21f84362868d1f9a46f47f083a91c91252e1f2868d1efe2ba42db8cb306fe391a351c0770c8619241f285cd24fa021c0319255016a1b6c3f1875d053e02ec063846108ba1a8c445c2631296097a351cf7f000a16dc4454077a4fa09d4043846300ee4bd43518f57038a4c6a351c08700c60a6605a86db0fc61bfc00f927280ef49f403b846305323edc1af8f70853349f403b8463053e021c0318291016a1b743e8871305323aec7a68623010e018c05a86db0fc61d74231801f0c26089c23c80110d4501de03b827525ea007c0438063016a1b6c3f186ff1c8a49cc7ab4e458dba1f44389846300c6096694f841280ef0a7c00f808700c61a34231807723f63dc40c480b51c8a1b6c1fe87e31ee61bfc3ae8623237a48c412c8e49881e109423c494b837a0994978429f84ea0a7c053926f053f09d404380631f0a062495c8f99053e02d436f86e10f721e2c3c487bb12963e3422f80711f0a3e6414f8189003e211c7ca860f8d3615742b791c50c36183c2d783f6929709d47c28189010e018c95c8f99053e02d436d87e30eba007c003868d26024acc7b58e4906860ffc002894b1f254c0679992e0a573118c7ad82751f0a06240438063070602d436d87e30dfe09d47c28189003e021c03b92b902d54bf61b1831117854a9634692a4a5e70dec16552f1810e018c05a86dd0fa21c4c00f922d042a0c2c69b4299855a0d7c30c85af05312bae5758e42a5c30f9432186490b9a1a347c28f511f323e54943c69b0b6e391a724c08700c609d497a80b50db61f8c37f86d90fc21b14126801f000e1a3495c889d02da034400080d900f6059477f4e45810e018c05a86dd0fa21c4c36d87e30dfe1b643f087250d8a007c7a68f71253601f42d780010006184c0b682150c360ddc16549179f2a133477f483b8d1a393c72486051c890d0e7c292d11f3109d600f80070d1a0adc41d806f25660a8c13a844f250e0d0c97080ad0192247c3058916a5c34b9400f924d02514a1e22782a307ca251c96692be84eb09d492d927da49a244a13ad25b04ea20ec15192b300de0adc00f800725b60d0c93e928725c24bc293ec0ad128e49f406452e18d1a4b82978c68d1efe3dc4971c69b123e032296dc46108c6221c71c92d525a204a296ac45f1f6d4b4634683630d3632ea71cc46308be3f62443c45f1ee909d692d883b05464acc00f8087000e018c968888725aa02d436d87e30eba4b6c71c808700c620ec95982a325a2221c96a80b500de007c003868d04ea4b861b188a101914b4641d92b3010e018c968846325aa02d497084611f7d4b8636d87e30eba118c41d92b308c20012968c83b05464acc00f8087000e018c23192d5016a1b6c3f1875d25a24b6e7b880ad128e383c7dc52d1810e018c05a86db0fc61bfc00f927304eb007c3468c3104e949f693e8fb8a50f4acc00f80070d1a15b4094c68d1fae3df47f591ef06c604a47ef4e398db61f8c3ae883b2566001c346856d000b007c0438feb1efa00147ef8e0f87524ba26a7ce4d1c72153470742c985923ee2489c18903163efa41dd25b1075155e2ab80b4907720ec00f80070d1a353c96680ad12263edc03891ef1f7249f406482a105923dc293ec68d0122))))) (q (q (q (ReplayFast.packedGroup 6 0x152600280070d1a15b4006438782ee4bb210ec3a908a2022c1c1868d011e001c0b980dd01a2066c03180b50db21b6c36e87e10fc61f4436286a90dde1c4c10e838704a33bec76e825125fd0e1e346808f000e05cc06e80d10336018c0e2801300723b641889234843b1a34047800702e603740cd8edf1dfa08747a642d188c600147948f5b0022001478f80070d1a15b40028f1b1d9e0ab478e81c508a2022c14880cf00c6003498c42c9a5ea4b247b5421d826e181a008c00504ae001c34680b3043a3c8c056808f02e600bc00885e3054722fc7dc4011843a00441508f70843b02cc0038387043a4acc15182c90c1508761c38005000e1a342a4821d012647bc2118f27005e05ca10ec549016649541c380070d1a193432186b703360b24198856d04390a660318f171efe3da40c68311248e171210ec2a10d1a023c003817301ba03440cd800504ae018c00686e10e963aec14c8f611e1e3bc40e2869b062204dc5e88121049e1bc453287b905a21c5462985fd04391d2e346808f000e05cc06e80d10336001412b8063011611542f18f4d1dbe3bf409b831102421bc43dc86df016a032c0bb8ebe8dc30014006868d011e001c0b980dd01a2066c0318f7f1fd6171404492e50de21ee436f86e101691ade00280071e4e183c0388f088a930e1c003868d0ada190c059864907ca173492a8387000a001c031868d001a15242028093084600bc1d183ad242e3c947978f2d06ca0ff422c869b07da25043a787d10dba02d406592511d71152632180b30c920f942e69255070e001412b80070c9a4afc35b819b05920cc4150834301121cec2f182c51fbe3c3c34d85488e771a34047800702e603440cd8005001a3c5c98b8f6906220b04370c0cb24951ade321864907ca173400280071e5e3c6c796860f0d3616dc04882a1127e0322164c68d0591183e00292ea870f08cc1c3460b800a095c0038f2f128e49ea1c3c00508c2031c05d8257000e1a341c38e390c1605cc0168263110e178c4a3845f1f9d182e22f8f26870f031c0038947070d15262668e2c870f001400680b324aa031c05d8257000e1a343268643070e066c0b98331005a034406e826300e6032c1a1924b0bc605dc76843438c8619241f285cd1efa15241a14387889e031c05d800504ae3cbc78d8f2924f6022c1c382631d7206f406588a880e7113c002825700c601cc04480b50dba1f4437785c50bc63d8478785591de117160318f171dea15647b44073889e031c05d806300e602ac7a68efd01160c4405a928f0e9516d60c68f171e1e157e2f18efc8ab30c4435b45499efe16dc7a643439efe3d3477e869b06223122169c4cd25fd0b26047817300420322154c03904eb04dc03c416ba4ba1b12059c4632599004600280070d1a3c8c7b8808f002102ae00280070d1a3ca47bb8011a56205ca006c18d03223c540cd8f2c800b001c002800d00224bb404680a7003f0acc231925715e5004692d800d800a033c00f800d002202ac92683431f2902ae1198011003e0014065800d0d1a02ac76480ad24a20b22055c68d000e007c00883631142227400680ab01920b3c1698a7106e2317a055c68d197632d4324864308be173465986050e75004600f8005019e0034346801125da49347c28f991ed602347ca82a90d364b8448e8f8d08be0fdc3468005019e00447c2800d1f3249347ca869b003e4bb40468f6b05524b847c6845f0baa11f423c8d930b0e11147c984011f11004600280cb24da08cc00280cb1d7a49340068ed7000e007c346864d0c86004405592a100e24aec34d891f01920b4c95e829e81571a34324864307ca16dc2e6890f259e391a008c01f001a1a34324864308be173493485b71c86391c2ff862b1075003623192cd000a033c00392ed011a1a3400f800d1f0a0d8c44e80c905623d44008829f17860e8405992d88023001c23192cd000a033c0068f8506c6007c34692ed011a227406482b11ea202a4055816a800b09d40088005014d04a603191ea800b0014008844f05663b3a008c005003e1a34094801125ca15241b18cb51976182c91c4549800a004497280b1a49a3efa008c011000a113c003868d016249d41c2c56d1f7d02c634691c3070a1a3400f812906c622740028275000e3d9c0588bc3053e0c441d08f1501670d3c09840b186c6007c7b380b1016605ae0438063061648d40b58716870b04a41b1801f0d1a32ec0028559193d05ae3c5870302d50cfe1358a70853f34dc5ed4129800a04a4972924f08b2115492682998d1a48fa0d3c33f065104a6002812905323aec22981a71ef90a6622b924d1ef904a62278caf06be1522006cf6b055a3d22002c275000a0034053407785660e4c1858391072a018c91a870f0fc21c94165861b08c6185a006d26f000b0a7c13a801f010e018c346927d001a4acc96480b50db61f8c37f875d0252001414c8077015a3edc8f78fb924864ba203bd27d00ed0a66002812924fa021c031829f04ea003495992c9016a1b6c3f1875d0db21f84367801f0d1a0a640568e0f1f72024c928845d19be3b2214cc00524fa021c031829f04ea003495992c90531001600692b3003e3dbc00292db1eea0c7603788ac800b001400692b31ee204a493e808700c60a7c13a92c9016a1b7c3dc87890db61f8c37f806f003e058c003868d063a) (ReplayFast.packedGroup 6 0x2c413a816584b203a2058c01f0126001c34680b102e600bc21180c7035902c600f80ab80e600440028f1b1e3e0a3c0b280a6803f004400f822724b60e1a00fc0110162001c95980ab04a2023c13a801f01d1094600880051e3a0a344a440ab802202c400382af00de018c3468251011e05cc79f80d10192113c13c80b50112022c05542798022001c157839306320c2c03186dd0fa21bbc13c92a3024109e60088007055e0e4c18c80050d9109d692d801084a300440588007055e0e4c18c80051e4102c6008864d0c8602c4113819b070e48bc96b83990659089e0678011000a2522058c01101620a2c113819b0a9d089e008800705160e440028f1b051e488478f421d8022066c159854e816300440589281035b066c2a78010816301cc0028f1f1e523c6c0588453249a3cb2058c0051e52022c008800700c602d471f86dd0c1e3c743e882b30e26146c1c9407380220014003864d0c860a941c8839307320de41964011800a001c34680731e46023c0b9802f05460014039876d1e461a34047800702e60374774813700220e1c9418257011602c47ab92b31ee20b242f180ad035a4bdc0c78f651f7d06b622784511f823eda058c00500e61db40d6818f016106b600880731f0a00143b68f230d1a023c003817301ba3ba409b83870c0e1b143f086d9051e022c03180b5089e114c1c2407380220014003868d00e6087403792b305920964128868d23de024c0028007035a089c79341ad8d1a024c00381ad044e001400380630d1a3c7c77b92771e5e033c22c80b50dba1f443a7845d1fba0e8c1d68f2507fa0fac266856d1e5906b6002800700c6066c78f92771e5e033c22c80b50db21f84362845d1fba00bc1d68f25007a0ff40d6425988d23d6a10ec68d00e60014003821d04a3497c006421d80220e0c346807323de024c2028005000e08749528f271ebe033c0cd817301ba182a10ec01100e61a340498007043a089e0b9802f117d08761c18165080a00140318f2f1e3e3c6c1b28459019e11747ee83ad1e4a0ff494d927f0012085a0b2c68d23de0014003806308d232bc7ee802f075a485c7928f1f1e4e3c6c78e803d07fa033c03e86c50fc21c3c12c4073800a095c11380732566183c0cd85b5044e01cc959860f0d1a023c003817301ba00441c3819b25ce018c0b28f0f1de23ddc01c81370112496405a844f25ca15b47ef4165844e01cc959860f0d1a023c003817301ba00441c3819b25ce018c0458165016a113c22984552465059600282572566094403186d90fc21b140b285e305523b7a0b2c6d90fc21b1403182a91de901ce039822700220014003868d24aa05940cd821d031a00345738f0c843b0044113807324aa0594346808f000e05cc06e838703361d741139255002201cc0b2819b0c9a190c198821d04ea114c22a924e84eb4a14045868d011e001c0b980dd01a20e1c0cd8063016a1b6436e87e10fa21b1437785c5053209e49778efb04ea3b7213cc08b00c602d436e87d10e261b643f087250d9e09940028257058e48b42fe8d370812086c2058003037e0c4404d8ef904f23ada14cc0631dfe3b8c2ac8f50843b1a34047800702e60374068819b0e960a620b2c005000e3cbc3078f1f1e523c9c78d808b08aa05948ea800c82cb033c048800504ae018c05a86d90dba1f843e886c50e4a1c4c0b28ef70622155c10a85fd037a1a8a0b2c0cf012200140038165005a036c1308edb04ca181c1618135027a0e5448a8f2a82cb01c4048800500c6059497c80791e3200d401e81cd00660eac7924165800e01c40b24073844e0044002825700e64acc307819b070e16d49738f330c1e1a34047800702e60374068819b07ca4afc002825700c6087404580b50dba1f4437782510582178c98b92ff1de90b060318edf05a63df2128c55f1e2d08760318f771e1e3bc47ef8089026e13349064073800a01cc00684610a9101ce008822724aa0b44346808f000e05cc06e80d1005a066c1c380730ada089c92a801105a2023c0cd83870d1a001c0b9802d01a2037403983e5257e018c16280b50dba1f443778251044e004492a82d103360b14346808f000e05cc068864d0c860cc41c383e5257e0874160928504ca0d0a162c64307ca19242e6808b1fc23c3c7ef82c5099a24121a1c3e50c8619242e680630e7648b449a85b7258a0ddc2ab42c19f1e4b6477f891701160b0210ec2d1011e066c1c3868d000e05cc01680d101ba01cc1f292bf00c608741a186e101123ef2039c0c704c601ca168c3e5257e00143468f2f1e523c6c16891c300190b462db808b000a3c7c0678063081206fc78c823f1e41089e2318f5b08c6152423180070d1a15b4008846305a20d7c047819b000e0e1c346817301ba1f0c156838300c6089c7a692ef1df63b747b38089026e16cc91442278022118c168835f011e066c00383870d1a05cc01080dd0f860ab401783830f76182c1f986b7038a022403185af044e104c22987171e2a3bcc3c58311026e4a623e1c3830c32170c7af85490c173c343058eee8f773b7c3058efc86bf0e0c00280070d1a3ca478d856d000a3c9c1af8f1d038a022c78f80cf00c600347969293044e4c52168c4631eb6118c168819b0a9200441c3868d011e001c0b980dd07063b3c156821d0ebb3d8435bcf0f1de2182e188813715a9)) (q (ReplayFast.packedGroup 6 0x1c41fb401f880a007a18cc3b323c50b4e02891d885a301bc8ce42c9800a3ad2162c0051d610b060028eac8577001475442ad800a3a92154c0051d410a8e0028e9485330014746427b800a3a0a13cc0051cfd09d60028e8484a7001474e425191660952121c06d028a468a11ac0db025f01b4097422f8892472210ec6990be60d141074217832a04c60368130825701b40ca81490255066e02591be82e7161c23e416580e20fe205ac1990ad502ce8878311216d02c60c68ad4803f496c003400d8fc21bf2003c21d1f4e001c10e8f9c800f001c0ba81770116058c326864303360874195825701660e8410b829f081a102c00692b305923c0c032818d003e08ac3558f391dce3b1c02280cd015d007e059821d1f05003600381630c9a190c0cd821d0656095c05983a1053e103410b868d011e064c0b980d1003205dc04586910c761a3c05881650706007c22691c323b201cc006868b026a06d478181210de21ee436f80b5045e0334763422f9f2a3e4c2628c231859087605980070336001410e8ea91f723e3c7878235047a0e0c0328f611e8a0c440df82150e2e1e2c36b81771da2021406682730082025a10ec2490439089e00988d50e2d08760028e9d042f022c0ba8177033600143468e951d061abc73d8e7f052201940c6803f042e025c36887e30db602d422991c31d61085e002826504d64a1474840b3800e023c346819302e600b479d816304ae02cc12381ac8167090c059401f803e0a7a0b2c1651e0506b60028e98816700147548e910bc602cc75a401f8816007a0b2c3111ea9007e00f8bd4816301940338efa800f001400380b11d0a08d479040b1800e00140588007047206b41b18165000e4acc002821d044e085c1148e98842f001474a868d0d1e3a241418216844f00147b291c6843b00143468eb52386089a0d6c007256649e20b2c007046200141178e9881633a7411a8f9c800f001c790800504923a12039c051237d001e003807280ef001438d4073800a20fa003c68d2386001a00fc16506f63042003c005035a01dc00f8007000a02c4039821d1d6209247d7421d88aa0e0c0c4864d0c86146434d821d053e0cc40ca814b0492021c0028251037605ec2b78e7f0aba03543c681690e7e1c12128c68d12361abc05a81bb0dbe15bc3dc87890ab9089e0028e91238e4b4475840b18706062404380050c9a190c75a8f691fd601ac0338519043a0a7c0ad823d06160cc47a58195037e085438b878b0e0605a4068812c80ef001c1d0801f049202c419d8077029606540388130842f099c53841c580ce085a0b6c0910d1e498c12f401f803e05b20d6cea904923e9a00fc01f055a3c4a0b6c01f0157024415682630046489a039c0051d2a3e5428c82490439007e00f80c501863b3a00fc00707060624043801f1ec23ddc03381c506c601cc0028ea9009646fc0ad8fa680e73ddc7c7868d0d1e0a14768826b019a29c41298a7f0e3a1f8c36d80b50aaa470c7ef401f800e1a348e1827904f6089c00f806b00960944025827b06c61a348e183830312021c34785191ece019c03987e30db61c4439c816d016a02ac15d8faf04ea48d2055c06b0d1a470c0c492fb24a602aa0b6c04b23b21a348e18fe50d2218ec325840d080e323422281511f9212f4779849d192d01ce04381ac803f1a348e180070706062404380051d1a01cc8e38eb100ce071410e801f02961f8c388873902da146c14f416d80da0d8c0c48087000a0e5497d830b025603440b687010f721c841298267047e3a22113c363000e0e0c0c480870d1a1a3c1428299044e09ac0668a71103629e428c840d1ece02d40e287228533001434691c7067e39ea13dc3630d1a470c002868f1d2a3e540358519043a056c11e82831e6a29c413786111d8509e634691c3070606240028e911ed63d347be806b00ce114c28c821d02b618440028e91010e3afc06680b50db21b6c3f087e30d9e1bfc066808702d208f400086ab012d09d61be8a7f047a0a0a12cc04b010301ac0da8080835b1bfc0bd81ad1de5094610e815b0101089e34782850d1a3b0c76a851914e21aac11e821d8c9a190c19483a1053d06b606a8166802313146174007800e00440cc864d0c86087419881ad048e01de002868d1d1a3a0c75a91c71d620c4403b421d832a00420d6d307002105963468bcb1786102c5de4007800a001a008c005000e004404882a104c6008c782801101220a8413180230166091c05880e988c20322058c6430c921734002868d1d1a3ad475291c7250e3ac2057d2c3013502ae28c930f06223d9a03bc69b186d01ce3268643066200143468e8d1d063a748e392fc8023004405992eb048e001434686490c863a3474e8ea91d6a0d8c2f18cb5238e47542e6873d1d49007e37f8519000a49cc74e4011800a3a441218f6e800f091c74e40058022496c003800502ca0042003c01124e20014008827501d2001c039808f055e01bc1c980c908de0c8c00f8eff031e3e52039c011000a001c157839306464acc00f928b1eca183a002c011000e1a34002809300e6066c0b9802f0846031c2a7407381560016002807300220874053400580e6007c05480af0022001400380631e363c7c03b809124760aac131826507220e4c0de827a80ef001400f80a9015e0044003860f00ee3c7200fc011003e) (q (ReplayFast.packedGroup 6 0x1e0c2a489410116022441d47b5910a1e02296c52d124a1ed429d878111d21dbc1e188068a5b021c04580850a5a1da44888535115f23a41e188ad88561d94442c76f100f47d4482452d811602143c1852d100e244429a88e9078610aa403c77f0f2213b445689408a132504043808b010a1f6448885090a7e14e447489250f8b14843c1852d085914263ec891112820fd424087c5120a1e042ae877f0cd6154c31d87f10f2222bc26886a10a1215c449245098c8a1dec49e83430ef624f42848807023e0d04442481b8bb224e2284c77b127a2504284835310362212457c9410cd619143bd893d09c213a449288070a120d0c4428353119e0df435048ad8a9615ca3ecc53309220fd23bdc77b0faa1f623bdc77b125e1eb43f0c779126d1ec633d85e08f570ae43ce85a10c62127a3bdc77b0fb21f543bf87e1124a1ed445688e90f561eb445786590d311eae043808b0d1a1ec448883d50f5522ce248835e915b1f643ea87ad115a22be4a0808b011217b441d8938915b1f643ea877f0fc224943da860f0cb21dec0458085085e0efc3d886989153082418347b1810e022c325868d06be1ec23f0c7d90faa1dfc3bd860f0fc223dc445c4ef107f1f742af85788fc32504043808b010a1f1429089110a660d7c1df83d5085623a23ecc9410cc2238434084e712091ea61ea83848ef71ea43bd891101d6045408488f7100e13dc3f0477b811602143ec888b127217b43bd85ef0be224bc3d988e91072155441f47d98fb2249445585310d1a0dac435889d8cba1a62445c9410116022449b85ff0bd2221e3d688478f7e187241fc42f06e60f24435811511ed20ee49b85e98bfe17a240dc37d119d1fa628d87608fcb0ae42a687e38f2215c23ecc7d911ee04543d445218a9614823e2c0870116120424887c48fc3021c0458769090a48443c047d989de03ac4a086610116022433e87d505721eb425086310bd624da3e8c7d50d011f3e089835e8b2f165c2ca80328f9b20e41b887c9836e233a3e2c52312211e7e3cf86988f87045418347bb82160fd23dcc20306051ed6043808b0a6214e43d8c9110f571da447b47a990d60dac455479f8be21e7a3d3c1cd04b91e96045808508591de604580890ef11e862fb879f90721e661b688aa8f2f0d14184478d8fae1eba3c5c2d707411e2629b86988f0b1f5c340477b811602242f6892f126e1de62c685ea8ee704541fa476d85ce0dfc1b34769890a148a3a9c2ab251900260338753255a491495a8009038903a60cc80e88ecf0334213804301351d8e0668427008602ba3aec75b229610048a3475b87fa0ffc8a447598bee11323abc18d062204823a7c1a102591d2e2c186988e93189423e474588c215aa3a0c53f0e7f196c34c473d8a821a621dbc3b7076a195239dcabf038902ce05991528db705fc34c427d84fa1b6a07bc2fb01ed1ce617583028e5f0eac20447238b0206ea390d29d013118a631486988e3b032c01b80788e37060434c47178bde1a62389c15f0b0e1a2428a4709834a1c22387c3a507d51c36096802f07e11c2e19283210ca91c2615991dc8e0b11ac198470381b604b2380c6fb08f91bfe29f83f48843048c8f28420865f1bec19746fd88be11da37dc6270d311bde1d583f08de300c41ef46ef8cae1a62370c1230dd61b9236fc49d01f11b7629f8698839f073c107404f809e46fa36dc44901491b6601680e5060a083a368c6a700f11b2622280a48d6f16ac35ac3ab07c109460448267038209421d8c3b1075e195213fc05504fe112c05246b18abe15c2357c28f0d5b03340208273091d0cbe23e822f08f10c9e1938647065d0fb695383ec87031c8496f838084a30a34128448f810a4a5a057c085015d1236246848e8d5301348df4129851e04a2352c08511750a5614a92368d4700148e3407d80c601f203cc06300f101fe031807e80f7018c03d4167810e059a10ac0670429026e042809a813b021404e4255811209520b4c08702d10fb603483ec812f021404b4411811610421f5c06907d50fbe03483ee8433019c10c421b80ce086a091c065024504960328124824f0194093412180ca0482207c08b081d02660428098882b022c20a46918fb21f32345c7d90f4d18ee3ec87788c6f1f6437b46118fb21e7a307c7e50ec510763e8841c8c171f4438546078fc24b72209c7e1082517163f087b48b6b1f843ad45b38e821cba2d6c7410df5157e3cc87968abb1e643c245598f321dea2abc7990ee515563cc87688a9f1e643ac45498f8a1ec2297c7c50f5114b63e287668a571f143ab45298f8a1e82211c7e90845146e3f487aa897f1fa43d244bd8e7e1d2225dc78b0e19106e3f1841a89731f8c3a244b78fc61c22234c7cf0c6d108e3e4863680271ad400944218d62004a20ec6ad0025106e354801288271a94009438f81b201941c7431d88be0c72206c09123fd096e048825a881301c48dd44078126106a052c08d01490c1e32e830687f3024c20e43f781261082112c06f0449098e048826284bb024412e425f8122097a130c09104c10fd632d84b887e71a3429543a38d1a14b21ccc68d0a5d0e1e3468528826701b4099412d80da04b21c2c6590b590e0e32d84be86f3196c25d43658cb612da1afc65b09790c1632e83048613197418443038cba0c0a1a1c6570d150cfe03883f48663) (ReplayFast.packedGroup 6 0x16825edc58d0b452bce0fd828695d7199c57547338e661fb2360c6c106292bae18a86810d831b043ef484d86d6213243ac36b10e92ba601380b702652b9e34887ec912713e44494acd959a04820ebc057014907560ea81d70ca9105622883a907de4adc20a4ae18116114c3034ad58536064495a4abf837e079a55ac6690d3d25ae0cb80c892970664064494988da0cc24a3c62b1283117c23c493f86e22b823f3c7e70fa524f62c691b09273169c49bd1af0cfd24d61b88d18925f16342d249259a2a0dc455a491d8f1a179a48dc61f122f1af43ed491196160dbc5f1490f86de25aa482c137027a42ba47bc519081d172e2e5822491d3178c2084167830e03640b346d18da21b4a470d29d012d1b7e02386de919f024415580c8915b033c03c46e78802127403d86e701f122ae22480a50be211ea435c0652419201e2cc86790ca914262328508867319dc19c83428bd3093c2ff91328b5b05f434c434d86fe487a087c10f0b5a17a40d9836b06d2191c1a6886a8bd319dc0878647069a16b41b4836b06da17a433a865f0c72190c0d98b3916622be451d854d06fe4aac3f8855f100e1a642f8883b1679201e2a085b1165d17a60d98b408b5b06cc33a810f0b5a191c1a686770cbe18e432188cf0bd20dc41b78a3916322bdc1be81b5163a153495587f10abe22b434c85410b622c5a2f4c647021e0d344678b1111d20dcc5338c5d0cea16b432f86390c861534403869d0fe2157c2f486990be220ec63448078c0a319a2f4c54118b616c626c8570869b0d34182410f8cbe03ac0878807115606cc46785b10bd20dbc62e8c690216180462d88e111d306d463048e1903615343b588d5a34a1a722f4c5b1100e22ac0d988cf021e03ac33b865f0c72190c58c8af7164a2c441be860106e21a7c51c87eb02160ae458b881b09062c74252853d0d3217dc2fa8b1507922c7a2d8c807115606cc46780eb0cee18e432185b116322bdc588837d06e228e42f8810b0d322c5c29e85e9163916c640388ab0366233c08780eb0cee197c31c864306e60dbc5338bb918ba042c2f882e318b61a6424185370a7a317c6308547103613643b591a50eee108c34e85b1099d233e63688bf86de2ca245dcb2906e629fa457c37314e522b62f8883b164922ae40381b306d60da4075867715f22d04598837f02162cbc2f4886b836a2cd241dc60123f9201e32388069073162c2d1481b8906136425047c5897e1e6a2f4c4830bd11dce3f5858b0f3a168a087c6750c8e043c40387728f6b15cc3bac55f0fe11dce1b5836903662ce22f4c4d9255612843b787ec821f19d42f486750eea043c64a45e996420dbc0d98c648b5b16b43b98b2106de1ed43e28c648b5b16b464a85e90f42141c4d745ad8cee2f24652877516420dbc63285ad0f8b06cc4d745ad81ea16b23bac6470eea0d2c18247758ee6329424186771792336432f80eb09421dac15c91a50eee1e443ba84d1241e047c1be89af18ca06e42b98cbe8eeb329466c86450a8a154c2a68cb3197e14c4343c17507e517a62f48b21022a191c18286870f4117a66528cd90c72190c1b9877514ee1e842a086870a061a6465f85f10bd233523bac7b50cee2f24652811f06de319409a837314ee18e432180eb0b5a32542a081050f8a1a640978687096617d42fb90b318f633241e28c8a8b5b047c24184a10eea16b409f47c58cee0414097835121711ed665284e918f51dce3e28cd709ae191c40389af0f6a1dcc64a4807869a1f8608483048f8b1f1464a84f318f51f360fd83028f9304241a483048f8b135c322854107ea042c3e247738c8a15043b947c5935e13fc63d47b589be32923d0c6450f3f15041fa47958a721a623bdc53906c917a62a685710f2a1e3c35e91a50c424aac15b8375072e0e84632455d8bfe1a7a1f1c3e30bd224444a080870116135c2ae879f124915762f489110f921dec49e8941010e022c3d089250a06241447b866b0aa61da42ae87f10d420dec45547a19282135c043808b0f3f152c29087998efe1f8a3c1c49106c917a629b868d0ef624f432b85e90f3e24e22f4c5370d1a1dec49e86570d3217a43d287a111d117a64a0808b01121d8428d883a8a5b0d4c1a14509876605921f1c8e11282021c04580850f0624941f1852d11ee14fc29988e90f8a24421f1c3e30a121dec49e85e911ee0d943da86452412233a2f4c7830f3220e4470877b127a195c2f489110d1a1a642fb85f108fd1e0e3e688e10fc20f8c3bd893d0cae201c49785f50d321e0c325836511ed201e47087e10ef624f432b808b010a201c34c85f711d224dc215c3c50855201e1f188e10c96201c1b283c711ed1f8629c852d11ed0f8e1f187e111ee0f5449783bf100f24dc2c687790b421fa630887ae8fc30f8c3cc88390bee23843c1c52d0ef624f432b85e912221a3434c45e9810e022c3c1876887c723a41f183bf0116021421787610a3617a41e987e1125d17a61df8085011623a4284842f0ec2146c02d83df0ef624f44a0808b011224dc2f4881a8f6b0dbc08a886a87c723a41df88e10116021445688f687b70f6c00e83e2885710ac3f487788a13238428488f70a5a1dec49e8657010e022c3da876912221a344038698910b19441c2480791c2142447b808b010a1e8445747b58a1223dc3c1c77b127a1ed41e3892f1036)))) (q (q (ReplayFast.packedGroup 6 0x410c82083fb207a3b94775c025002a110425a83dc9dcb01ac038904120860fec81e82c51d5e248e06089218df61a64221847891e7161c0a148418042005432e88408e7f227401080150e7e0462420c65b02310aee060806b004a3f7400fc01f0575203e34481590a2115de0608627086e11e22b2c5f32365050e2b281430aee248c400c5d51ddd15de1f488fe8acb050c76b8927018201c42bb856511e613cc7879189078e203c4904565839215940858f208acb15dc06080bd00e220048c984770a7e15941b24577804a00542bb83e10182203e2ed847c8aef15dc22080c108fa3bfc32d86fa9003050c76b8927039213fc08588008aef030423b41c980e207248498581028607240608ed7124e11f423b85db0baa2484491857709ce23fa2bbced7124e198c33e87db0fa614ac3bb8403077e0f1c479853f06be120490e88fe839307241fe85771dd601ac13c8ede8aef07241ff85810b0e42520e4c06b200215dc2c08ed711b6144c7ff41c78392071c21146dd8cfa18de21187d28aef01ac800806d1fea3fdc0a1815f1ffe131c2c088fe828701ac2b788411dae3bfc2bb81431fee3ffc0af80c108ee21340358e7d1e3d050e2bb856f1dfe3b5c420807100d6050c813884d1e6640fa2bbc56f1e45050e4208ed71e7e15dc3c9863702861f5c36e868302aa203a36ec8411dae3cfc77f80c100d63aac23e8477109a3b0c36e8ee49e67056428a865b1dc512c625886fa9e27008400a81191e1319748d94ee59dca13e427688fa9dcb01bc0359045203216dc2ea8f129277153c3ee48419dca210449d8ed71e1124ee79d83ff1e66030423e8f3b1dae175449d83e912113cee4208ed71e763cfe27c84ed09f623ec085880e9e77210477f80c100e23f4423e817d0df53ce642686989e3f1b7428a4f139e6624ea420cee51dfe3b5c0608f3908fa11dc4268f1300e218ac8408f1f03b63ccc79d8447208e0a2413988409e7701c477686fa9e3f01c478f4f399dfe0ff479aceeb1dbd3cce8fb86829dd7009400a865b0cb20f847754f2d88ee3c9642691b29dcb3bfc06080711e4a421c772847d08ee0ff48428f2b88821bea792cf2502aa3c82792ceff018201c47918fa922ce0ff423b884d1d92457a791ced71e253c8677f8ed70a2a002e32d8ede8013002400583ee9e3f08fc83c4f198da2026278bc5db07bd3c56330869c9e2713e427089088acb12442b24f0f9dae142a786c15909661452784c1590a253c161d4840e9e0714cc34c4eff818202f4035868d0ad20b1277ec025002a17bc2d483de9df717bc1fc4ef98b16168277bc48324393bd629a889c9de70dac4474ef18bbe241a774c025002a16a41f04ee781ea129a76bced706aa3b9c05e81ba91b73ba477888ff09f6236a778c4e509d22372774c8010ff613843fe4ee786a23b5e0358ee7205a3b5c7738ee89ddf030423e4ee980da01c48b8916921760ffc26388da9daf3b5c773c0c1017a15aa771c4b10d313b5e76b806b058a195c06084770dba2136060884c9daf3b5c09a850c9dbf030476ec47d08ee3b6e2a186fa9db30d440dd4ed78d12030405e806f0ad6444c76b80bd018215ac34480711d8645a42db91749daf030476b88050ba611f276bc689018202f4283856b0182009400a847d0ba6176446f88f5125a0f841e3916091ab23543c74ed58f6a1a82767c5ef0db93b2622086989d8f17d41048885910a0c0a3f1ce830fc53b0e060886e80130a3c0044ebd8c9e194c0ec4ebb874a0fec1f54eb9837e3ade14e81c49d6b0464758c54106c93ab61578fe89d530a4c06692b4828b05140964ea580b60f7a099c0e702653a8632e91d09d3b1f543ce85a09d33124c1ef4e958cee0d041a142fd8c660bf2748c3c71d1b16342d04337866e486a744c3c50b413a160cb88ce9d0713b473fc3c70f5539ee1778107060d39362fe85910bc939262fb80a3050939161d082b70c3d390e8b1902f07fa45aa71fd01722160ff48864c37a206443c2f19114925718443e0489b81d60bf2449c08d012217d4104828690f3023404882d703f60a0243ac1fb06110e8e283834286c70d8c43a88b910f2199c33f81b711461f742af889312560e8c44d492b836e15cc451473b8e7601f243ac1b70bbe20c605d847c874715142a383a311410d8e0db8362903309cc82b436386c60db4418436386c6151443a83a38126023c29b83a286c70d8c40c491f836614321b1c39f15d202ec05c80b7072615ac0d98091011e43748ab837f06c6204c08f90aa90eb21d4486854d123d21d62a38553125521be311847c909b189c23e481986da2062234c4690fef155c24f47df8aae11a22d9c5ed0d310e7e1a888751c7e0e7c2d9834506d6205a2d9c2d7011a024414282810bea076c1a285b30cfe1f543ce836b10de2f6c43445b38cce21321cfce3f103e0d4443a8879036e30dc45181db073e03ac180885105c60bf42d987df236e0d3c3fb439f811a02440478183073e1a5c1424e3f86da0d141b988509c730dfc35d426f84de099c82e4e15a0a209ac8774e0f817202dc0498393000d34de84c831121c51476205851c9a6712142504c958126023c2998c948ce719cc9054cdf8906137c250487590ea22e264fc24f081644bc8548311220921d61a28874992b12441cc4c37811a02441cf82808b7f16fc32a4c318a52) (ReplayFast.packedGroup 6 0x842c3903e8043008424d8025002a01c4035849d20720f74774854300d601c40ac402180d601c40369009027203ac25880211fe200fc0bb900e807f03ac258806b00e201b4804813901a6061c09186ed05ca00847f880f9008e011481c901504fe01ac0388ea3055a1b6a010c06b00e201b480480d30042403c0c386e1007d008605e8021235112c626b87d911dd00fe01f80f884f3009400a85391e45087629d871680130024035807100da40242c085872082131481f41818c9e0d7a0accea31d9500260358071204e0024036900902b2057c81f4159898a050e27084e71dae249a004c06b00e202f446d903f1db2144a000c0c100e201ac0a1821d04f200040048477109a060439f84b11ffa01c40358159055a15da258c80f109a12c20c0c0c1001211f40008279028601c4037806d00d601840d68e971fee409c80b9003204a115c0c784cd074a3b0c3158e43203616dc1f787550dc63fb40c086fa8dc7021414780cd0dc520b606084491e4211e2407c545018202f4036806b004a0084346827b1fba485c26686a311f91cfe0358021002a197432d8e7d02b204622c1c9170c3900060008005043a01c4407882d0b061cfc7d086988e7f160c00280710e7e3bb434c473f800a056439f482d901e001413c821d105a12c6060847702be478425891b51083150c1af482d800200140388fa11dbd203e355821c900309cc04d46ab8b0e21322bbcee31e25000600080098b0e0872000c001026a0ff40028279043a002440084b1818212c423e4009800a3e7c76f40018aee0ff40a1845704f20874060807100de01ac03086ab031e1334407910b0b0e11f4761862b1c8644dc2db80cf00120002407c143043a09e41fe85770d5601bc407815920fa09143f9907e901f050c10e827907fa15dc3558805899a1ff2258c8410d1212c428a4801800a3cd2355c0c100da42cc83b817302b201b403790a108ea188c86485b7100220122bdc6890b0e144a2bbc21d01824b2a257c5871dbd09e600a80250aee0f7c2d4821d00d60f742598279095e15ea2bbc577043a1aac259880e8d5701ac13c86aa8ff306fc10a47f58c0216e23b1c93b08051aae22086aa8aef3bbc2bb88f900d606b434c46ab91f215ee77786988aef01ac0d68697004a005410e84af07ba3bbc8d9434f87fe0fec812421d843a14f41a743e78cca1a021a7c21d01820aee2a18476843b01b410e8005105a23cc1a783fd07fe3cec15d857b218d0aee0a1834f05760874002882d07fa0ffc2bb84cd031e0ffc1fe8f3b000a030403086fb08f21094355875b019e1fcc03a823f21fe0cbc1f3906a8aef3cec060806f00da429488f84cd0aed0d3e0a182bb043a20b400280c100e201bc036834f2242428c7ae8401098a44742bbc6fb0aed0d3e10e882d11e60014038806d069e3c2c86584010af643121a7c2bb043a0014038834f0eba3e2c49145778d5611e21a7c143031e087441688f3000a030405f807100c2008c147834f02763f448e488f923121bec197857708f21d64837919108a609743b186b384d644d21a7c28f043a033c0a1818f105a1acc3fa84c50ffa0d3c1a488c906de217a3fac00500e242447e8917d0d32054c1cd87f90c4e030423c85f70fea202a479c005018201c423e88f312063f4437d490391e6030423e800507fa3cec37d47f388ae01840c784cd0fe60006067828f0c0e21ac362800100f123ce46d892109c2139c1aa8926905b08740a180c100e201b4416847d1d8623cc1ff90b5098a2482479c07100de01b48b390b9222245cc26685b70baa240a416c21d00e20014479421d828601c4035821d035a409c8158e9709860fec81288f923922482154ceab05823ce210ec2bb0286030405f807100da01ac00a802305520b047559021207e402c26686fb08f23b942fb8449120e20b412e821d1fe53b960358eab05821a62154c1431dca0aec1544ecb855a1a62154c0c100d60094154862302a6210437d8fdd000e3b2c15142a9818202fc038806d00d60054011847905520ab4751901f2012131434c85f7089220b4483825d043a3fc2154c0c108f201ac26183fb0d563c3c80e806b055202fc00a80230d3217dc224882d120e09747f7821d843a3bfa355c0c1017e02f40358eef11f208fc2228289105a1a647a486ab05453bc648b86b89dcb01c403582791ffa39f47ff83fb12463fea490c0c108fa23fc30d84f91de2242215dc2bb018201c403582451242409c8158e9707f618a4812857b08f9248615d80c100e218ac23e88f391e6459c7d084010af6456a479c3fd07fe3cec8af857b91f247220e4cfd108023f0a0a1c1c9028623cc772892107fa0ffc2bd8f169e6709148af457b9e6615ec8c64f179dca24840a188f307fa0ffc78b8f3b9dde3f1278bc3ff07fa001434c88f90b02463277ec005124524860a181c911e63b942c089209dd73c5c23c48f98182110c77e84788feb0af43fa48c7918e0af447c46d1819e01c403790e720aa00ec13986d10d49248600280c100e2464c7ea840123163bac4904f33804a005425a8f238a760f72772c1c9028623cc2c08ee49e4300540528f1f8be21a621f3c28f037e09cc057809b07ce1b4c56881c49e1f01c40358eab1d460fec74f4eff84d609cc8084907920e232415e882c9ddf009400a865b0cb20f82772c07100d6)) (q (ReplayFast.packedGroup 6 0x17341f1442d86de0dac446442b885610b41b588b0885b0dac1b9842d0bea2072216c36b085e022c04280890d6617ac3d9855508591ace2c688a4885f10bc2fa85f30d6510be21788e70bee0dcc41b46b386e6209a217c42f06e61acc2fb88d68d6710bc412461181ea337a217c373085e17dc41e87790b1a1ebc3d987d70c22157c74885a106de20ac1df88210d66210c1a886d109ae140c2bc88328da31a5c37146b38cfe1994417442f86d62252215c6b30856205421788590be6219c368886c8a37140c1a1442f8856205442b86b3085e219c1e28700885f022c042842f10e210b43b0851b10da3934389c5d107c51c060458085085a1d9430882710b4d10ae42b808b010a17d42fb886710da10ac42c46e386ca19141a146d18ef216343d782710c22168a217c08b010a10ba359c08b010a1acc438842f8bde17b4436885910ce1de43d985550da210ba359c86d0d660f8c37187790ba2219a371c86d0f5a1efc30f85ff10ed1ace436808b0bfa1acc72646e186da213a368c3c510ad1ace3d687bf0c3d1aae3c686808c6f188448b86828c2b0dac1b4896e8c27137424184d28c1b14e41fa45c58cde19943358e708b3720e42d1858d1b9916162bd8da90bfa36ba2bdc6010bfe36922bbcda9078a373a257c037095d15a68d681268aa306fc14d8214896312441f9440d8b3600ca0e9c1d3081912be06588e100f10f7623385270ad10d3e29e8f1e84f700e445641598c26031c30a4143896e1c42012c4df09ca13ac6f640238cc6162c74e867e802b18dc33f40098b6e3ada000c0c100de01b4035800100120054012827b02b2008c1ff803907fa429486384b1048a413485780cb028611dc7618425219a16dc11f909d1002154475c414382b20094004802307fe01b41fe90c711f23c44035827b2391008e036806b04f63a0480583fb200e23e401189210986050a0acc06d00d6009413d80090b0e056474084ae82b3030423b83fd02b201b4035827b1e4905660368eef1e0d009600a802502b215ea154c485093d09e63c8857882b300940af8014817f49140e2402582b202fc2c08001004a04dc00483fd07fe01bc88f918d1e661fcc3ad4159817e1614004802507fe0ff479d8efc817f002401283ff07fa3cec0028ede813720fc34140258002009409c8009098e00543fe81b511fe13e41aa8908804b01ac00480250136030423b85430551026e0358581208613340da87fc804b01ac75582c10012000407580bd026a009481d809b037616142c083832086133447783c3078e23942b28900813706dc76f402580d63aac16088f9239223e40608024802b00040358015013602fc09b8139205502fe04d800900da01ac80183ff2171026e03581ad001201b405f90031e020ff404d90b2817f000400a813700d63a5c0d684ae813703043558587004b3b2423b401580d600540048025069e40ac060858708ee00240358015004a0d3c8158e97035a1aac8d9402580d6005474b81ad0182026c2208701002a002400080eb00da01ac012409b802a002400080eb018201b40358477004b161c2c0902b02c240b426187fc804709e434c4015802a033c065800907fa01ac0d68023226e12c482d4023802a032c00483fd07fe0304315847908fa008c222858722bd008e2c39066802b000401c8079002a1b1c72586c50b8a000401c800907fe01ac0d680c1017e01bc03680230962009484f90b92092161c23b847d1d861094219861b0c5642f404d90b7215a11642db82930c1a178c132825d214d0096777800907fe01ac0d680c1004a161c07cc4771e5611f2030d17522de178c895402580d606b4004800101d601b40b08edf0b0220148b84021831e1334091401580120ff41ff915f0b0e00241fe806f22161b2c39586c524d6030405f807100d6008c23e8ec30c3618ac72191370b6e0a4c163894304ca09748934009818201c403582ad002a3e8400485871db90026004800100da01c400a90b5026e3e8403582ad01d6459c0b08edf0b0200848b4401580120004060806d004a005412280f902b201844828eeb00e201ac15684b120be032c01c842507ba1b1c03c43dd819600e4725809880c3056407c8001001201c403582ad0962018212dc433237a07263ec83dc80c315dc0608025002a3bac2208433084a04dc0678eef007201c403582ad00f21b1436386eb1c9608fc368828f0392018437d91ce839301c4011809b1002099413581c904b643b2030c07100c241c4836818f15c115de067803900e201ac156806d219604f403c86c70d96392c39584b1209615dc212809b04e608fc84d457780da01c403790a3051e0304012801508f20f7c30d85ab058e09cc84d44b19dde0304197c17f065d09fe13981bf051e1ab413f83950da6182c5688abf042a0bdc185835684ff09cc04b4121831e04820e4c07100da426c87c80d30ead0566038806b055a03e477784ae81f30024000824500e201ac15680eb018202fc0118159095e1d7407c858507060724416862708f217cc2fb825d036e241c13f883510520aee1e384db231109fe03888c709b61acc83741c981f21614038806b055a056434c40f980e2056442680f882b3196c38981c881f301c403582ad01821a648e482ba807f111c37d4021898a1ff2004c001001201c40358ea3055a0304796806b00e2) (q (ReplayFast.packedGroup 6 0x3cbe1e7835e8ffb1ff479747ed8bfe09a23f3c6610fcd1e1695587850fd93f3628983f49f9307c410080329f830dbc583426d8b6a1b3a134c2690f7e1e743d68bdb04da3e527dfc37314b91b7633386dc9f7b19f48d78bda9f6f1e7415c8bdb1f6e12827dcc37112c53e761e28b4a86a715041a947e389da1f8a2a7c54f0f450d4e1a986451f393c862a18f2095a72b4c5c74fb781d61fa60ed830684e3076c18142698b1a187c13482710fd23e527a5c36f1e953ebe1df85a49e2f3c5c59e48d591aa15ca7d3c54b0a9a38427cec10b0a0e0fd27ccc54b0a9a2802400c8011f2b16342f34f1786e62a3a72ac371158137e672a8f16967737e459d4f179e2e2caa571c37115c539561b78e549f2703ac2534f8f87620f7a029c053023111a6337848308d13dde7bb8d6d09ca273a7becf7d1afe137c4e9483d8cca20f27abcf5707313e36692837115893e2600088229f0b031423b4f8388ce107a7bfc45d083d3c9e2ff8f268e9b0b943a64f7d89b613d45014f7789c213ec4f74f7589da1f948fa4f738a9a217a7b8c4d909da36123e3c55f0f8d3dbe02b8182857b0af430f44bf897e1ef27b5c46707f13bb61e191f49db302940c14ed78bfe187248ec91d0cfd385676c8ed6965f38547768b2e9bdf37bc27c8d7a987b30f42768bfc9ed317fc35d4f679ece343a5b9c66317551d763ae8b55173a13b45b9475d9ed21d7427c8b449ed32d2c2798b689ecf13e46744ded982a13cc5f9483d8b2217f476147b39bda1ecc41e8f66804b37b43d98f4313fa00946f14ded9bda3dac7b44ded9bb237b42738d709ed713742798d7e816342e4888902b227642248aa829b062204dc06780b09ed3366426d8e1c9ecf378c2708d789ecb1984333866318913d8609683269ebf138c5a34f5d890e480a7adc5910bfa179a7abc4670ad53d467a8897109ca2d1a7a8c4fb09c225da7a6cf4d1726151c5c24f4d8a9a152c5bb4f499e9225ec2758b789e97293c1b88b3c9e9313f47a2c4e312ed3d0e27e84e309f2274279fc0b703753cee79d84eb09fe35fa79dc9d309ce280a79cc08f011a060a79ac6670cca2f6278dc5411e360d92799cabf08990976150825c8b6719642d94f2f8bfe3c523ccc5470f32466a796c58324252b4e1b98ad2834f19e40d34f2989020d92793c91b0d713c96300861c8a47058c2914f2387d21d5a6fcc36f1bf13c862f786ee85ab0b5412549438a96250a78fc37d25553b5e76b8b3e9e3b154c2a58e1c9e370d7c08585129e2f0dcc5404f1386e62a2a787c4f91b013c2e2a98e169e0f46bc33e4eff875a3a9277ec5330922017402c835e956b181470c924115693bbe8fb9212926f24dc7464eed86e2290259dcb3b14993bae1e38e910fef1fdc3d14ee996720dc45254ee587920f1c6b24af186e62bc2771c4ed078e127a765c45d1d953b661b78ed89dbf1814334869c8dbb0b8c36e4edd87921eaa76cc37315213b5e1b88a509d9711d420f4dab9b561e8a764c54d0d393b0e1f484e70d021f6c29785b89d6f162c33191b08ce30b8c33884229d5b164430288249d530b741d04e9d8cf20cb259dc371167539561b88a3c9c874a2452941a78446069a713c6630cfd38662c886050bc9079e30581e69c2b0dbc1b98a829bf30dcc5464dab8aae129a6d3c3bb0b39337e72a84d91c4d32ee1e491f2995f0ecc23283f898bf07fc14148dd8002237261ac4e70cf92cd661a883295c3117423e4ad58126467c1b283f5075a04140194abf88ba3f4a4b5c96b1b2a13fc50c496b89f213f44ea49438a9a382a49dc9230eb51f3e29f83d70f9d1e163308784924f0cec193492386de0dac62b492186d631f2484c00111c5230600088c0920f00b40178263018e3f4a482c36b198122b606180c51159240e0ce8390906b0dac41a4901805e007408c48ff86d22c6a445c4ef11161a0a47ec369164120b658e8369166920ae415836b105923e61b788f386d6317a477c36b1975239e1b78d168c6f0adc31b48e583b6203a470c2d90511236e2a186ee91af19b41be869e9193154c5bc40158b22198c00a48c78aae1e8a456c26300623f4a355c6630d5639323fec7fd0fd921c627784f31b2d21b63ea868290bf19a4300869c90b337fc3008df690ab17fc3028da6909b17fc3028df88f5f13c43d748438bfe18145d4483d89c613e46b648378aa6386235fc6bf094d20d61b78c6a9067475c59d482f81ea26c2416c36f18b520ae58b8369165d20a606181ba904f17f46fe47e78fce1a02412c3e90b7120861e391f4901f0b5c144457b8af636aa402c5ff159120062a487ef0d3d1ff63eb86b88feb180455a47f3832603223f4c7e90b451ece27684ef09b2361a3d7c4ed09b227423c6cba90c0a2ed23b2c6610cce2c3a3b0c00110a91d7627684ef16a91d6e595836916250d36336834c8db3036c36c448f819a123a3abc6690fe909be1378e148e7f0214754471780ce2b52380c46108f504a606781288c27199430946a5808220022e5c03b157d0f76152896a8747067c1ee4145832a05121a9c353074515b60d08eac85630ac42e5442f81961a92156c0870d1a022c79491ef1e4e022478e92b31e3632bc79786490c8610ba05ec0bd00d601c4156868d0182203c2b682c48dc7042419b46d180aa083a359c5d502c9155620f83f909220eb41af442f8b6e) (ReplayFast.packedGroup 6 0x3c1a903d1f30906481a28ec4870a39490e2ff85e69e631c4456884b70e523cc2920c54106bd1ce619a8738a47f180433491fca4730a6c10d52379aa231941bf8be08daf117c19846358c6a134a1f6c45907d912ee25d86d6a46b196c3ca523380560f7a04bc037012d036606c8122a46303640b4522f806e01ea915ca4f24530dac53d41a3834604c217ac031005e0bd41d8522181120a34133922c85970a34165521f832a06ea7b5c3ad1ed548460cd824aa41b17c41414611857218422b0c56108ba0e1a905c05d041d1e162718784a403045490d51ff8cc6181434e43bb8c9e0fcc1cc83bb1ed52b9e57386a095bb1a3429b86ee900f201c4ae84ef12ad13c655c8add09e2259a403c4fd09ee2aba3c3c65d100d156e2ad816924ca1e1a3fac6010fe9471e1e2892b8c3a24ac2d051bb8faa1ae2722ce450ab93bd629787ee8ec71d8c33e4e4586ea46ea3fac8390ee61e741ba87bf1c891dce3b987f487030ccc90d436186661ce20e5c36103960e048f645498b1a14a42a491c70b45221e3468ef48bcb221c2f250ff80ba43fa8fdc79d0572169c17d84a4a3eb064c0479290a3d7063c26290e6a3c7115c75d51e188a20ea41f546e780721b9a258c53309613bce888831122a91cce3358733255516de8ac85b722a11eee2a087ba8ec31d840008ef2899f120c26751dd89de47e28ebd10d099a444a8eac2e1084547463ce87ad1072471e7ca81db049a0a0a8ddc2b7074146de2fa8181070946be0ea8262844f06fc11385508eb3028c3ac47a98be61ea2352c0cd0d49412e29b904a8f0714cc3c1414581b6051213fc0cb04fd0fb62db83ed001146b632d91a38a223ea28cecbcb06d62c2a8c5cfa90d3145be17783049bd337a40db8be29bd30da45e5487190e235d427c8de8a2c7422481581372171456e2a5920ea2a7030c06286168d5f44ec87890670d5e44428a5c08d012611328a3c08f01260e624f7c9ef09fe35b273dc4f709e627424c4c48509490e461bd8988834b06941c84ded88ba11da61ecded18790f661ec8e7aa18f124424a91a89e3b150479c810b1e7d38f60c991a881ff05c407f81829c273c747098e3ca093431c6ae45c58b8a4122840c20d2101201e175880694730da451c501da03a13742798ceaa24b49c4151512387a6124c1af50e9832e06ea40cd123103243a2875d129227609ac8335059a29e458434d916284df09bc892905904e643aa87fc09321fd44d61be837b14a944be1519271000d449e08481baa23b0ddc587504b82e2412a882c1cd04c106760ce91a8a1ff0eb401950a9a15231dc2798c90a15313bc85450f987ee16541d68384a1df0dcc1b58a72a1db0db41b58a52a1cf034c09150e385b60a22155c2ab04c543361bf8c709fbb3f7400350c98772101a847c32d0e9e0ca26f6cded09f2423a84dc2b30c312bd684d8af4a18f33941bb8c5487f314dc24c817107f243167b5839887f314dc82683f307f205c40e8416f82de0fca847cbed17e613bc5fe46c18cc21b049094f779eee423a840d1b9212a431282ed05d210143160818304a1670dec5dd50ad8756425279dcf431e7542ae248904ca15313e463850a7a28643ec1339130a1470cb4850c0e70ca9426e73a824f19c942660818032a12b0bb417780329cf70f4c73d46c980ae1b22849caa715ba13b455c4ad795be2b5c2a38acaa10f118423b4e7b822a39ea842c54109220e640bc87d8a10331ac1bf8be69c2715347094c6d98da0dac5a04e7b9cf60c1c176803299af33743028cd6a0e304541844d19a00e3462837c541233e00cc08283f49bdf41c48378dee895f40ac2579066a0ff0424184507d8aa631ca83cc37b06fa2f0261ecc3d183d41de2778bbe9ecf3d9c27984ef19dd41c66da8e0909da3972837c4f309de366a836c9790aa625da7bbcf7721813e661bb89b69eef04dc81a4a039f3228442a98a028f5f1ebc7bb4a17942e151c507505f98b60dfc5eb505d86fa0dec5e7505b82de0e6282ac67705e5038629e86ee81bf037c07086549fc319847f05051818a06ea179c2f306511d662a18758a09b14dc1c3504b89320fca824c6631c592dce33f86b916e5411e57c837f16214106820904709ea136c50750419bca27fc2748d7a937f410482484f509b626fa820cd0d19d213a44de4d19a0823462803d00709ba401c27b89bea09326e426f8ceaa08f362426f89dea08b154c3fe504389d627ea803cd0d09d626f2800d007200213d426f8d86a08334a426f89c89ed30df47b45021a04213cc27b89d8a07b13cc27f89eea07340e426e84f712b140e655684eb12ad40866ef84eb13f1407e80f84f309ba360a80fcd7509ce377a80ecce909ce343280ac4370d31404626d84f512ed403e1b98760a00f378c4fe84e91af140064ee84db14193ffe6758bd3023e26e27fecbe3138a047c6924ffb8b1a3a220a0c3fd02813fd633086651c613fc61268ff09fe709cc2574ff1880a17aa7f7c58d0bc93fae1b98aa29fcb154c7f24f4b823e42e278bcf4b1e2d3fa67e483029fcb121c9004d69879235a2412c5fd1049211e3ce88469fc319ac3368c2c9fbf07845da4fd9a49220e26b4c3c71ad135861e48d609faf155c8f94d61878e3582134c5fd04d13f5623880c89fa7257427f8a9c9f9f13f44b8440d8b321032794c3bf1e51387e70f84e71b35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ce15b86208a5b14b4419454f8a9e4662526c54d1da926062f8873c8e6b0ddc984452d9ce62e645bf873509c613945d7852d13011cd65a88bb1149a2ebc7398b9916fe15343358734949b2ec45bf8a4d175a39cc5cc854d0ae21e3c8d28f73260914b65bf8bb11ce62e642a68a4d175a14b45a84b0b823e04fa358c11f0d6129367398b99149a17c45bf8ba116de4b240d989811e0615cc3c987d70c760f9c5d7833d15ba2c2c7ae8b8c9e0739cc9858b9896df2dfc7398b991e062e345b7930b8a9a2ec25b7ce73149a17c456e8baf25ba2dbc5bf8ba717313c0e5bf8ba11ce62e642a3857116fe39cc5cc83750f1e46949558bb0974f19948ee4ba19ce62e642708b508fc717bc78146b186fe0b9c399452d9ce62e6435887f11ee62e9c29685cf0a0e2e843f18b6e8d6339cc5cc84e10d614c2617386729cdf140c1fa42439cde2082099c13304860fd2282c5050f754c1e2fb873c9237246c33f4f93877e3e4a493c223124d4c162eb8ba695b3180456c452d8cea14b27a5c4eb1e9539ce0db883299770f2465d8e6f918e1682591c58b0b712936526836d1645317e2fa82d718bd39b67368e6f0c0a39ca736c5ff0c0239b2738ce711cee17f473a53038a6a17cc20c83d108991d2623187489e6306fc13980cd00823cc281ec5910c0a16ea7becde509ee283a6ecc58b10be3bd43ab49f38bfe211c746492b8c0224aa4e8c9d109ce40f24e8c9d109d613dc6b649d1939e13744e847af8f5e3df46b889f309d23762980c53f06c947c625992ee947b0dac51e411980b612cc8f88118a5ff0dac53452fd84960abc11252fb836e143297bc34725eb0c0c323834294fb0dac53e52f3a5e64bdc97a52f985ce1f2a97bc4d915314bd654b92f389da138455652f189fa484a856cdb51b36138c6c4407180e242b2474c45511d14bbe02d890107c14bb604a826b10314bae1db83f0a5d32d34973cb4307922d12972c11102061032971c5ff1f294b861bb837f19f54b7e06a86e691ef114c47b52dd8be23c0a96dc59704120e1296cc3b7067d4b5e83c8bd891ab152c46a4e5d9c26397296ac03104c14b460ab86a8a0ff0d2483f4ec98cd61ed476442fd8f3a1cb417e85a291c317c40fe88e0a59f0f242d052cd87ae210202cc36100b20e0209fc683027e1be43ee52b983f61ce28b1c5f7051141ce22e8439083d252e04984671295393e65b836b171d38de3128b9e9c634ae46504b938a8e38c2477c8ef17253836706854d1c6d38ee71d8fa71c9d3fde8b18ff720e604f48014ff7827604e47fb52c985b60e82962c23307414b0e2f885f708f124ae2c5892aa57f0efc78348a985de040c45452bd8bfa18721c2c5f507091cee01d873aa57706cc63052b986d62de2958c3bf080a1d62360c37f05ce047c27586c0a473137465d499f8c8e19144cf4f9986da2c724cfc115060e076c92083bf0b4d18961b58cc687230e447cc837d06fe267a153c2a70c4a0b7a474c3a711d10e8e2bf83a2a46f05340964c6d851a31b2913c43308f105ce311846302e547b623c853b08f942861539226922b053448a4569862215a491c40e581ca4282204c3b7081122ce2a088b298db099c163429584ce0a522e0c36b23d916fe2e085be917f31b41b488be9bcf13dc27e8de695232a441b48a7ca26b17c416c928296234a9c1b683711621336691b8cd906ee3122623cc471a960ddc668505da0ba2f7c1bf8c62a0bb0df41bd8bc6952748dc1be837b179129965328a5714ce0dfc5494a65a26a29941bb8a7e9f330e447cc89ca87230e444ce5049a0ba4122956cbdd06fe3182403c36914d913c640384f082df14dc0b752a786de0dcc1b58a66a54b18544cf836f12d94a8e4d6836b12f94a860ca812ca4bf015c92f43918722262a94fc37b06fa2f12859c37d21654a766108c9d06ee346a695ccad185e0ddc695529b86de2d3a94cc01b00620f822bac7750ae94a5e08a85411e714a4e0848f388943120c26e84a0903f17cc40f4af3866a486a428c08d01222bca40fc53f07aa452a40bc81f102e0db4428481f86d60dcc40f439f817202dc1c9839ea00f40e41b89006a51b17dc8d95083826e420a1cfc39f25194a4600b91bea51f14c41cc528d8f160d8a1cfc33b073d3ebe24086311f5e4902945c19b05114a260fd907ea50f17c437741818a7e0f540c087a89e0f3c1c74652858d1a32d2941c1fb05054a061e48e8ca4fb196431e86390cae178411985cca4db4a742174e7b8b9a1782092c0d30249285e3ce85a693df27bc9368a1701ea39ec93e527f80fe05ae0b591e0a4fb195c506527b8872117423c4a17942e197493cc4f309ee25c24f7d26d13dd378e1b789bc93df195c32d89ef1bc5492692485a0a4ef06fc93ac28f038949ce2b7847aa4e30894125526f831a439a936c1b524c549a69348fc31f3e0ffc1248e9ea4d30fec2008fa104923a8a931c6570cb61eca66fc65d0cae196c3ae86592126078466f8df4a4bf196432d86b4942f195c32e898509ea2d52501ca03142e288248ec5910bfa247292dc3510f15496615b85488e7b196c39e50a386520cb40d090a30259495e3d587d08de3006c3785255819e4be2929c53f07aa0d92927ca8b1a9a093c632500980c6019403490089e07196c3468f029e2b152c78a524d9fba0eb4003524b8cc224da923ce9109e6) (ReplayFast.packedGroup 6 0x2fae5f6887b17d51cee39d8349036a417239dd0b3071a2e64288873b22a942ce859928917a541763d9850b071a417494491548e7717841228237049208fc2d79143223240d487d828f037e033c39d5289a1664b8462b505d97fe2ff45e98bbb17e22fbc2a9905ca1674a241bb90b317fd07560ea82609213242447d534386da2a9a9a0c36b17754ce65fe84eb17dd4cd61df8938a65b3fa41fa420786be4cd424a8493040e07d40195321859e032298dc5410fb20fd424a8e3d9c7a060a7b7c5410fb20fd41c18495092638f47b752f18366144a972c513170d20464088c78a5b72d544b884eb168d3a662a08115267a2e1c306805d1d3149666d089d509d636026afc4eb1abd3dbe7b783de91f723ec5344d879b0e32027afcf5f1695488e4988c809f1f3e3c0004e4989063922000c00126411fce00087f2a3eb000498d4499800212627e4c0011f9107be00081ee881b000420651b980024b6a4a5c0011295467e00092e4a1ff000487f50a1800242822cbc0010b2d426600091f4a1030004840506f800241ba84ac00121290f6600083d89fab00047ea4ad580022b52742c0011d09233e00088ce87bb00041ee40e9800203a2384c0010e11403e00091b8819300040644033800200ca7f4c001233d3f6674683bf11813e261e489cc99cf4c944084b4d969a339a54ccaa7152a48e454c4e498b1619bc7ec4d8786d233e25a8c24d056e39225a6d23919d52c2e31892ce950317dc37747f787922d44316862f0fee16823e8cedd0fa128f627b887a93bb06cc012493186d62d52291c0a30eb2060c2028522925b0dbc5a6490986da28f247dc373162523d61ba878a91c74a3452c48df836e31da46ec5f701460a1a46cc6bd24b2187a460cae10eb1223e3d981b9173121ee76e886c904b1374639482382fa0c22408c36b1699202e405836d06d22a02405ca6906e2315a3fdcc7906d233c23ebc36b16911f1e6bc8d691b411d860008fe88c4327746c343cb8f8e187213cc3cf260103960008111213101be2c1867c801703940964001800223040058761068e4cb413c406d8b222092005c8c1036e230400582d700da0d148078f8880db2374484800b11820b7499c82b700da202c3fd84f90c421f043eb9213102101b6000800b11820e7499c88dd121213f4036806f064e21ec289806f00da3bca13cc82306da223a060c3a5079502f61ce832680d713ac585400b8ec24bc403580bd001501ae46e806b11820d14037824b0406030449888fb11c613b473f8278818301ac460834500de092c10188dd018211f42ea88d911be15e246cc4f909de236246fc7930fae1e4415c92230cfa237c49688f50c5e3b8a104c20905114bc60db88c0a3ef13f48fb92f0a67f120c97c5335a66a0c1a7a6c1151e9a1f0a99ec1150f86194c1fa533b8bde227299cc1b311814cb6460806f00d60b5c9964243878e162c1215337822a490215ec5fd05794cd6329835ea66717d439e533183f61f0a98fc115170d246e33185fd1235430e98f90c2a2c7028c8b14c3198621dc2997c0a900f54cb60fd824a9863162c6184ef39de642e2995c1152482194c18253298b16120c33783c724914c9e2c583e90b421f143ab48c1918200041b4888ea64b17c444e50c1a63e43027b7c05b1edd4c8e2a691f8a19308b473d4f4d8ca649025c3c54107051fce04787f291933d344648b86a1270dac5364a9d953a424a292c52508ce4322871c66521c54c868cf835ea63f4c7c26684c522f94c7e8bf84c723094c769598284a6371a3432a84998932125c019478787721e1a98cc5ff230d099e33f87d50f5a246c13385e6923b198c48e531789fe139c505531586de2d4a841d0832045410e26e90429b93131406c4d639ac636dc1e38dc89e17031423e48c991922e7a72bcf0b1cad469e2a585471b11235e8d091a711ad2abe5578a9d89e613bc54e4c2d8632173260fcc1f185a266c979c4dd132130b626f84f71859307e4c78c1309d6307a738d1e701b1277679d8d9909ca2772557d2f3155d39b67368e70a56f3c1495b91e09f93194c24984951f921f0a989c3c91b564b3a6c3cf3b141a361c27d8e1ca623130c26290bea61f028c2fb8f32a61b07fc1c24e898b163a22985d2530c9e1ea2982c6690a961a8294ac6a5252a4b1a944d0b31905495e2778d32a467005c91950759ff204ec83a5237811a0a0235bc05d0d6d07be0f781fd006544761be837b15ed2ca688e8b288ad30dac640418d831a15a2917cd4906d23332913c23325660a0282ec37b0fcd311e82e8c46a41f13e457d4cad970a0dac656520d86fe4aaa8f5c37f241d478e5bd836b194546661b58ca697230dac5c850e38cce19846174ecf8cb63b3a81ec54b1ddd39467098e50a00319a481e472383321c8a2b0c5310ac10fe601683f89e0b11447824e6f8a7239ba7f2c06b1d09221e2fb8886962309945884915832a24527aec195246d3cbe29f8f2e9e070d249444e73819648ba6c5c2db241935f609c91ea9763130c8f145c58cf617125d7c5f121c52eb63328ec287f300641fc4ba18cd63f9256ac54115a91b6600c86d88b8b19842e24b9993a240025c6c3ab076a0d7a5bfc45f259509ae6be8d930a9a362a06cc18701b1025e135809696df1174913440d8226041420647e98fd2169a5a8c3c909de495a3c4c68d0f11)) (q (ReplayFast.packedGroup 6 0xda4592487d86d6330a412cc6906d62cf2405c36f1701041e08380328ff70dac66847e792fa0dbc4e047d7871604b20e7c65b0d1a3bf40e747c386de0da458f47ab963e0db4524475d8eba318a3cbc1db22c51e166a3855d1a951d761b58b368d030dac666434d97a60dbc57d4035806a079c6d08bfd190236d41a68d9912621a046bc875d1b224b749a1475d8d0235e46d6858d022a0b9c1bf866d22b6152c1b687eb15ce2a9c3ce85f10e7a3ebc32681db0f851a06173837f0d0236443468537264a4d0a340c66d0a961214573858d1b590d360db823183ce361a0d1c1a32171079e11880350f0a079c1a684d7215a308c3408f4302161eec7b7864b1d9d1a0663b81b310490d3634092130fa646943cb875d06fe202c3f3915b069a1f5c96e8908869b0dfc90987d3234a456c1a685450faa183c2a081150f561a3424892dd06da42ac767835f152a10141df84288f5719846c7858d0f564be23f3d2130cc21f546cb858d25f21eac1b58b4a8f5712042a08115257e0d7a3aec68124261f4c8d28c7918ee31f43d581b30eba26823d5c8fb25ba31d42a591ff0baa31ea3aec54118fa484c3ea879d022a1eac63a849106be0efc3ae892e8f57152c8fb479797761e5c96e836d14b11e5e5f9866117e2152c8fc46819906368c5ff8daf0cce163434087d50f3a4be43cb81150eba3eba0f3c7850462277401a82310f0a1f9c3fd81e703661eaa405c37f24261f4c8d28d9522b63634346853706da339c54f47ab869a21f43d585370e651eae1a692130fa646943ea87330d1a202c412920d0f5520964e986c11afd202e15c9325113a17bc1b68a99152d079e3c287e70ff6199c63b8c7103ce47723fdc6671bde366c3f4c83f0d011f9e3c28bff0cc22fcc5f691dd0a9a2fba3d5c36b168d1e5e1b58b568f0b06dc118473384d6152c2a98d7e8c934a5c7e44633822a4a5c7e4860c846342cc31982310c920da4677878519d5192601a838d0a7a202c49d93250d1a3b2c0034231806a0e348598633046231dc3c28c72846324ec29e880b18fa17c444e86430c921a340038253080a47bc55a8c7b23564acc1158231050518ce641836919f50d762f78f08806b0d7401a863319011c7e08f87328c670da41b6836b19f22a9c1b38b548c073f241fa4367822a18ca12ac2d72422203a0f3c54d18e500d63cb835d006a24ec48481e706d62d5c5a9825509ae06dc1898b4b02163f3a12ac37f1049079e01a890912761e5c1ae8c7f1906079c12a84d70626042c4d084fd11bd0c4e7b780a32635095635c87dd0abe1f6c35e8c7f036e31dc2b8869b0c39079e35c87d3234a199c9a2403586ba15043cb8667022a1eac3fd831306d20db401a84d7111d00d608a803519ee18cc552403586fe0b9c94b811505ee484c56487e7100a1f5430185450f3a1cdc44388d9092212c4855924102c60eb41df83670b4e1fa40e08255212a1c7c01a81e691b333b43198a9a910f154c6c14633868a21d2189c35d0f2e1eac3fd81150cce236426b9213110e1f5463a879d0922267c92083bf1df2169c2d08c7b03b61624319830906260d148594313a4261f4c398866715921f9c18985fb0a8a084461690aa91b304542a0888fa67a2e1c0ed9334910f484c3e98777110e42cc0d989a1174231ca443d07d0fcd1fee63c87fb036621f64ea86c11b011eae1ae9297022a15043cb86671906368c1b4836d19f62aa410383bf0eba24e23cbc35d17760da41b6836b17a6296457d81b3131a4ce443e8541022a081c1df8bff17ea484c3ea879d0b4e1d760ed879686bb0d74911835d12761eac1b58b5716a62bec1bf875d104b2014296475d836e1d723d5c35d121231e46388c7f1776320c33686b90faa20943d687d10f5631bc1df8759080a31f42ff8fee90f717fc46c435d86ba21ec640836906da33e45538887036e3c0c012488786da2a9c6da8bfd06fe19b46d88da11af2221c6b48dad0f561fac2ae487b86ba223c1b4836d10f640740db80251e062a7454b487b86da21ec53488e317da35dc1bf88051ae9238e330836d0d1a19743e888e315462a949468d6695470dfc90987d50f560db4346865d100a3b949468aa291c71a344718bea94d3367c5fa837f100a367243dcda31af62aa443d88871ad5223e63c8c71104a2eec3338c8318fe484c3e887d518de1e7444781b718fa1fb47ec8a68911f320c859880518f91cee5f684f713190d7639d835d1b6a36c45fe8c811b220dfc1b68aa71a661fac4478c3c9a6719b42ae8dac987b35e42428da105721dfc3d58d33077e1f1c0758d6e86bb1cec82e87d50fa646949448d6106ba30f46c984f7219a35ea6c9d34706fe42a40dc89a0987b2fb461e84f7037226321aec77f25c24d241bf836d06ba35ec6c98aa90ed21eac76e8405077e1d646b553498efe0ae46388c7f190631d43d58edd090a34cc1df8c6f01d635bc53487ed18f9358639d888f1ac14d1e4ef81b51bdd358639d905d0fa6469494487d525c2199c6b093469adf150c2914d6186da4d246b78a9b0f560b5c0fd91631ac14d269a48d7b22b606dc6b85349868a0ae42428d3325f203ac2c6887515454d1e63f8c83268b157463e52e18efe0ae45f68bbb17e22fac3d5836d090a34cc2a183bf14b203ac29152899b46367c63c8bf50cc20dfc2ae8d9ca0bb19fc35c866717fd) (q (ReplayFast.packedGroup 6 0x168231bc63722c508365d28b071746083459b462f96c62cb457e820d16c9079e0f381b30625036e111832d2436036c3eb832883cf0c4c0f38367836e3cea0f3c74f06ce0c4c1a287610cf618bc28887bb0f92079c2e88bfd100e0db46518f4b178d201e5608f4b14c11f263e4836d177e26947a58c8e8f932ab452d8f4b12ad1eee3dd836d1362329c7a58bca8f77258c5318f4b15891d86189867b022a4a5c2a0876107ea1e160db851283cf19ec2cf84dd03cd18be11a916f025d0d9e18982d703f6458c1b343138cf60bb431784d71e062b9c37187c90ca61eec18983e48c5f0bb4317863315ce1b8c83f89d31476076c3338fbc8c5f3c0c17644dda48e18bc77543e597de0dc4403431389e6079a176c2ed062618cc3a788df09ae401c78e81151f921e7a189c2ed1e764ae43c281fb0ba20bb42d7867b0cfa1f543e982b90626143c26e83e51a4227045ef88cd119633446a38d1118c6047c07980ef05ce164c90f909c87cb137417685af0ba24ae418987850cfa1f543d6879d0fa627ac1f28e8d17b61de42c687bf0092316c5eb89bd118a33e21f2c7850cfa1f542e8867b133e0f924f5d2b90f0a19f43ea85d10cf634344cfce7f03cd137617685d125720c4c3c2867d0fba157c1b484dd0af232f226ec3690f0a19f43ee855f0fa646943ea84dd133e1efc6488bbf1e3e32723dfc58d0f7d267e1b48579198113761b4857919410c4e33d81150a260c4a176c2ed0c661d3c26e88de8e9f19e41758223066a486c194832d02061d3a46fc8df0ba2274a1ecd29707b1237e3c2867d0fa61cc43ea8a3b1e0e3ef42c683bf03b63d3446f899f06da316c3df8c5c933f29b4542933f14cd237e3c28f07077e3ef40ed8f4d0b1a19f43e987310faa28ec1b8836914da29bc3dfc48323aa3eda319c633151a0db4633463386e20da453c42ed8baa0bb226ec67b09ae18cc68c83690f7e137427b89a68f7f26942758c8e8f0b19943338f3506d22f02360c7bf0c5e19943338eeb18250f9664b83691a290bb695c81fb0ba20f943c286c105da21e612291628f0b31e443c90208d8319ec0f390e30cfa1f4c8d286c10f0a1efe33e87d50f3a3c1c73f8ffb190a0da467e46c1a1c619f43e987310faa0ae436087bf1cfe3bb471147bf9c061efc60d43e5a572438c0fd85d10cf641c49988633252e3d3468581e709ae0efc33f87d3234a0f9449b8785a45e311c3c2855d133d0f96871867f0fa61cc42e888df0d820f946238a251c46332c9848c428d8337544f58dbf191a1b0460648df99b60da46a948798cf6237c60f8f691a311d8e27f84e714110f9632886470cfa1f6c35e87d50c1e0f1430e8763086217ec1f28095244e17321b3c34505ae21e42e8836707b635a2176c1fb0f9a0bb46b742cf85120b3c1434d6f91ba458c167c2cf04c5342e32982ff1a1535a63e686510ca621d40fd80e5022235a42ea92270b9249ec1de4d6983f646fc1254143828607124f0c3c7078a27826b3cfc91e5e0392642c3c7078a32126b0c0a100bd34ce94e905f06fa0da45df47bf8f7e27e2685cf2f020d33e617392f91507122c2c94603a52e180a083c2ed020e4b3484a4a6d950629b4556873512ad1efe64b8ddf06fe4c22339c5ff0f7e1fac722861e8c6b047c31a867299db377c08f89f88f0b311c3c24761868a194c24a84930ec132665b8836b193129066768a4106da2c5a676c373212529265248f131dd1339e1b78b0c8fcf1f9c33d835706de2dec66cc2171e95334669084a11a21235e70b8a191a721cd465e45938e62047c3398317037e0a6c0e287110836164c2448422841b17fc46b41f9822a3d34920820d03f11e363c6852c98f3410c6f084f7141531d658284ef15fd31a62ff8e62987b42c409d90229017202c693494396f60dbc690431b92860c6a616c8fd16712a4e1b5836f18c9238604f88e093bb2a4c66c493992722772611c0f5133920de706854b106d2ff64d6836d12bd26366f3898c8c0704543014aa386da318245dd0ed11750806551836d03e30dac51b40e597e208040f880e4955f0dc45574bf186060c24088909481cb039484a830494ab29d43d54a3b94760dc41b48a5494772ee41b68a5694734a9c5888a3914752fbe541836d18b52fae65084eb13552f361e48d0a9777176c0f34ba79536292a5aac4d70f7618820fcc1f91fd12c7e2a0811522464cf41fa8495201d2b9e101907e95932c342b5c36b1799067e0cf856a956b2ad41b4837114f52ad6547836d18d10e4e8a98392954f0df42ae4aa395ee0dcc52a4a898cf6079a4e9ca8906e2274a54fc37114c129d61b5837314e92a767e08bde93430dac4d045058a0a3c6a525ca4b06da2c8254dc37306d629da102c2051533293c1b68b24840b0dcc91441f3840a07cc01942098bea082200fc01f000d2a561018738951711cc06447c386d631ea3aec7c30eb929a675e800094930dbc77449dd95160db463249d386da318a4cfc36919a1263650c84ef13e9231e66883691a95169646385a492730da41b88a76925f0dbc5d548fb86de2df2298c5310d310c6e72b8e34803f007c892404d809a0d7a08bc2eb063604b406d8304820f045c08348e78ad6067c1cc48e389fe362246fcf7d09ba13ac4ff41cf8922073a46cc333240122762a68ba6911f0dac4d9488791ce2dc2412c82506de) (ReplayFast.packedGroup 6 0x1ddc3ea879d053e184c1748cf31d223512174c3e915110a7e6888d1319d2163476186051a3502fe33d851106ae33644de89c312de120c05f42138cba47220fcc36f1611035e3249336817f1644338406b80d63d9433e87db0d7a14bc33d80d7017e2f4c5fb8bf9151207e41ab821314b20af42ed8bfa842707fc2ed816f84222fea05fc0d700d63d9433e87db0a5e05bc109829f017e0ba45ec831780da176c5f242e981ae084c14f806b1eca19f43ed852f02de02fc1b78b0100da176c58640bf9eca19f418b80bf0b221f6c29787d50f3a2c044258849160e28dc1f48bad17b6163c0ee81e30b7a182457b82150e22106c24582e90f950c5e2c8867b06ae3d9433e87db0d7a14bc3ea87ad0f3a196c18b83ed0b7612241b78ec30c0a2fa22ddc3bf0ace3a3461283e91f46459c1a7851289131eb43ce8c2517b63fec0ed80fd18050fb63d6879d160e2f6c7468ffb03b60efc07e8afc862f201c5ed8e8d1ff6076c1df80fd0fed0a7e06b816f1221084e06b816f00d62c241b78be082df15040358f650cfa1f6c29787d50f3a19ec324811503f249041fa83bf0a2637a47468bdf100e16ec54f40d781ae05bc6fc81f9151105be06b806b1eca05bc3cb8a390cfa1f543ce8649022a07e492083bf1d1a351469085911d8618146a5416f82de035c51c416f82de084c2c880d700d63d9433e87d50f3a192408a81f924820efc7468e55175a1814463421382de035c0358f650cfa29243ea879d0c9204540fc9241077e3a3449f416f81ae01ac7b2867d0fa61cc459d8649022a49041df88c302de07e610181f882df008c57140d780d63d9433e87d30e621f6c297865b0cf6035c0b78cf519e633ac7ff89b90b221e341ab8b2b05c619c418b848904261f242f882d90bb60a7c67883ed0a911f265448cf703fe08423c6c1fb03f22a220b7c0d700d63d9433e867b02de2eec3ed852f1eca19ec54481ff03f20d5c103d29b04224c520b7ca8903fe07e48f440d780d63d9433e87d50f3a1f4c32d867b0f1a1e5c103835702de17c416c85db01ae16443e483e91d860a7c30289ca8f9334845ed8ffb03b6458c67f40d79eca19f459c80d71a8905be33d806b1eca19f43c68797040e0d5c3e987770fb614bc44982e30f92005424088c500da0fa424389c71a6a047c26a8545209a05bc8258319025a42d2462c8d31a4d1f260358f650cfa1f6c297878d0f2e19ec1038a931125081e2a087db0a5e1f543ce9297022a07ec2dd820703f20efc74687c88f2f3d9433e87d30eee1cc44e28ffd1a4a35341f4863509a613543188ec30d36355a3c6c06b1eca19f43e987770e621f6c35e852f0faa1e7432d867b118a232c1ab878d0be20b642ed89570b220dbc3cb83e9175a18144c3829f8eee1cc433d811f09a618d4243829f239223323cbcb7b12c61e5c5ed496396f63fec5ad495786de23f2466c513243e3d2a3c6c8cd0cf601ac7b2867d0faa1e743ed852f0d7a1f4c3988777118a232c47d836f0b221f6c297806d0f1a2eb247dc8d31015237e48e8b511235234e33e88d18fb61af495e48cd8cf601ac7b2867d0faa1e743ed852f0d7a1f4c3988777118a232c466836f12fd2336466806b0cf63d9433e87d50f3a1f6c29786bd0fa61cc43bb88c511961cd41b78b20919b19ec0358f650cfa1f543ce87db0a5e1af43e987310eee231447d88cb8c9204540fd85bb248207e41df8e8d1196233403683e9199a289c1bb8634919b4af471248cb9446388439a8cc885a30a0c14482d1242116ee2a08649022a16ec7e648c580d63d9433e91e90fa61cc43ed852b00d6192408a81fb248207e41df88c30046465471148c39c5628b439a8cd291272cc459c806d16792176521806d149d16ee2f881fb05b20a2491a838d24a2001a108c591123a17f448d824d0b760adc14082112421201e6228c41188601b461247f7981e4af460547d7867e0ed41b247c99a8a35240368d20820f194c08343d989de1fda04bc0cb012d07e61ec929703f11eee94b8b1e8ec3150499e43f9805e0fe23a7c4931e5d1b9e1478f30844f019c113427f806e09fa2adc18b0ab518de15b92ec852f04f496f41cb852e072a209c13d0dcd083644991b880db19bc03641e7a1022fc20f2c6830faa08340e1413f83ce01ac33d85d50ba200d409f86830faa16bc0f2820d06de34444e086111a41083606b868283cb1a0c3ea81c386de34544e286111a4904fe33386830faa1eb43ce852d041a03c62c68e8d17b63fec92383bf03b603f45ac406b8baa01aa05fc36f06e6295a035c5d1017e079c341867b0b5e00d4035875d01af0dbc79a87d50f5a1e743e9858d1d1a2f6c7fd877903ca28e41df81db05f203f43e58bd5137633fc4618a8280d71a0c3b2806b01ae1d72035c0f1160e25f40358b7a81e31a0c3ea87ad0f3a16347468bdb1ff60efc0ed8a3901e203f45ad806b12e503f646e8ff10eb1035e07587d30eee1f543d6879d093616347468bdb0ef2163c1df80492482120421181c301ae03f4372841300ca01a4269885c81e32c3431b8afc817f17440f3852d0d061f4c39887d50f3a19ec2d7803506de3cd47fe8d47138a2f8c2c782e3062e04fc07582fb01e23ebc0e380be81db258c5318ac50e6a29e205fc6830fa61cc479a8ffd138a2f8c46988d115d60c5c0768013053602fa2c7c3c10b1e)))) (q (q (ReplayFast.packedGroup 6 0x33dc859855d19f5070e00a84ff151105be995929707a6079a09fc113020a165a079c59125f103c6419916281df37dc6dc8e891ae903b666587d1191902fe28a8fa8813b029c003406b99fa3fec674403f85b217c41684015807e00540358c1b111637a461d403f802a02747c6809d007e0bb47b280150cfa1f4c3bb806b124a02fc7dc8f650cfa1f4c3bb8731023e1cd43098c7d07d2230a05fc2ed1ffa353430983e919e9027600a809d1a4a0da4653409d80d6005401f82ed1eca19f43e98731013a080c2fa80ef0cf6144405f89c506d226c205fc48304ca19f43e9877705ee047c3098cd9048a092411b928304c6402c84e90af214a033c01d828f038e172c38384b724d61b1c0e283e900f902760358015007e0bb47b2867d0fa61cc405f80ef013a3d9433e87d30e620dc4076409d8cfa02743ea40ef93f234546ef8735192d02fe01f82ed002a01ac07880bf1c56360c71183c7004502fe0358015007e0bb40788f650cfa1f5415c80bf13b2208451240bf80d6005401f82ed01e219ec2888f650cfa02fc3e987310faa1cd408f80ee81e33d9433e87d30eee1cc43ed852f1be627e46ef8d751bee33b41f48b230c6a135434d8e0281df07ec07788dd22c6098c12290b881df332c76e8c8c817f1f547b28d15013b35346928d470b16120c97c8c66807f005434187d50a5a01ac0e14015813a28ec00a80bf05da3d9433e87db0a5e1f543d682b9013a01ac2fa85db01e203bc0f280f3185600fc61340f384063bb40798879181503ce2c88bad00da181462940f197ee2fec01fc91b1eb60adc1269282802b005405f82ed1eca19f43ed852f0faa1e7404e806b01e200fc54480f31d222a7a079cf650cfa1f4c3bb87db0a5e1f543ce898f10fe22046098c171832296c7de858d0b1e2eb41f481e303ba18242de82150e22106c245811d09a503c67b28a89100e491c077403f83f60ae43ce865d0cf614442f882d905a20a2412482c101e200fc7488c251dda458c604403f982e3fec01f8c0081e32fdc5fa91d10c0a2ffa05fc09d00d619ec00a83570d061f6c35e80bf0ba2176c07883ed01e6339c34187db0a5e01b40fc40f397ee296415e8bfa81e317447b285db0b3e1a0c3ed852f03fe17d40788c2b0422309a078c6830fb614bc7b280f10cf61444878826505a2091c119902b222200ec0df81eb0e0e49ac10c87f90b2218245d640f182de2fda077cbed1826306441e8c1c817f005434187d50f3a01ac04e8a8905d23a4458389950c22309204ec01501e2027417680ef23421f6c297836906e202fc14f8ab500da29da05fcaa1017e2a92077c01501de03c404e82ed01e6199c8d087d505720da43d6813e83cb080c1848f931d8d04fe101813f048a22a42fa82090506027c126820d077e47cc24f86310bce32942fe8ca8827f0c2476380eb077e1afa079c09d05da03c43d8409d802a03cc2e880f123421f6c297809d1bf229241b7837110b90276035867b0a2200541ab80f30ba2167c07880ef234207fc878813f04ca19ec1ab91a10faa0ae4288836f03ca109405190670082027425d81ec83cb199c3178eed11f62df209fc7db0a5e199c10340f3947203c433d813f0bc103c62ed80f101de199c544924713a503c607881fb05b201ac33d85110be20a240cd82c10cba0d3c2ed80ef23421f742af87d30e62199c5449247091103c6035867b0a2200541ab85db1f523eac0778edb0cf60d5c28883db22be199c33d851106de4ba492387e681df00548d087db0d7a199c035867b0a2203c4176859301e603bc08f8cd9047e092412282370bc216ec55b837103ca2aca2ddc2f704ca17d4941824d0b76098e0978131005a030c13145bba13a42bc852900b037e0a3c2e580cf0e0e182c9358729038a247416345938b2601ac1f2459381e2005403581fb05b2176c33d85110be20a240cd82c123421f4c8d2821322c6164c6b68d711e3e35ea2c9d1a10fba157c3e987310d8212262bc88d681e301ac0788b2e83cb164415e85fd152e3b0c55640f180d6005433d8357091246843ed852f0cce03c42e881ff110e0dbc1088b6c81e31224035867b06ae46843ea87ad0f3a199c2f08a890b2616bc0f280f0891301ac00a85db0cf60d5c2c991a10fa61cc43ea87ad0cce122418b8a6d06d20dcc58b44898cce19ec1ab859309123c1a2c9c67b0a2227d466c8dda891319ec01a836919090fb66158c27057a297218bcfbd0b1a3c1c189c1db061f0efc07e42e986de2bfa14fc37102830da453740f39bc24af46ee40ef93ee4af44fd40bf91a2468200acf3500d619f43ea879d002a2f5c5e98e9117be17445e98bd91e6a19f43ed852f062e2f8200ac06b0cf63cd433e87d50a221e7400a831306ae174454480bf19b234347488d20817f26f474889c0802b01ac00a8d0d1a463cd433e87d50f3a33ac7488d210bb6231200ac06b1e6a19f43e987770fb614bc05f89bd138626e42418591002a0fa42de830f0c2502fe0358f350cfa1f4c3ea80bf0cba19ec28887dd0df21ddc39887db0a5e0ae408f8cd9048a08dc11f824905820a7c17484830c2601a41f683e319e63bb46829163028203ac07780f3060e3194927865305c2191c17793090b2607540978d368283050425143ed9e6a19f43ea859107d24be462b42e99a26345c0368ce8853f176c08f867d0fa6) (ReplayFast.packedGroup 6 0x145468583068673289c1e389fa83cb40e40eccab909ea259a083c04f07c9036e083834501b60c240d9804e820f054406dc0db03b20d1c0d984dd25f64a5c083932a83b3036c0db92f081b7036c1a381b706724bdc0f2823b08460e8206dc0db036606dc17681d90582134e32e83b7888646ca0ecc1b3068a06dc17680db0cba07642d485ab06120b042d641d98a0a180c1ed41118cba040c08882ff25d60edc063825f03b1036e0db80db068a079423f85f30406221206dc1b709ba4c7c0d98b9905823c242a18ea103ca17841a280db06c603942f08599068a11f4269845f08c6191432990c9060513760db847f03cb06cc0f285df0f0907960f284fb09b914162a084b689f70d1c1a185d90c86191c7908305022a0f6a26ec1e509f6176c28281150ec213741fa45058bb607940d98b9907b60b0499d44fb83ca15042a185db07b507960f281b30f0a0d1c99592fa83cb0d140f2932b036606dc3d782c10cba1bea0f2c1b30a8214f428685db09f6150429e81b30f5e0d142ef85d502fa486c0f2803489f70d1441144dd8c96124c02e8ecf07bd135675c81c5051e4532269c47f08fa10dc22f83bc869b1b5c21b83bc85db0d34310417185da05c21a6cf3b069904ee888813b213d12ee02d83e0896f11041ed448989124062250d139226e0ff480d449fa2ae42ec1889112891738041e18dd284c7407c1314489a23e0ff48904423850e11f220bc74b1faa17e21dbc3b703a24baa1c9c9b506da259a159c2b3072509ae399826b234e366a176c58505d90fb697e83a087cb054418443578bfe1b0a083c4b3079e041a1a6c34d09f61384506434d943e13a470e4317837e1b9c93a42bd88861d02150c2a105790c4e32883bc81b70bac33c80da838f071c8af424f9926093c55842ed90aa36ca174c24f15710b4623f844308821bba15ece1b1cb6154c71d42a19f4e2e4c71d4287818e4aa2131cdad1c02136c71741e5a2be090436b81c7a0560ff48b341819b563be20b8c57b1b5d043627f84e71409042e24881c7075a0e62080d16311ba0a848d7406f82e200ca00ac06f002901ae1b5852c802b00540358c291876138c3329323189d005603780148137207c0c087a9020204342cb4015813601ac00a8f031475026e131810b03ca01ac51c82bd050e0b441b785db01350a1e4458bd6821700540f2826307aa14fc51c810b0eb2448c4598abe84c7098c03582bd09f20d32131c1e500d61a0c3ea87ad0f3a2a7451c858d0413082474641e5850e079413142d1857a31d4277836f17ad0af65ee836f16090a1e035828715f20dac5dc426380d628ec00a8f0304c50a7e5df8bc5178e0f645de426384c601ac143c36f06d22bda131c06b17aa2f7c5ee8bd91e6a138c78383c517a501ae0358633002a3c0c131806b23d109c658591fa84c701ac00a8d25036a01ac69e8d570cce138c991421181220234143420d8b1a24dc104c31317b505be1b58c5882bf23cc59940fd8bea19643c4406b802a06d410880fd00d62abc0af80fd09ae1eec106415f842203f4106806b002a06d455784d70cce057c3b081db1279057e333867f0fa6469410440fd841a0054573801500d6083407e8f030cce19fc3e987d507ca274c3df829e81fb005410680fd02de057c3dd4211802a3c0c10640fd802a199c10680fd1e06274a07ecf0701fa3ef2106c20d042200540da82199ebe13e42738b788137086446f85d101362e5a10ccb9b11162dc2108c06f041a01ac1b4809b163908361b7806a841308247878e168413139c6ca8f1f1b45081e170827083f316342d08f29084507ae17d8bda83cf0dfc402406b80d601be0da801480d701bc7b386670cfa1f5415c877f00d607ac6878d1f19de3bb468084830bb647cc25083bf01d6079c2a185230eb234b420b847c83d7199c0378f670fd1079e5518a8683cb2b9c00a406b8cce01bc7b381e703ca19f43ea82b900d634446908cf11dda340a035c2b90f3a01ac26e8b4c83cf199c7b3867d0faa343c68f8d390906163497c8c6083cb3d9c33e87d30faa079451c89d307ca1efc62e836d1509079633e87d50f5a0c5c4458d1080df465c0374107820e0c120e3c491218a12c207ec1db077e3d32037c0150cce071c07e85db1a7e01bc2ff8d4281fb33bc07e8d38838f199c3f440fd8cce19f43ea879d0a82042c33d858d1f7a24dc7fd81db077e14147a688b30902124c51c86dd261e2cb200ac0fd002a408407e81e5138a005426b81c683cb03f400a84f703ca13fc6ba41e5802a13fc07e84d7038614b41b780fd19e9071e0e191e881fb071c07e801503ca4bcc4c741e5838e03f400a898b09ae070c48741c7802a13fc07e873b002a135c07e84ff03860d3207ec0fd038e401c00a41c783ca071c07e801509ae070c1b8836f12a1079607e81c712aa005426b8373038625ba0e3c01509ae070c0e341e393c6139c4e640fd8cf6005426b80fd1732070e2a0860281fb005433d83570386071c07e81e324f225d20f1c36f038507764ba84ef12f503f6333867f0fa646940ee836f01fa25f42ed8983154e261a07ec67f0faa1eb43bf84d70b1a24dc8d883bf03b62e1c3bd878301fa08d44bb849312f20fdc4b9851d0816131485b41dd86de3d144bd41c7802a070c27f867b06de4b6a0e1d2a5002a13fc33381c30bb619fc33387d3234a)) (q (ReplayFast.packedGroup 6 0xc0405c85c70221087602f80a108f1081e22185f883b3076427a893483d3110c8e441d1946228cc2ff8a34838728c45198a29146a27cc51483c713f9067e0138249004e0d2c06d8349048a08fc11b847f033e009428a82c1071a3c2400a90492232450c87d903504fe1124834419f9e9a070c8b1803f068904ce1178a90825f273c7c489d481cb065409940b981720394305410789d2459a05cd17720620ffc8bc403f802a02e405d803e81cb10041fd903281672b842264027804e02cc23a80270166041c10181fb036a184488280db0bbe0e3400a904901ca04549958e9905a60f941c9410781b60e34013853d0cba02cc00a81b5060641c4329864d0c8e0d3c10e85b30bbe075482480e587b608c42888b99049d02ce013853d0166039479c80eb1c1e2ba40da92970176036c00a838d03d2041c0cf85dd01c204bc96180b90052180c0ed834d04c1067e824838d0c4102ce013865d04d2177405984970a62067c43a83050bf2191c20c83430afe41320cfc269004e067c0fd858725e9067e13485dd004e19740598531092e17e420c8175251d04be0e8820705d102ce01381b5004e09a42ee802f01b60e340f4853d025e0ac443a8309060a38f40ed86530c9a0b840cd8e6f01c208b42fc82e9087e112c0cf83310e0a03148d483e50c92434c059849f0a3228045098a151c9227c2158c02704d20ac406d838d020e07a42ee87cd01d6045418181db03a208b4017812f069a1b0432485871de60dc44df434d8b0e1afa158c02704d207a432680e10562110c328865306990ba66998c4713ba18b499490b2856309a43288653022a17740f483db0b7909a60f4815901b600541c6862e83a334cc62390b3078e0742130c80d102620243b98802845f0db41b88c6a83d307a418281150f9a0c0c3dc87e10c22036c1c685d7048208b45cc85111de600541c690490d7e266a0f4c653004e14f406d85d10bae06d40f480e5002e02e405d9297228e0f8423c930f002a00fe30b803e83d3175c17780db071a04bc0f483ab0b92170c9958b990a223bcc1c6801520923134628931918a907a6177812f0056175c2e886510c8e036c1c6802703d221d41848241045a432400a9153045e09846b38b990a223bcc2cb42618cba17e4298422f90ea0bbc00e864d004e14f432e91a91c7a08bc76c41e98bae174406d811501d60e342888b990462122c8aa403f81220e344a288451172253c4a690490bd1009e01380e501b616942a180bb08ed009e0f480db071a19741588543004e0eb41de402783d20ac42a18031007e036c0138261002a09a42ed85df046217541c6865d2656108c174846d078e3ed437d446d9c0237ec3028e0885d345ec89983c705d10ac601881e9007e036c013826104d2176c2ef82310baa0e3432e82b1075a14141dec0070df50d7666b8ce4856300541c6932b08461b648bd912d15ea24e43028632807f175401f426981b6177c39d41ed8b1616e43e285a283d3009c23f8031056207b413480db071a07a48ac42e99c020ba464d43138a46213442c426981b611fc00a90490bba00c415881ed04d10ac60fd8d6e84d3311c4ee8a65156a09a431941ed88fe174406d8027002a0e342eb8231209207b423783ab0eb24cac3d9850b25aa108c31a9179078e38020f6c0db08fe00542eb9049071a07b41d6800709a507b62eb8599003a00ac018932b03da0ef424c84a683db175c20c84a683d32ad431985fd12710746699862d0722137c251419f8ca60c4a001c1e9000607b2084cd5906d23382013c0db071a04242378007004e150c2d280e507564cac1ae80db002a0ed41c681590bae067a013c10908de036c1c6846d01ca00a40488017004e2ba415885a50d2e14dc428801503a2175c4a2891911da211445c8c9f111116969498f3e807f07ec781803e88db04242d2846d0bae0cc22d2c10907564cac1da846f01b60e3400a819fa092067c253450f8b861782237c09307660392084c0db071a1ccc237800706ba1cd406d838d08de001c39985431e12005482484430a1e1f8408486530ca23ce41de80e48a1f4cac287867088df1ccc31180db0126039400a8419005e05648a985a50bae036c1c6904908de3c222d2c543087e449c71e446f8c9a094c1208302833f14dc826839908de067a251cc471a66277431684830b16169425141d181ca074405c861886ef331c6a18377187d1cee00a90488e6b175c0ac462d8c5a34aa399c62308fd18b696b837f20f23172291ce07104e380a28ec5230a3914a670285ff1c11129e28587b30ac613ec8c2448b988e4124699848b078e129c3b885570a521f7433e862d0b411be636c86f91be9122e82484f31a65093e8bc913109161b6412786f987860f1c6e546d9878a0f1c6dd46c192c225944af877312d118860ac86208d7f30f48aa4671804a4552324c999132e26543b9899c8c6b460c89885e3230d14c634685308c5f4124310ce6d22b1184e4e48369136916f636b85bc8c231b64097460ba06a0ff48be460385be49c22decf7f077916ee91e8e408b5b063c86e45979fee266a2c2c5630b0915ee2b1857a8b2717f4634458f9eae0fca2c2c4fb22e115ee15091708a4720dc72385471c59147641b8e5889f7384c72e8e510a8e38ca26ed1af0501108e572836d199d0f9684190b0868f172412543459e1a) (q (ReplayFast.packedGroup 6 0x3b607781b70b3e17547b288e1036646fc544867b0a2a00941ed80ed033e0dfc37e8477050e02e214fcc11147a30820cfc67d0fba157c3ed852b0faa183c3ce859f033e0a7c174836b15f903be0d981b70566167c544867b004a1ae410087d501da38e42ea80ee81db19842cf80ed190a24da077c79d1cfe2e9c30280ee85670acc1a54377987e13e45ff437189f220fc35c43678d721f6c35e8ed714f5099e35c87d50f3a0dcc296858d17b62a6433085ff04cd06961e381a486bb1bc4905434f87921292099c13306e63d221a6d1c716950d2e5cf8b7507b22d921a4c3c51ae50d162c58f22866b279c4fa83c313a904be4f0812e840743bc101410b8a66042a13cc49304f10c260018a98860f2d543d94303845a489a180c66b1499017e1af805f14d10bfe1fe8fc485df0dac64842718f3a09c2159c37305650ba674482e789f215c41e28ffb0a961534214841508050ace56f8aab07b22aea138c3c904e10ac61e483c51af50aa61e485a680e317442ed8071000622fc0018071104a171433f87db0d7a01c40018ed7166909fe1b48b2c84a70dac63f422f845e13ac27389de845f238c507407180e206cc1b341fb9c3e138c27c8d8883c7150400c81131c7901c603882d70ba2078a079c2530a5901c62e8807103c617d41418289067606cc0cd80f283c7176c00186830fb61af407ec2a9040903ce959824a813b078c27f8d5e80e3000c0798071002a176c117809d233a2b2407e836b17a206867788ed681fb03f40fd409d8bb6027207ed20f160901c6079800304fe176c11780fd159217440d0836b00e22f2213fc0150cb214f42ed82b1045e17d434c90f904fd0ac6079800301fa0802117c0f3022b000c10040f38006199c11782b10bea005415980f30bb619fc3ea860f0ba2317c407839f049a025409f83bf022a0b9c48e843116c20dac64542e78a5a10c41b58c8c822b199c33f87d3234a0454173836b176a210c71c42e799aa32dc6618ce30c0a3c5208ac52d06d6336a079c2b3002a0ac42fa822f0cce000c2e88c5f0bb6203c12680950cfe1f543d680f3022a0e142c482e7123a490c2f582e90816391a173c52d10e20dac36e8c97090a32d208ac5d1077e1f5415c860f05de0452079c6670cfe1f542e880031bd60b9c1b580f30a590bbe48e843105d31f6c35e8ed71b9d04564388431022a36e2173cce3196e40f466142b381fa0ac633380030bb61744102867f0fb61af4154c2a906d60dcc54d92bd14f10aa629692bd14950a560018a3884ff001c159826985ae029a130c37314f1094e1b98212849f0db458d423180060812117c1b7002904fe2a08385027e46da10ec36b14e1084e1b58a7881e72dc45c78b25175212140794207947e0db458a42039f32291a0fdc765161e19f448b8ed683432c3457e8b090a5a0684581409d85ae17442fa86590f2a14c487c8159013907b698b8d8509d6276a0ecd26d0e39075631690b307d22772004c1bf0dce00220e1c8370c020a820d2c4f30551067e60a87d1180d01c65e18bbd00e2067c5e541a18b2217f420585e48287050c5f540ed81da325a0cfc40b0d55050e27e84e3134d04ce7e9811789fa138c4ac411585523712081c3cb0af100fe2a1930e804f150c24c8419209a416c3a24003807e009c17586e315e61ce40818115007e009c95c8002822b19dc116908e82230fa40f640778df21f1a001c0db026601dc95c800280ef01dc54a8002805700ac1f0914a8213240c0d283f2820319ec086925880ef000c01f9201020201dc06d900682031b8c001407780060bac01f86e300ee19e41118e9d0652068408b407780060bac01f830303b6036c436879d13a620e449c4071a0ee2f1201fc335000700fc2ed8002807f009c1a580db0e76000c01f80db071a009c03b85f100e101de06d802706960402038c077042500fe00180270696036c00a904900e204cc89a824d007e0da45e78ccf19ca19b440085d506b900fe06d8027069600541a4861320922f9c6ae8c6b1a820b9c38f8d28806b0ddc94f92ac8007009c1a580db002a042406d8027069600fc06d838d006a080c013834b002a41240888e6d02b243f42cf82f7020209940018245046e1c1c8a2911b24d60a3c3fc866d0d8504462e880348203005409940d793da27fc1ec8a2080e335541b48cdc807f005467283691ab900d6013834b0bc2009c1248035007e19740fd80d7060e191c326865302020f6c013819f1ede036c1a5801520920bbc32882310a7a3ce412282370222027c03885cd0bf604547358e771cea375c2c691c6822b3f8434f87ef0d7a18740844111820214f426e8e3d0afe031c2aa90aa81af00fc0fd8035004e045443c83da807f00d40cf802706920d2c06d8245047e00fc183864d0cba081c8e4403f8cba0bfc08a84bb075e0eb489785bf0a222e6400a838d25aa412431a90a715dd00d606d8027006a00540fd826501ae16bc1a582f7048a08dc8b1838d0462412437c903121ee445c8a085cb037e0a3c0a14035833e14f401a8f3901b6005406b802706920d2c32e8245047e08dc183838d04624124329864d0c8e07540e181d9007e42542c385af017243ec8a191192262170c1d98635052900fe29e8f39043a358406380c5082e093a01ac02701b600541a580d7069208dc01a838d007e41248cf851104a6) (ReplayFast.packedGroup 6 0x82e33f86b90cc636a20fbc20b03ee00ca090c0d30241087e14787f884371034920420fa05240b428c900c837706ec18d8e2883bb0734001820e83a713640e7c54d1d91015602a88ab0f11071e09e871c83770c6c2dd419d886a40520b2d311218504267bb9075027a04e480241059b460ac46b540bda0a211f2050cff7032a04b400c802f01ce0bc41f0407d8cee0d0a015c06f0056487c87483268057028433d85131e7608e4119913b045a3ea411185e100de01f42f882890e3600aa03ec0a10cf6144c79d8239205608b4878803b046644ec06782230bc2186c10f806f020a02f49778901067e071c03e86cb0e5631b40e99128820b00ac89d40bd8a8209e47c281ba8143028403780bd05b217c408285df0a260bb416c913b0be209942c2861b0446088410f902b019e00ac29b88e107961264084915505220b1c39486a702ca4bbc8af81c7007a01f20b2c21f15aa421498e40bd8142177c0378e148143028405e847e820b08ac94540bd846608b48b1402ba43e00ac0c281ba814328e4037c1b70002176c23f86590ac9018616b81ff22c5013e29b858e809b1914082402ba17240ac1858ff7211209ec0698acc800306dc000400ba21a115c889400180020cec28982ed001600ac2f085af0cf2088c0b1833b22220e241ca830b073a44ec147821b15a21ca4026819b009e1aba026d11122760a3c815824b019e0b0c13287a70da243aa015c38b07120cec1ca82dd22760324015902b0336013c83390f1175e1ab491d828d225100ae227913b0c363ea41ca80cf005644a491d8265130217c494682cd07b61b6c22e872722be419c8b68e4b0ecd00ae067806306160224094828d0596444439387250ada392c30390b9012e061c833817721b5002e19d800b1d521782005c33b005500060db833b0cee177c2eb865701420e2c000832902b2002c026836308fd013619d92150a1a150401381cf0179009e8df807300990006050838b07124854286833b0cee058c2ef85d70cae0c7c2b68239045a08cc2a080c902b207c400083630502077404f8f8e800307c40ac844f0e7a150496c900906ea0e5401385f90ac6000432a859d1b4e48143a783b1033a05ec0b2806104d60a8403784a115ae0afc31b88192442413a030d02d227a033c030825081430cec0504251a27a44ac12890f287cb199461a43dfa666142a1ebc68d0a6a2a021e7d16300e10dde1bb8835164d0ebe2a683ae827f0f5409f42558bea07fc62f92b304a90f2e3828509067e0ed41c343bd8cee146a1d7c66b1dbe3bd4756409b813601c20f1c54d0ae21dd442f41cf8cee073c0b1820f0da2078a1cfc6011ccd0e4e4f992b10bc902ce059847e804f15043c480270bf10e160f087f486ef0da41b58b3e86e320e4300884686cf0a3c2474363a4b609a42fb88da8017002c902812c814306a496290551ec1000624a84a909560002037c51d15b20a82013c49103521f3c013858f079e01ba000c001014238f21a5c503242902f605e824a822307840884349941e277c4ff8243145d0ca633b8657020b193c32990a2804f22cc24887cf020a009c0194303878e2d6217fc66f1d221f1475642f3878a153c744427984f241bc1eb811307050bc637f83df06f10ad615a8a5106da2c9a15ac37314f901b603692bc856715346ec42ab89da19a41f4854d240d0a7e18c872f089901b625f806c84cf167c6b183c90691095e2a18182849f088c74e4201908614b20fdc09f03c507c615592b30651079e123824122c500ae1118679124e0bcc9504017802e00aa0eec17b06050246048923682c700b4178821f211d04ce5498c2c81df0054053c003014e03bc09981dd036e058a0eec0a305b62ebc767926101e5058e0ee87d503e20efc3ce8e8d014e150c077865b026617dc05181e70306058c12b869883cf03ac0f341f1814e230409941e78bee028c29688e505f904ce07780a70cf606dc0d981330bde3b3c8da87cf1e3646fc0d6839b000e11749264133836e06cc0ee87d50fa646943ce813303f622ec5ed826706ce08040f381f0840348ac1338fde83f714b41b98adb14f22b14531920d15e105960b285ad212d05960c3818b217503be05381b701de06cc2fb80a3101e076c0ee81650fa9077635c86830cfe199c1bb41658f3a2f6c29682fd06d620bc64b40f3847e4b22077c1b7036603cc077816511760814133836703ce08020b2c1b7036603bc05385430cf617bc0b2839b0a2a3eac8c54165814e06dc0d980f303520d8c2a1867b0b3e175454485151eca19f43ea879d1d1a188c75482dd0bde11cc545823704920ad416092d50d32059475583fd1fa1067e2ff88ba81df19ec278837303ba13dc27e8b6881db093c52240d785fe3f42053c1b7014e07ec34187dd0abe15e40db80a70c4a1a0c3ee855f0af22e7a053c0a70b3e0dc454440a7814e06dc06b887d0342241206bc1b7014e1ae43ed86bd173602e676b852c814f02e416e80d725ba26047bf80a7000d035e45d859f036e2a2406b82010baa38e41b5852d06da390a06bc6b90fba157c3ed852b0faa183c3ce80d706e629e47fd8a6a81af2c741748b14814f029c14385d5213502e60db81b30cf61454012859f07b603bc54480ed01ae0a7c47081b3237e0b042f88f850dfa11dc0e38287047e08dc05c880f09121b6c18881311e21))))) (q (q (q (ReplayFast.packedGroup 6 0x3e42c3847f210e05ac889818f012e21aa02bd09f084a002c887910d08a2010c83d80f91ea63d540bb817f219e061c02b9107014a405c01c80cf00f644442c3826880f70ffc263807b001e1b12052c17f04b209a202bc17f00ae09f431491c908fd026622f809923921bf204cc4492586029204bc62b0c46026204ac8e70ac5016e235857d08ee11f41f887050ac614d45c6800d8ba6142a005c00d0016414c22e84392595002e04a805b001a010c00c800b063238fa005c043001a016c04a907b0016006480b910b008e03e4091842502f500662c391d902ba0062005c085001a010c83d80f900ba427c06983a32226063c84c828b0632443400584cd10d6032c06690170127091c88340798042133437a87550e1d01760718f5c80b707dc006c04300b6414c02e804b00f20034885843b0391003603c83b308ca024c86780972226062c021907b01aa016c829911101f21b7c372800d02d2145c054840680f3025c8899111221a0174021907b0126433c06a80f90232059a02ec0972226024c867805b20a644442028f531eaa405c02e80cf220e117421c8079221a05fc09b862924e5025e04b805b20a602a621f843d057d025e7b5910b0a4a119c021907b0126433c06a805b20a6444407c8f531eaa1b7c372800d02fe107c1fc83bb0a2e05a405481870312104c84f9109202e1c2c095409380b605dc829405ba222024c021907b01f2025c80b80cb063244341ff8e73028a433c14b805b02aa442a0a2c097080a051488985272385025e18c8043012e059e0b3910a812f443488881d7213e131c021907b01a603e40ce809722263aec8e784590c4644520ebc19502920b0a0cecd7d23ce2ec20a2d0170196017203ccf530872472c1d9846524f611dc77d853080bb443c22e805d08ee3d4c7aa819c80bb4444021907b202e00e407c80790d8a497402e910b1762051202ecb6f202e017487280f90c3618ac23a8623220e4454067829324aa1b2c39592c7058e414c13281d680bb16ac02e804303d20f6c91986f10a723fa42c383f483d33d4c7aa81e884b7032c78c41c9875a07248e54257a02e439407c8ff3220d07de22e84332595016e021907b01aa1b14363800d1c96016c0b4417b808641ec86790170196442c14b911108ba4b2a02dc18b0312444c88484671d0a0f7402d416b8dfa421c8eb4167875a014412d41558a2e46f20a2c319221904de021907b01aa115c07c84c30ab6145c8de910b02332ec404bc74d0dbd010e021813680b7440c04b91068087010c885805b02ea433c08c80f9030e16042c391132222372437692652462145c28c91bd221d026688a8293220d010e02180cb02d5010e02191110b0e016a021c119028a131c8868175219e016c0db804301f205ec04c86cf001a059c0da80030c29051602d804302aa1d4436a8145013244340bdc425084e32bc887415581f2479406c8175219d05165d885812225048e73980cb0e41030630d862b0c46441c88a8293258d003e92e86eb07d6003c091405b8182055406091110f66060c889911100b6442c0a88145202e427c20084c50459016e02d910d02f644440fb9113098608b41ff816a83ef05ec06091110f66060e2ef91cc82f703040aac1550a19016e060805b0d6a176c8e2416b82a2405a08cc145213d03060608119221605ac37e9087222642ac0bd92d11c7e09aa0bdd113221a44441fd84c3045905ae0608dec827703e42b18a032225046606084b504d903067aa80c10232443415e813a827b09cc0ec413b9ea63d5498086450ca6102208cc0c11eaa0af408c413987fe131c0b58e728233444407c910b0f06470c0ba81452226433c84f84c51ce22ec2060c425093603e47aa92d10966405c885803d0232443471f80c1097a1b34739813782f6414a08cc45f023103e609c901701f204ea08ccecf08f903e62c381351ea63d5407c817502fa433c08c910b0df604f48298139202e00dc06591cd08fa444c22e81f68233000c2c384b323e204648e985f30ddd03e62c38139202e3d4c7aa907b026e427c48a818301f204e480b907b026e427c0ca81351eaa02ec001806f0261060e09c901720f604dc84f813d026a161c16585df030611fc0718256827304f409a807302724b442c391d9003300640c182cba5ca14520c1c5870bbe473423e8f0b08fe11742a18183235242ac2864139a22204d435491bf20f6006409c92a1213d0b0e8df8019025904f609e844902fe0afe7a98f550d3104f609e817f04db3d4c7aa82698df611fa09ec17b20f604d42c39111027a066c80b413ba22204ec09e814520f507de136910e83cf16341c9413f8bae177c92d815904d103fe0018b6a80c307fc038403f89b63bda017c5dd007e079c017403f83fe21e2017c02f036a176c4188061026a028c132803f027e06b41ef87b3095d00fe05185430b5607dc07f803e80c30f442ca930c805f028c2a1806100060afc017801d07a24c0c3ac858707723ad471e42bf80c2028c2fa865908e247249338fdc80c3176c03080bc856322b490b42a186761e2a146d04901de311a140c5ab07b505960b290c084f713a490e426d874e109c47b826d0131044e0898fe884a70dd492d425184a6000c5a9422d845a094213cc2d703fe0f3a128c003168d08b61b58c7284572bec0f08a5884472d5c110c36b1905) (ReplayFast.packedGroup 6 0xc00c81a1111d03e608b8eee81ef152c4ad836d135100e64d0803880e34c2c03840f18a9a16c2074c553247d039e34682b081c70f0c7ba40d980462eca06ac1bf09a9034e24287df1311032e06085dd0ad20bdc4848279127503060608cf101b62042060c003125902a61b5808c811f02645ce882d00aa2e6c2ed8b950baa023a04cc0550bbe2e6a02ac52d173e17fc04c8b950b1a01541a68b5e80ab080c5cf809900aa2e5204cc5d1172e20b41018c5f0bba093448e8b9c812f07ec7f440938486004a047cb9716e61f6c35e8eb703b619ec0478203014603c45d78b9a811f2d7c5ce8b9f0cc23e74027408d811e331404680030126318413c8202811f1774046c003163a02344d5836f257502360018b1d011e02a40018b1d115e000c65e8099198a025c19d808d11461e2c0cb8389151502a604c8cc518ee13fc0018cbd011a2c74661868306e61f6c53985f7198e21ec6604099811a000c58e8cbd0bbe330c8778cc100aa331a046ccc70132331465e8c7719120f142ef8cc312560232052c0f52625026665e8c7719120f146638661126e330204bcb1d014e023a049c00306de2c72047c36f18c102362eb8cbe80ff17fc0e7407986d600e202ec3730071016e1b589ae8073000c00cc05d0072261c00c898300b625ec4bb8f5103c5016e02e897100b600644c189870a0601e44be85d712fe01fc322877b12ee0efc993407f80ba016c2819209254901ee3008345097e187203cc05b00ba00644c18079130d01764c28971003201744c1405b8032260c03d805b130901ee4bb897512e240442ee897d078e01ec7eb87a280f725c42ee897d12ea3a4429640198bb625f400c85df130901e628180790b9e25fa03cc9770cd601e4929849120da20ea03cc9770cd6186c41d906d08f212442b040198cf600644bf805b0baa260a021c1a10a5900662968985008625bc4c386050031010e4c389851c4e1f6c35e87d50f5a14b42c686632362076c02186050bce09346c58f251305017602e83e512ed016e02d868300bb1f6c35e861d0a5a17fc4c3405b92e2139c4bb40579bc625d202ac5ff03cd012e1a48a2a808f00bc030402380963c5c0118ba3008e0182025c023174609e410240239702011c5b18023078a0942011c04b1736138c1f387dd0abe1f6c29587d50c1e1e740238b6300462d4c1738bb4809f24dc296404d87a607ca025c1b71049011e5da86b90faa1eb43ce86610a5a011c5d1820d0611011e35c87db0a5e19842968b5317023ab42e88ba8808b17fc796404392a20db44b640398bae25fa00cc01912d900866298c490bfa313a00cc37b0d75004e00182ef16d1003e09a87ae801b1c0c09680e706f1002e007804300420fc41da800d0016444c2c0805b00950036007802107e20ed419880192216004c80b8043080244442c38b7f08fa2104006400b808641ec0099017007203e403f822d0016443c22980450032442c1d380f90d8a16d420785170aa609ac0da89de808b003c01083f1003a0064885800b221e3d4c7aa8425084e0264829402188be003a00cc72f001d004e021801302ba0b4c0cd80188027003c397800f08be004c84f819502921c32009d1112216003c22f8f531eaa09048728013065e414a009c04320f6034c032800b221e0e9c023808b008a004c20d872b0dda0082022c00b221e0e9c213804320f61274023804d079a034c07c81df01f61b9402286e8809b010c83d87470e86011639586eb004335f488980c1239d003e00781d71ea63d5480b80211c7e0edc7aa8f53202e008471f910d07fe44442c3804520a611fc313862b0e7a0a0412b40458b0e05fc22282688043010c83d80390042002c887910d01f249fa010c00f032a00847ae814d00ba039c2c380448043443488884c32226003c0ca80431ea63d5401081b50262013403e879f1731012e8888183060d0116027813a8043003c0ca8744801f443484f804b001e131c888815d03360b4c0218018801f427c00786ed05ca012c021907b01a603e412090e5008a03da007c00b221e443484f800f07521144025804320f6034c034808b01f2049401080d924de0c2c88990cf22120904872804500aa10443af841d03821d4c8814055811e1c240058753186d012e84f910d0016443c021907b01f2405c01c805700aa012c8f0405580ae0154021907b202e00e4007909f01a6002c887910d07521144034808b01f20ffc8888173222a01e4889818f0042108437686f5037a4abc3aa841107de30dc304886b019e032c883905304ee097203ccf531eaa029479591ce80af427c88684cd098e444c88881990afe1d1202ac04320f6405c01c800f213e034c005910f221a114407c910b1c7e01e488991c30a2e3c143af86a700fd003e021907b213e034c005910f221a114407c8f53084a015c885842720a602340078e3f00f2444c230858101d211ec8ed805505a9012e3a8875523ca1b3499790e6801f010c83d80d30016443c22880f9009605dc8ec90cf2222061c1fd84c70dbe003c3724057a13e1094886805720a601ec80b80a52226063c04b80cd012502962c09086812f01ec80b82d32222131c021907b01a6002c887845100d2022c07c90e710d6356c1238097220e11e439f8463222901ee005910f01f201ec09c911080f7032c021907b01a6002c88784510116)) (q (ReplayFast.packedGroup 6 0xb8c071858b00420d0c32f836b24923be43cd91a50e62032c1ba831501d2177c67140e986ea00841a1865f0d42132c2ef8ca88197008417b85df0f1648aa010c61b004206dc1a1864305a101b6221847e804301b490a80cb185e186c07183430c8a175c9a083e90042138426d8c3f0ef63082010d167129200848b940cb8bba038c036921501962b641ba878b1f7d032e90a80e300da032c07480f9036e2fca07cc0e30a9a48fa065c0cb184a03ec0db8c3881d3038c1f4860100da0d0c32f921515b24c9c0888dd906ea0f1c2a9878b14be1e0c52d406d81c601b42ee834301d2197c07c80fb021a0dcc56c88f51581043603680e901c60d0c32f86450bba03e407d861b05ee046c758810c81f30b8c060822d0b160acc2a68f730fd61fc43e5855f098215ca036c2210bba03a430d82f701c60d0c32285d7027201b407c41398ade038c1a186451c52046c086812ba60211fa08dc4ed025503e61f484e10ade1b5c23f9189260204dc1e38e6681d306dc05440e38bba0d0c0db80f901c6190c2eb837301d238b47318e5915da36a427085790f223a0c6fe93070f0615dc2b1851d231903a607181b70152038c2eb921506d6046c3c5837501d22fdc11682e303661c7c01c40e981d2329207cc0f90237038c2eb8a9a81f30d0c32181b70bbe11fc2208a8081d34aac2a684e10f69038e0db80030bae03a490a8b091756038c5b680990a9a0d4c07c801881d3175c07440e38bae038c074c00316f9038e00192150bae2eac5848483009606dc04c854d10361dac3bb81b324060062025c3430c8e175c0758305009603a409c80e317562db42ef81b7013208040e940e3821e012c1a186430bae195c071928d1535038e09c804b0bae038c6db80f513d1038e09c804b0bae06dc07480e3027627dc5178a1b09b2153408d413b81ea37f4009854d09ca046e380917081c717643d783db01c603d46f8826722bd038e4fb8a2f1436038c4eb410f821e0d0a074c04b068603ac32285d701d21e7c6ee40e98686191c07583050bae012c5be80f50366281a025c5df01d2012c1a1864701d60c14322879f021b2d9c6f285dd1bc2376c56c83750f160e1455640e980960d0c32380eb060a177c2ee810d02362d5c5a282510fb203a45a4411b8686191c18286450bae0fa408d8e6f0fb20de404c85631192159c270919282372dd45b8807b16d504362ee85df009603ac1a18645036e043437f8013023604de09b8e0700da380a09bc0fb075e37fa08dcd7b04a2030417d8370821b06dc2ef847e8203139408d404b8936043407a81010bae17740d9804a821b04041a1864701d60c145c285dd16ae090c5d2410b878e4c9a080c1b70686191c0758305020204342ef85dd170208b40858b7a821b040407a85df0bba08b40d98a051416042e1e3892a8203040408580f50366126c01c85df0bba287419c82aa8217042c1a1864701d60c1490a809909b215340868019023e046e0d19170821b153426c848302160d0c075865f021a134431d87930ae5043608d81611daa0c4411c911082030d0c32380eb060a04340808098821b03d40d985dd0072090c07d8a18821704ec09c85df021a48540db810b1826307400980fb17d9042e0db85df036604ec09b810d242a03d44c8810b132504ee09c81370bae485460c80f50366265a09cc0eb0f420d0a09bc5df021a0d0c32380eb060a197c32285d7242a2c245868601026e39bc3ec88c923f904de90a83430c8e03ac1828aff242a175c1a18647060a2c245808afb048604b62ee8b0682570f1c8af410d8686191c0758305242a2c3c322879f0366308c610410b81ea485408081b31331040630081d280e3000c011404d80e206d402640dd8152023a038c04d0366000c10c836f232d0136096804d045e0684080404d825a013413289d11e7614e4038858d01de0c2c26b822f0cc21ae42ff8f270ffa1f543e986bb0f3a1eb40fc8191072e072c921404d80e201343f6822e809b01344e880711e7614e426b80dd09d6256c822896881bb2b2c33086b90bfe1f543e986bb14de1e741ac81f880e33cec2c6867b13a2135c29c80711fea19fc8d887d50fa61e740fc82f9013b000c06c407180e224dc330822e80e311d409583c5013901364e8812d026e135c64a87d90f060efc08580dd025608bc3308937021a01340384137825a274426b84910f06494c1df812b045e492c086412d8ec604ae01c84eb045904060f685db02010496334835682330dbc047407f89c201fa07dc4e103c503e604784e50ae21e3c8d28bab23d62c8207bcbdb0a59018607b805d135e01842ef89b280c3018404689b701f248fc4db40f98a9a269a030c1b700c103de2eb805d80ba1f6c35e80f7136626dc76b89b081ef176c4d389b5136e198407b808d02864c8a07bc9ad136201743ea879d08ea00e47fd89a280c3000c952405d936e1ae44da405b81f646ec3ce806101de1ae45ed87db03b601742f880f705b60d842a480190baa181402d40f7a3761eb4030879d0cc201741068bdb03b616342d083bf254a3d3407b83d9134a0da44de40f793460da44dd405da3761e740308bdb03b603bc02e895306d600641b0836912a9018607d805d00c2257c32c85ed0f1203dc07c40618232018400192a282470dac4d64119800600641b5802f1359045e447801881f7) (q (ReplayFast.packedGroup 6 0xefc5ed858d0cc21eb4001836b05f21f2c24089091276083408281b71e3505be001816b924214b2080c1690006242402380c08073038c3ed86bd1dae094408081b5007100fe0d9803e82d33204001893082cf000c3ae412d800604b2094c4f3025104b6096836f02dd058661891f2828b000c52a41438aea4c12095c00302562df209dc351001104e607187db0d7a3c9209bc65305c2226c1af412d84fe2c52095c36b194904a627c8012823718f432c8e7a805f00bc1134113805e1c5a088c02f0835043e01792b4821b00bc2464107805e48b2082cc6f04e231c2080c5d50b3e000c10587d50fb61e742978107021a043c746810108ea0412087cd75147a11d46b241018202077c0f087ad0f3a1634746810f08ea099a087c30b0c0a400435d85e7053615443888f7b0b8104365a28a3d08ea2d0a083c20b0fa646943ea87ad0006041c5ab852d169e3b7c70c8545080a42ac11685531691041e080813503c211d497f898105b2238434691bf1efe06b4003833b2449040600181010faa038a080c79d01ee2f6c49040f9833605fc0d686db250e01ea074cd4b179a346a073d2e701bf0f1418140bf8bba284a05bc00311fd02a60018ad28137140c01040999972000c5c8408b810603b2044cb8906d632c2043c00302bd020e1b9821c80f307fc04d405d800623ba01fc003000100ce03c805c805f00cc00180bf005d00ce1b7802f800600bc01f86b9011500be0178033010502161b9852c81071f540018083016d00ce019800306d600fc33d85db01b100ce2ed88b4805f02a401987d5007e029c39b802f110624cc452808701121db2017c0850faa1cdc0178003010e022442588770eda213a017c7d50c1e0dac017408b90ee0dac45e4085810a000c40a836b103902161b980030dc100ce3ea87ad01d21de40198373000614b2019c0a901d203e43ea879d01d200cc041c7ad0ef2039a019c0990106021c045808500b20ccc1b0838103ea076c41c85a307c6162401990d902f24192019c6790cba037c3c3803281f3167c0438085011220741b5881500b20ccc1b0838103ba415c0bc90d081d3000c07480f901cd00be01787a5112903e601f8089123a1c4a074c003016d038e0268682807f00fc07140e780d622c2071c003085a214c05fc369109d02de452836b10cd02a6446836b0006214a04cc08b010a022434682ad01523afc04c8ed0815305dc156403f836e00fa04cc90701cd00fe04c80b7017e000c01084d7010e00fc05480e90ffe00e424385470a3e1e0431d921d01c503a6074808b010e03e48cd8521121503e63c0863b06d6175c1f18899090e151c13d889081d3008426b808b0f32218201fc03f0153218c1b5889e807f0084283803f06d603e201fc0a90f0218ec3b7886110ae216c24385471dc600fc074886681f302a43c0863b0ede225c44c8891090a151c771803f114a03a62e783e28153021c0458769233623c204cc929000602a404c40e38bae0f8a05fc003017d02de00180b7017f21cc1b588b6816f000c2158adc814331741b5800316610076001882a801b000c00e80a1001a029c13288d9040602dc35c87dd0abe1f6c29587d50c1e1e741b9826506da081c1748b12816f003405386b90fa646941b980a104ca236410180b706da2c6c78a852d0fda181459285d5174d02de00680a706e6028446c87e300461fb429640a184ca000c050837304060db4520889d16310286001801d84ca22ea006c0031621002616e83950c3604d42ef85db0012007405f830b036e3aa400687b30a2a3fdc89d902b06420c8c192800b049604a489481cd03e100360db81ad026a01bc28980a1016e00347fb40bf826a177c004801d035a17542ed82dd036e085c7fb851505963b3c4c086f106ba0fb203dc65b00f5007600e865b036e01ee3d980be803b05f40d686fa801301ec11c800b026a066c12085df05ba46fc00e86b301c611d417686230a26419c8789167227600248b940e380f606dc23b407b826a177c120819b175e4a4411c82dd072a031c12f80730d5206dc165807b004a1aba059c0a30165032e969828880f72e1c7588ebd022501461c18051265900861a8802080974b3c318834e8043177c0018021242a012c09680cb004248540258b0f01c62c0403d8afa80970084025810f0031015636b919280970084071804b0bae485402a8b8501d22d5a02ac0cb01f2047c0658021242a04040db8054820304d42a6810081f3038c0108ad906fe2c62074c135023e03e2065c00301d2032c01080e30096175c90a8b0d0032047c12880f987d213a436b90cb046a4242074c003004214b45da80cb01c609441d780d38372023a065c02100062e02010c1b70bbe00841a1804b01c6032c08380e904a237842ee8e25078e162c171865f1c36034c7b883731c224c4c56383d71b8103a601085df04a2032c07c80e301d206e409b801281d3038c01085df04a2041c17193290042177c2ee8e6904a203e407480e2820f032c2ef802101c648546298c2b183a17741288c4505fe312a065c5df01960d0c322877b025503e606583430c8a3ac407c81b70f5d03e60db80210bbe012c1a186450af6473484485370d0d032e2ef80cb0042038c2eb85dd0ace03047128e6907d2041c51380e98372394c1d78e648197008406592150bbe15aa065c3bf06e6) (ReplayFast.packedGroup 6 0x14c01d800f8072196432d83db001e01a201dc03b007201a432d800f801e195c2be850a8077003c00b86950c7e118423a84330129003e00b86950cb2195c32d863f007600e4007804100a601a41df83db086611142128475070e1ecc7e88fdb1da6115c1d481bb09f60034071842f0faa1b3c3ce85b51d1a1042034d26901ad014e00b85d50dad003e007803b002e00e432c86570cb602bc7f1840101921eca007c017007601a4029803d1f02196432d89151f5200e420083ff1f3e3e841ed86b7084a11d409f8f37001e04f2029c6590cae196c01c80cd00f611d42c383db00a63ea2066c1b9029a498c7d440c988ea0f6c7e340698076005c32b865b00d21ecc00b803b00d2195c32d850b1f5101a632b865b00d203240dc91a28193196432d847507b600e431c86410cae3e7c1fe80771f420c74196801480d3196432d847507b600e4029c4011f3d00ee75780531d02010475584c500c627bc01d8e7c80a7195c32d805300c6144475540638cae196c5cc405382963a5a024c6570cb63aac0248e968077054c74b40178076043401e86590cae00e402085e10b5e014c7498eab1d0e005c74f83fb1d46117c2e185c91d663a2c93b83170e2239e4957927b08f23a9c21288e91d0a3a3a00bce871d5600f474980390d2a196432b865b0d260f6c2228425002e0a2473c812904e61a9423881e50da606bc56880c924ee0abc74540538cb2195c08680410bc216bc01c806908be034432c8657021a01042f085af00d2117c37b80390076010432c8657021a17842d780690b861724031840100a63d6493b926b0d8a05aa031c45f00c600f47c88fe71ec6033c14980d5062e1c445688ed3255e49ec92f84791fb63f1421288e908aa3de40878185119d01a601c803d0cb2196c088811300d100ee020803a815f195c32d80498b0e477a020c6570cb605a201dc03b009216bc086803d0cb2196c01c811100823aac034cf911fa20ff47e283db088a3b4c7d48317046e3d8a020c039021a00f432c865b02263a4c74d8ea3052201a41fd8e9f07b610cc22284251d4e39e42288041019a09cc0578191239e3aba089c039007a196432b865b0d2610041ff8fc31f160f6c222842505123b3413981d9026a0792088ce871e820ffc7a3403b821a117c01c803b1d0e03467a384010dee3cf201dc0490b92170c22f8113007611e2029c03d1d2610047c3403b807201242d7803d0cb2196c01d8e931f2e3d3c2008eb91f0e49ac22283ab09761b1476081c71dc100ee21280490d2a1a4c14f803d021a0d1c01c927b24be00ec0298f5908023a2a029c5af0c82196c32e8067037e49d4388926b255e12e4362816b1d3e3a6c7598ea7074e1154088841101a2051c27984e7079a27bc0778e7d034e014a0a3c6570cb614a424e84f509b639f40e8818d028e3a020b5c6570cb6100492a8fcb09fe13d42948e00822700f402485c30b9216bc7558f911f763f9c7b18063019e0a4475c83170e222b4476992af24f6497c4a08fdb1f8a10941d38455081e044c08785171fc606148e041298072196c0948cde8093196432b85e0807700ec74f80491d0d043611f816b1f3e3a5c32d86b7021a00e47d083ff02e63ea20b5ce970cae196c01c84011f5205a62c3850a821b196431e86390cae4322081c3fd0071039e32c86570a1d00f60818245007205a420080e7007a043422f932105b247140d7812482d3039c34a869302d20a7c92f82451f3d05a64a380e7848a0434315927d01ce428209fcf9f088a3b12092c657235900f609286570cb6091431591c5007a04d45cc91a2807b195c0da8032807700f401d8f3c824b0434315927d21420a9c0d88748821b043432e8816821b1a4c11d8210820b3eb42668f00820709141238e9681cf1a5431c86410c7e065c0cc819503260cac7d683f30356039a080cce519c217fc66e40e78cb2195c27d80ef0375030606086050bfa39a2070ce5f0b263982060c39f1cc902b61468f9a80df000c0374039821a00e400187c3169d00e601c85df007203042d780ad02b205c407380e111b611fa073c3411f6502b607385af020a05640b88103020202b2081c0c10072236c01c80c101c2041423f4101807204fc85940c181820404001875a8203248c060c6970d1e00e40808125250e17d42fb80c11b5e040c2eb8da48207094401c802109ae18044958ee51aea040c2818d96824b040406d852d02023faa086c5d7007104060808251020b177c01c41018202186c01c802109ae036c2eb810501822d5c0b8858d06e62aa42fb8d6b0206366c281822d197635ea082c5dd0071040601c81010bba0302080c101020a036c01c85d717ee2d3c336837306ae094c55041058b1a167c2ff861b0202036c01c85af0cd20564092837506a2496c3fa8673074217e4115879d0f5a0adc1238233084a3a347268f950c3e40bc005804903821f043de8063061a1a2c34891a50eae043434e84c9256d040634b868f0072040494382510bae0a841ba810502d2320c0928c7a82d30404150837500721a3c34b92870bae094406d836b16ae2b645a7410581b605aa080c0db1211039e0018908807300e4001822280730414080816901de038c3ea879d02de3a341df86610fb61af43d68003121208340738ed70072094478d864b13010416080816901c61f543ce816f1d1a)))) (q (q (ReplayFast.packedGroup 6 0x38c3ea81b701ba3a0c01c400f8086003c07187d3234a1f543d6802d00b2016c330804f00e20da4684855d06b64b8a038c3691a0d013e07187d5079209c4001804e80b7016402d83691aad016e02c802d01c61f543ce859f1d1a0da40744059805a010c02c80e30faa1e7402d8bdb2502076c1b0836b16c9016e07187d50f3a01c46ea81db05510166016800f0086038c3ea879d00b601c40ed836b01ee0aa41c080eb001a07d402c82eb01c61f543ce81db0b46162415c8dd111d604e46e68679010e00ac92b81b71b8d01c61b0806a80b7010c07187d50f3a3a4401c40438006003c07187db0d7a326402180b916e9010e07187db0d7a003c0018c9906d6327476b8c96801f010c07187d5057200e4007802b034a0072007c00f0019010e01c800d01c61f5401680030086076c50b80df06d63212021c2db0be20a2419d81b3036e03e2016c043005a466407187d50f5a1634006879d041100b607187d5057200e4410802d00861e74006808501d607ac1b58c9700b601c4459408581c61f5433280430f5a1e7400682fd06d6083402d402d80860dac00680e30faa010c042853f0bee028c04a874f1c7a3ccc01683bf059e076c50b4095814614fc3ce85f701d60bf40ed82cf00623ccc1df8e8d00b5021607187d5057200e401581a50f5a1e740068c97193a19841064071877e285a02dc1db22c60b5c56140438006038c3ea879d01ee076c3d6852d001a16341878e8c801b00340218003042614b2021c003010a003614a80a701c61f543ce8bdb03b60d840218067001a01c45294043852a029c07187d50f3a2f6c0ed836100860cec0048067001a06cc02d895c80cf06dc14a404380ce010c001922a8087019c021809514f1010e03380e30fb61af430e80430bfe01c204ac36b008501c61b58a7e8087000c033804314a5019e1b9806700e2000c0cf852c80e30dcc038406786e619ec04e858301c5014e258802a800f06cc029868f05ae0a2404f91bf00a61a3c16b828325660a248b18265054606b414c8067051e1a341ca839b02ee001c13a841f1f061edc489809480a709040d6868d0736001c83982d7000e1a3434781b701960a140b68907018e43fc20f80f300a5025622781068127136c01c400f8be2003a045c53b00c502268b0915d0a324352007c00f0f11021e00791f48107003c17a407b801e4a32034c00f0db5018e0078698807b003c32a403b8006037200ac03b008e00540d98039000600f4031852d003213fc02288ba80c700f400181150cce0dac33f83730fb61af445d8ed714f100f601e823080bb14d4015403d8bb600ee0778167007606dc05381b312d600f41b5808d0cc247e42a68ca2807b029c3fd403b814e036c01c8b07174a199c01d8ba3007a19f43ed86bd017100ee06d80a70f5600e406d80a700ba023c01e803b17490176007803901b6029c5d286b90fa61ddc01e85f1160e06e4298801900562e845bd403d89fe13e406980188077003c2f8903d0f1200ae0158069010d00ae0db803d0056109406d803b027611fa01ec1b3140200ac0db8a11007600e42eb8a1505e602fa015c1b7005600ec48f8020805700ec1a98541007a17742eb83510bbe020c540803b06a6017403d80a902b2017406d80ed005648fc567836d196500ae02e802b00760d4c10b8d4f106e17f43fa90bd03c2018a041c64b0f9e01742b18159237e0b140e182c880f738d40158cb11866284c3588e0a807b00ec1a9802b180a321c6e189e51b7a1ac402e402b8076000c2eb802b17160dac659402b8076177c0018e4f007a000c02e802b16ee2b641b9837505422af2015c05d007a00ec2ee85d7067a000c01c83e901f601ec1a58353121a00ac36b8fa280f700f401c80fb00f606dc049407b807600f42ee81b71c6900f601d803900d201ec69885df1a6a3474041801d0bba00f4697408380d2347401d83410bbe34d403d8d3100720ef469680fb00b901ee2eb803a80d30dbc05b406394be256c08f8abc8077000c03188ff007623e2031c0030076057a029c543016500ee0018053011206dc04c80530006018c041803a80c7026407187dd0abe1f6c29587d50c1e1e74001805d05ae018c047807b03b6458c034407b8006026407187d50f3a03da034c06916b9018e0318099014e038c3ea879d00a601ec0ed836b17b64a1401f407b85ae026407187dd0abe1f6c29587d50c1e1e7402e916306d60234643806985d200e2031c00310ca0dac4504053813209e4001808a80930f1401c4041878e00e201ec10b00b900ee522800d1711005e0018ba4801f00ec01c8049002e003c01e86590cb63ec47c0829300a63e841fd8f9f008209041ed861b1e6e109494a813e80a7003c00b8fb100a6012432c86410cae196c22f86d706321ecc7d282630372178c7b681491fca093c056405380c60122020c017008101260078249024a003c124815d1f51010600786390cae08e408d4017802e00ee124800e802f005c231886e802f118c0078623007a3e0432c8657007211e412080e70bc23cdc7d082390b5e002c18b92771d8a04fc38c819b24f60e941fd87551f4a3ea4228857d029e04141f7400f80a600ec020801708ea003a01dd2630075010601d8039002e196432b865b00823a7c3d98475009a1be2020c03b002e196432b865b07b611d43d9403b8092) (ReplayFast.packedGroup 6 0x1448af92ef07b601cc03d80d1016101460008011001a00cc82091cf08c611c41ed9058802b06d40008287002200cc00a80592082473c231845f22d245ac34d9150802b00040088287001a00fc8aa4011816e00440008009050e014406e801480a300042a080bb001a0544123824100a20e0c37891630d924c6a008c0710012013c0008033239e118c008830b050e001c001916922d6454485a869b098a32b2008c00108c600cc8e780710012013c8b4916b016e0a1c0039151216a1a6c00840718012013c8b3405580aa146487040078a820392000c001006606d423e4001806611f423c91ed01121914321800106ca110c0454001810200cc23e8001042e473c0048331001a01bc0d580710482066c03982470472024c00380ab02ca09bc0a080a080e301bc0068009000601c497780c281270004037800d001201cc0038165025616dc0054081806611f4044864308f24b0c04540719fee032c00a403180e22ca404c401381260124009401b801a4a64018801b01be02b4057833f00de001c040802281bf00c4004833f011200b403782490012003494c80c3800e008a01fc0c30082033a003c007007d037600381d4817b001c4144057800e015a03ec0070179000603e8000806b001c01a40db800e18b206cc0070eb9035e003882481ab001c51c40d3800e202a068c00705bd033e0038c46819b001c4ee40cb800e0e42064c007117d030e0038d328183001c39140bf800e240a05cc00720a102de74a800081671a1400040af8cee0002056c675000102a60038d3a8143001c05040a7800e3422051c0071a91027e0038d38813b001c4e5409b800e2ce204cc0071681025e0038d44812b001c5f04091800e262a047c00717bd0236344800081130d0c0004087800e2a3a042c0071a9501fe0038d5080f3141c00040778a06000203ac355000101c6003911d208d01be003838c80cf001c099400f801e0104189405f8472002a02ec0031c6d013e2a085670fad00b61a08000803b001c00e402b80820582013c04103010086334866b0255001e0d98006801b177400040078002001c97d8020800f000401085410a0e001c01391bf0352431c96040078002008434485df005a1cf42eb802b0a82026c8e68007009e017436b847f08fa112403d8437018e0a1c12f83a1046608ec02f8175001a022202ec001013620c2027c00100421a242ef802d0a0e026c418806e800f000404d802b000e013a016c0010056150401085070c9601d41af402b80021504010850700561bbc3448073035900ae000809b0c4e01b2014c05d0055008e01180292066019c8be402980b2040c81a4023a2f240c401c9176802b408c8aa803900ce45442b3914e801b083c08180768013175c000c009036e0002003c00d005205d4029802b00f2252a000c007000600541b5808d005a008c0008070800f000c00340798186486203bd16921ae14648b240758d5206b200bc017066901c602481ce80d7003401483f480730ffc01c406980ea00e2033c401007101861e0803880b713d401c405987f600e2026c4e90071012e1f480388093138401c404589da00e2021c51707ed00ae1cc802a805314cc01540258d1a00aa00bc59f025d005600a802501b1005600b8045036e023c00a803900fe00a201fc0390c5a075469982bb188d00ce2ef8003004b0114003c007008500260018044800f06dc02585db0be206cc0198515004a001c03d803f07b601a416d914901b6002401c839504ca2ebc835823d045240ec88f807506cd011e1be830080030004080404580020dda021c001056900fe0008076807b0004280402d800232aa014c0011705008e0008ce4802f00045db401580023374001806a801f0304070400d892200aa000c00d008e000414a400d807a0006006800f00020512007c0e30fb61af400085db0ba2000c07e4001802a06cc0078003001a013400b81fd0002229c1b5886880030cec00180011f5647640d6401786760b5c001809100021a3c321864d0506058c0f8400f8676003c03c8254801f003c023803d036e005c0068023131a038c3ee855f0af2023200bc36b002d008e0078047002e0dbc1b5800d0366318a007c0e3002e0dac001800f00521f6c35e80230bb63b5c1024029800622ea011c017001a29d200bc0030046005c02388ba8047005c02380031482008c00b804700cd008e00180290046023c27780450a59005e001800d01fe005c016808f113a2dea01ec00d02cd00b6014800d002e000c011800d0a5a17fc79386bb036e0e5c59b40298006003401485db036e1d72014c0290366000c00c800906760052014c003011e00342ed80ff002e13bc90987dd0abe03c44a1400f84c214b2006c00d0b3e00a4077803f0072038c3ea879d0006003c7fd8b348053003c0ed80e30faa1e7402485a6801f003c016800d0b3e016405380e30faa1e74396854111b2001c014803f03b6169c5ed859b01ee0efc4758679026e00f201fc2d7000e024401f40298052016407187d50f3a003c016800d0926124424a82d70086024404b404383b607bc5ed88ea80530164053800d0b3e00a4021404f916600aa01ec21b0079012e00389808087001c01f400f81de038c3ea879d0572010c007804f009648e41548a3d01d60bec03083371631013e0278059805a04b2027c0430006)) (q (ReplayFast.packedGroup 5 0x460c8c2851921bd00f60c990c6807300f43be86eb008a00e48bf90bf1afa4232022d037200a35f47fc40238012013c0088022805700ac01dc03b00de0112011c1510045011603b80090b02001c02781648003000403940438096013481f403f8006180401980d68003056c000403784920002014c23f000100960a98000803f0234000401182a200441ea83d300520094021801e805300442a085a900c50046000801102a212b40a985410866110c060817500521a8c031402d80aa464200dc2450001004e11b8000802300040a880031dfe007c0598ea5016e020a007c06b02ea014a005c0750001001601680018022002400d800b001a001401981350dae11fc0008013008e003a009c47f084a00dc12d400fa0c2040c83140018002001403c806d096e018a005c033239a002c01981588017002c120800b003640b4817800d0476406c007814d0001002e0098001003604d4185803f048e404c8178233001606fc14e82150e2a47940a68044808f111c2248062808b004c1859003064e0e3c15280bf201900fe0098001003604d4185803f205e44fc8ba90f5029e055c85e908b02421bcc922821f00bd00fe0068001003600fc816901b029a003e0198001003601e409a9003008a003c8124045831e019422d80130616159c1ed9027099a049c6ad873f088a3fb201fc01b02ba0002015c0031c61004e0008013029a085c009c00d00060024015803f0066004c09580d323c60086020892a802700440158033007e00240108003008a0464022800109ae153400981e30096481c26780410ab231143f88f1e8027000426b8013008e3102009c00109ae004a022c00109ae014402280970027010400940458a9a078c0258045014501460548051013d01160209206807f007400080790022006a015c03f06de011400480110002135c0018ba5161e016400c807916ea00ac5c2405980062e1409a804b023e42d405c8330808b00fc0048003125d00fe05080090002135c001803f008a01fc04c8085013a0b8c2c58079003a010423440518002135c015404589ae0254048808f00f200ac00e403f802204d400dc03300f900561b7809c80271f948f940118b0e000605b8009006605640098001050e004400680090066117c0078015007e01648c04015807e003c8c34013802a000414380110066006c0098051239e118c82c805d008a3792028c011002a006c00980510002031c004800d00224a64112800b050e118c22f85b70255014600880150036004c06d401ba2be000414391550012159c06e9166802b00041438011018a031c00680090066000c0448643036a04c400d8225002a) (q (ReplayFast.packedGroup 4 0x294053400b800e00cc0074007802200cc00f85af002600fc00380190002003400583db002e05648c740198036004c00f803700220b0400680210031006e00080070016015a003c007001a004400280f5004e036200cc00500f629d2009c011000a004c00680d8802b0dbc0024013800200740208ef90f46155c773800b00290046019800b000a001c02d800f002a001c02d800d00160084091400f8016045a002c009001e000400880c90016001401980190062016c56c8b708023035406480050062004c00f806f223200a487d81bf0036450c1478037206a002401982650b961c1c93581c5007e05648c3400f91fa026a003c01d0003001403780010ade004400580b9042e02d4003801f001215bc05c8331001e05940a1812a8023002400080db019a19bc003803f002201e4012806b00922352008c009019a001c01f800101b619bc2b780b9017a032c05a84e511aa1fcc029400780060322000c009000200d403b804f01ba033400380db0046054401280110196004c014800d009a010c03480cf21964624880912106220474030802e8047000401a8581001201dc02780dd0a72036c03583830c1a055401e802d009a002c065400180de00ec0158009093614e403b8007009e1604011806b070618340aa803d008a00040848038808b) (ReplayFast.packedGroup 1 0x30012019c003801f006e00441608033000a00041b7837300f6021a000c005000e00cc00686810002002c0038011006600142c58015003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34776 : (runProg 6 (evenMask 217) (s34776,get4 s34776 0) p34776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h78 h80 h84 h93 h100 h104 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s34776 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4022,Z6745,(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R Z4868 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1833,Z5454,Z1833,Z1833⟩,⟨Z2830,(R Z5784 u117 117),Z2830,Z2830⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4331,Z7121,(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1123 u94 94),(R Z5235 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R (R Z5530 u93 93) u100 100),Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z5962,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z470,(R Z4598 u107 107),Z7548,Z470⟩,⟨Z1328,(R Z5318 u107 107),Z1328,Z1328⟩,⟨Z2265,Z5601,Z2265,Z2265⟩,⟨Z3446,(R Z6194 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z696 78),(R Z4795 u117 117),Z7781,(R u78 Z696 78)⟩,⟨Z1574,(R Z5387 u107 107),Z1574,Z1574⟩,⟨(R u104 (R u80 Z2489 80) 104),(R (R Z5674 u100 100) u107 107),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3737,(R Z6494 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4203,Z6835,(R u65 Z25 65)⟩,⟨(R u84 Z948 84),(R Z4888 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1922 u117 117),(R Z5472 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z5802 u107 107),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4392 u93 93),Z7219,(R u78 Z291 78)⟩,⟨(R u71 Z1158 71),(R Z5253 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5552 u93 93) u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6000,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4650,Z7614,Z514⟩,⟨Z1379,(R Z5335 u93 93),Z1379,Z1379⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5619 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3522,(R Z6256 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4814 u93 93) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5404 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5696 u100 100),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R Z6542 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4246,Z6866,(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5198,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u104 Z1961 104),Z5494,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2953 121),(R Z5827 u127 127),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4422 u100 100),Z7261,(R u71 Z329 71)⟩,⟨Z1202,(R Z5279 u107 107),Z1202,Z1202⟩,⟨Z2191,(R (R Z5568 u93 93) u117 117),Z2191,Z2191⟩,⟨Z3339,Z6058,Z3339,Z3339⟩⟩,⟨⟨(R Z570 u28 28),(R Z4707 u127 127),Z7697,(R Z570 u28 28)⟩,⟨(R u84 Z1429 84),(R Z5351 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5636,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3620,Z6374,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),Z4832,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1715,(R (R Z5422 u93 93) u107 107),Z1715,Z1715⟩,⟨(R u116 Z2644 116),(R Z5722 u107 107),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3828,Z6600,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z88,(R Z4279 u107 107),(R Z6993 u28 28),Z88⟩,⟨(R (R Z1074 u93 93) u117 117),Z5216,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5514 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3019 57),Z5854,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4495 u100 100),Z7379,(R u65 Z422 65)⟩,⟨Z1235,Z5298,Z1235,Z1235⟩,⟨Z2247,(R Z5584 u93 93),Z2247,Z2247⟩,⟨Z3388,Z6126,Z3388,Z3388⟩⟩,⟨⟨Z596,Z4779,(R Z7745 u28 28),Z596⟩,⟨Z1458,Z5368,Z1458,Z1458⟩,⟨Z2429,(R Z5655 u100 100),Z2429,Z2429⟩,⟨Z3671,Z6428,Z3671,Z3671⟩⟩,⟨⟨Z882,Z4849,Z882,Z882⟩,⟨(R Z1762 u100 100),Z5438,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5758 u107 107),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3866,Z6672,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4032,Z6757,(R u1 Z13 1)⟩,⟨Z908,(R (R Z4872 u107 107) u117 117),Z908,Z908⟩,⟨Z1876,Z5458,Z1876,Z1876⟩,⟨Z2838,(R Z5788 u127 127),Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,(R Z7133 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),Z5241,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2097 57),(R Z5535 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u116 Z3117 116),Z5976,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4614 u107 107),(R Z7588 u28 28),(R u78 Z478 78)⟩,⟨(R Z1340 u94 94),Z5322,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2287,Z5605,Z2287,Z2287⟩,⟨Z3489,Z6204,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),(R Z4799 u93 93),Z7799,(R u7 Z719 7)⟩,⟨Z1584,Z5391,Z1584,Z1584⟩,⟨Z2507,(R (R (R Z5679 u100 100) u107 107) u127 127),Z2507,Z2507⟩,⟨Z3754,Z6504,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4214,(R Z6842 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),Z4892,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5477 u107 107) u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u104 Z2920 104),(R (R Z5806 u107 107) u127 127),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4402 u93 93),Z7232,(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R Z5257 u100 100) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,(R (R Z5556 u93 93) u107 107),Z2164,Z2164⟩,⟨Z3319,Z6008,Z3319,Z3319⟩⟩,⟨⟨Z519,Z4667,(R Z7648 u28 28),Z519⟩,⟨Z1389,(R (R Z5339 u93 93) u127 127),Z1389,Z1389⟩,⟨Z2342,(R Z5623 u107 107),Z2342,Z2342⟩,⟨Z3547,Z6272,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z4818 u93 93),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u1 Z1672 1),Z5409,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2598 116),(R (R Z5701 u100 100) u127 127),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3789,(R Z6554 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4253,(R Z6907 u28 28),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5202,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u104 Z1966 104),(R Z5502 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2958 121),(R Z5832 u117 117),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4434 u107 107),Z7271,(R (R u71 Z333 71) u72 72)⟩,⟨Z1206,(R Z5283 u107 107),Z1206,Z1206⟩,⟨Z2200,(R Z5572 u93 93),Z2200,Z2200⟩,⟨Z3353,Z6068,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4719 u117 117) u127 127),Z7708,(R u80 Z577 80)⟩,⟨(R u84 Z1434 84),(R Z5355 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2403,Z5640,Z2403,Z2403⟩,⟨Z3641,Z6392,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z827 1),Z4836,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,(R Z5426 u93 93),Z1729,Z1729⟩,⟨(R u116 Z2649 116),Z5738,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3833,Z6620,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4292,Z7005,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1078 30),(R (R Z5223 u93 93) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2019 71),(R Z5518 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R Z5861 u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4535,(R Z7502 u28 28),Z436⟩,⟨(R u57 Z1254 57),(R Z5303 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2251,(R Z5588 u100 100),Z2251,Z2251⟩,⟨Z3418,Z6136,Z3418,Z3418⟩⟩,⟨⟨(R Z621 u14 14),(R Z4783 u127 127),(R Z7751 u28 28),(R Z621 u14 14)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5375,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2451 u127 127),(R Z5661 u100 100),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3677,Z6448,Z3677,Z3677⟩⟩,⟨⟨(R Z886 u20 20),Z4854,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1773,(R Z5442 u127 127),Z1773,Z1773⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5770 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3881,Z6700,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4046 u127 127),Z6794,(R u1 Z17 1)⟩,⟨Z917,Z4876,Z917,Z917⟩,⟨Z1894,(R Z5463 u127 127),Z1894,Z1894⟩,⟨Z2851,(R Z5793 u107 107),Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4375 u93 93) u100 100),Z7154,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5245,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z5544 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z5984,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4631,(R Z7593 u28 28),(R u78 Z483 78)⟩,⟨Z1358,(R Z5327 u93 93),Z1358,Z1358⟩,⟨(R (R Z2292 u100 100) u107 107),Z5611,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3500,Z6218,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),(R Z4804 u107 107),Z7819,(R u7 Z725 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5395,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R Z5685 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,Z6518,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4220 u107 107),Z6848,(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),(R Z4899 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5481,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R (R Z5815 u107 107) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4407 u93 93) u117 117),(R Z7248 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5271,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,(R Z5560 u93 93),Z2175,Z2175⟩,⟨Z3323,Z6020,Z3323,Z3323⟩⟩,⟨⟨(R Z544 u107 107),Z4686,Z7656,(R Z544 u107 107)⟩,⟨Z1393,(R Z5343 u107 107),Z1393,Z1393⟩,⟨(R u126 Z2377 126),Z5627,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,Z6352,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4822 u93 93) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1695 65),(R (R Z5414 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2625,(R Z5705 u100 100),Z2625,Z2625⟩,⟨Z3806,(R Z6566 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4260 u93 93),Z6950,(R u65 Z65 65)⟩,⟨Z1041,Z5206,Z1041,Z1041⟩,⟨(R u7 Z1990 7),Z5506,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z5837 u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4453 u117 117),(R Z7333 u28 28),Z387⟩,⟨Z1212,(R Z5288 u117 117),Z1212,Z1212⟩,⟨Z2212,(R (R Z5576 u93 93) u127 127),Z2212,Z2212⟩,⟨Z3373,Z6080,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z583 80),Z4768,(R Z7734 u28 28),(R u80 Z583 80)⟩,⟨(R u84 Z1438 84),(R (R Z5359 u100 100) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2412,(R Z5646 u127 127),Z2412,Z2412⟩,⟨Z3647,Z6408,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4840 u100 100) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,(R (R Z5430 u93 93) u127 127),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5747 u117 117),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3854,Z6638,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4303,Z7019,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1087 30),(R Z5227 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u104 Z2058 104),(R (R Z5522 u93 93) u100 100),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3033 57),(R Z5868 u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z454,(R Z4555 u107 107),(R Z7527 u28 28),Z454⟩,⟨(R u121 Z1276 121),(R (R Z5309 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2255,(R Z5592 u100 100),Z2255,Z2255⟩,⟨Z3427,Z6148,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z632 78),(R Z4787 u100 100),(R Z7763 u28 28),(R u78 Z632 78)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5379,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5665 u100 100),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3712,Z6460,Z3712,Z3712⟩⟩,⟨⟨(R u84 Z892 84),Z4860,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5446 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z2813 126),Z5774,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3885,Z6724,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4196,Z6814,(R u65 Z21 65)⟩,⟨(R Z941 u20 20),Z4883,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1902,Z5468,Z1902,Z1902⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5797 u107 107),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4387 u93 93) u107 107),Z7203,(R Z269 u14 14)⟩,⟨(R u7 Z1145 7),(R (R Z5249 u100 100) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z5548 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5992 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z490,Z4644,Z7601,Z490⟩,⟨Z1372,(R (R Z5331 u93 93) u107 107),Z1372,Z1372⟩,⟨Z2310,Z5615,Z2310,Z2310⟩,⟨Z3506,Z6240,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4810,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1637,(R Z5399 u117 117),Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R Z5691 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,Z6532,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4235,Z6856,(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5194 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u104 Z1954 104),Z5488,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2949 121),(R Z5819 u117 117),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u93 93),(R Z7253 u28 28),(R u71 Z325 71)⟩,⟨Z1184,Z5275,Z1184,Z1184⟩,⟨Z2185,(R Z5564 u93 93),Z2185,Z2185⟩,⟨Z3331,Z6040,Z3331,Z3331⟩⟩,⟨⟨Z550,Z4699,(R Z7690 u28 28),Z550⟩,⟨Z1424,Z5347,Z1424,Z1424⟩,⟨(R u126 Z2386 126),Z5632,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3608,(R Z6364 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u80 Z803 80),(R Z4826 u100 100),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1703 65),(R Z5418 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R Z5713 u117 117),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3823,Z6580,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4271,Z6973,(R u65 Z69 65)⟩,⟨Z1049,(R Z5210 u100 100),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z5510 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5846 u127 127),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4474 u100 100),(R Z7356 u28 28),(R u1 Z398 1)⟩,⟨(R u84 Z1221 84),Z5292,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2243,(R (R Z5580 u93 93) u127 127),Z2243,Z2243⟩,⟨Z3382,Z6104,Z3382,Z3382⟩⟩,⟨⟨Z588,(R Z4775 u107 107),(R Z7740 u28 28),Z588⟩,⟨(R u30 Z1448 30),Z5363,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2418,Z5650,Z2418,Z2418⟩,⟨Z3658,Z6418,Z3658,Z3658⟩⟩,⟨⟨Z859,(R (R Z4845 u100 100) u117 117),Z859,Z859⟩,⟨Z1758,(R Z5434 u107 107),Z1758,Z1758⟩,⟨(R u116 Z2703 116),(R Z5754 u107 107),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3861,Z6652,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4316 u93 93),Z7088,(R Z162 u20 20)⟩,⟨Z1108,(R (R Z5231 u93 93) u117 117),Z1108,Z1108⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),(R (R Z5526 u93 93) u100 100),(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨(R u121 Z3059 121),Z5954,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4578,Z7532,(R Z462 u14 14)⟩,⟨(R u30 Z1293 30),Z5314,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2259,(R Z5596 u100 100),Z2259,Z2259⟩,⟨Z3437,Z6180,Z3437,Z3437⟩⟩,⟨⟨(R u78 Z683 78),Z4791,Z7772,(R u78 Z683 78)⟩,⟨Z1556,(R Z5383 u107 107),Z1556,Z1556⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R Z5670 u100 100),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3719,Z6478,Z3719,Z3719⟩⟩,⟨⟨Z899,(R Z4864 u117 117),Z899,Z899⟩,⟨(R Z1817 u107 107),(R (R Z5450 u100 100) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2821 u117 117),Z5780,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3998,Z6739,Z3998,Z3998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4028,(R Z6754 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R Z4869 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5455 u107 107),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2834,(R (R Z5785 u117 117) u127 127),Z2834,Z2834⟩⟩,⟨⟨Z194,Z4347,(R Z7128 u28 28),Z194⟩,⟨(R Z1124 u94 94),Z5237,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5964,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4602 u107 107),(R Z7568 u28 28),(R u78 Z472 78)⟩,⟨(R Z1336 u94 94),Z5319,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2280,Z5602,Z2280,Z2280⟩,⟨Z3447,(R Z6196 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4796,Z7783,(R (R u78 Z703 78) u94 94)⟩,⟨Z1577,(R Z5388 u107 107),Z1577,Z1577⟩,⟨(R u104 Z2491 104),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3738,(R Z6496 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4206 u100 100),(R Z6839 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),Z4889,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u117 117),(R Z5474 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 (R u104 Z2910 104) 116),(R (R Z5803 u107 107) u117 117),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4396 u93 93),Z7220,(R u78 Z293 78)⟩,⟨(R u71 Z1161 71),(R (R Z5254 u100 100) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2160 u58 58),(R (R Z5553 u93 93) u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6002,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z515,Z4654,(R Z7633 u28 28),Z515⟩,⟨Z1384,(R (R Z5336 u93 93) u117 117),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5620 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3524,Z6260,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),(R Z4815 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5405,Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5697 u100 100) u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3782,(R Z6544 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,Z6878,(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),(R Z5199 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1962 104),(R Z5495 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2954 121),(R Z5828 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4425,Z7262,(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),(R Z5280 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2194,(R Z5569 u93 93),Z2194,Z2194⟩,⟨Z3341,Z6060,Z3341,Z3341⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4709 u117 117),Z7701,(R (R Z572 u16 16) u28 28)⟩,⟨Z1430,(R Z5352 u100 100),Z1430,Z1430⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5637 u127 127),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3632,Z6376,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z819 1),Z4833,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1723,(R Z5423 u93 93),Z1723,Z1723⟩,⟨(R u116 Z2645 116),Z5725,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3829,Z6602,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4283,(R Z6994 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5218 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5515 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3020 57),(R Z5856 u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4506 u100 100),Z7489,(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5299 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R (R Z5585 u93 93) u127 127),Z2248,Z2248⟩,⟨Z3390,Z6128,Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4780 u117 117),(R Z7747 u28 28),Z599⟩,⟨Z1461,Z5370,Z1461,Z1461⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5658 u100 100),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3672,Z6434,Z3672,Z3672⟩⟩,⟨⟨Z883,(R Z4850 u107 107),Z883,Z883⟩,⟨(R Z1764 u100 100),(R Z5439 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,(R Z5759 u107 107),Z2735,Z2735⟩,⟨Z3868,Z6690,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4038,Z6760,(R u1 Z14 1)⟩,⟨Z909,(R Z4873 u107 107),Z909,Z909⟩,⟨Z1879,Z5459,Z1879,Z1879⟩,⟨Z2839,(R Z5790 u107 107),Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4367 u127 127),(R Z7136 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5242,Z1129,Z1129⟩,⟨(R u57 Z2099 57),(R Z5537 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3120 u128 128),Z5978,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4619 u107 107) u127 127),(R Z7589 u28 28),(R u78 Z479 78)⟩,⟨Z1341,(R Z5323 u117 117),Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5607 u127 127),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3491,Z6206,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z720 7),Z4800,Z7800,(R u7 Z720 7)⟩,⟨Z1585,Z5392,Z1585,Z1585⟩,⟨(R u57 Z2509 57),(R Z5680 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,Z6506,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4215,(R Z6844 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),(R Z4893 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5478 u107 107),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R (R Z5807 u107 107) u117 117),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4403 u93 93),Z7235,(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5267 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,(R (R Z5557 u93 93) u107 107),Z2166,Z2166⟩,⟨Z3320,Z6014,Z3320,Z3320⟩⟩,⟨⟨Z540,(R Z4672 u127 127),(R Z7649 u28 28),Z540⟩,⟨Z1390,(R Z5340 u100 100),Z1390,Z1390⟩,⟨Z2344,(R (R Z5624 u107 107) u127 127),Z2344,Z2344⟩,⟨Z3550,Z6280,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z4819 u93 93),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u65 Z1689 65),(R Z5411 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2602 116),(R (R Z5702 u100 100) u117 117),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3801,(R Z6556 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4255,Z6910,(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z5203,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1969,(R Z5503 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2959 121),(R Z5833 u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4445,Z7274,(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),(R (R Z5284 u107 107) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2202,(R (R Z5573 u93 93) u117 117),Z2202,Z2202⟩,⟨Z3357,Z6072,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4720 u117 117) u127 127),Z7714,(R u80 Z578 80)⟩,⟨(R u84 Z1435 84),(R Z5356 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,(R Z5642 u127 127),Z2404,Z2404⟩,⟨Z3642,Z6400,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z828 1),(R Z4837 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1734,(R (R Z5427 u93 93) u117 117),Z1734,Z1734⟩,⟨Z2658,Z5741,Z2658,Z2658⟩,⟨Z3835,Z6626,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4295,Z7012,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5224 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z5519 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),(R Z5862 u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R Z4540 u117 117),Z7503,Z440⟩,⟨(R u121 Z1265 121),Z5305,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,(R (R Z5589 u100 100) u107 107),Z2252,Z2252⟩,⟨Z3422,Z6138,Z3422,Z3422⟩⟩,⟨⟨(R Z623 u14 14),Z4784,(R Z7753 u28 28),(R Z623 u14 14)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5376,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5662 u100 100) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3707,Z6452,Z3707,Z3707⟩⟩,⟨⟨(R Z887 u20 20),(R Z4855 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1787,(R Z5443 u100 100),Z1787,Z1787⟩,⟨(R (R Z2744 u54 54) u61 61),Z5771,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3882,Z6708,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4048 u127 127),(R Z6796 u28 28),(R u1 Z18 1)⟩,⟨Z932,Z4877,Z932,Z932⟩,⟨Z1895,(R Z5464 u107 107),Z1895,Z1895⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5794 u107 107),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4376 u93 93) u100 100),Z7155,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5246 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5545 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z5986,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4632,(R Z7594 u28 28),(R u78 Z484 78)⟩,⟨(R Z1363 u28 28),(R (R Z5328 u93 93) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2293 u100 100) u107 107),Z5612,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3501,Z6220,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4806,Z7827,(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5396 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2524 57),(R (R Z5686 u100 100) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3760,Z6520,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4227,Z6849,(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4901,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u104 Z1951 104),Z5482,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2946 57),(R (R Z5816 u107 107) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4408 u93 93) u117 117),(R Z7249 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z5272,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,(R Z5561 u93 93),Z2177,Z2177⟩,⟨Z3324,Z6026,Z3324,Z3324⟩⟩,⟨⟨(R Z545 u107 107),(R Z4691 u127 127),Z7659,(R Z545 u107 107)⟩,⟨Z1421,Z5344,Z1421,Z1421⟩,⟨(R u126 Z2380 126),(R Z5628 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3575,Z6356,Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z4823 u93 93),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u65 Z1698 65),Z5415,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,(R (R Z5706 u100 100) u127 127),Z2626,Z2626⟩,⟨Z3808,(R Z6568 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4263,(R Z6961 u28 28),(R u65 Z66 65)⟩,⟨Z1044,(R Z5207 u127 127),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5507 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z5840,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4455 u117 117),(R Z7353 u28 28),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),Z5289,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2213,(R (R Z5577 u93 93) u117 117),Z2213,Z2213⟩,⟨Z3375,Z6086,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z584 80),(R Z4770 u93 93),(R Z7735 u28 28),(R u80 Z584 80)⟩,⟨Z1439,(R Z5360 u100 100),Z1439,Z1439⟩,⟨Z2413,(R Z5647 u117 117),Z2413,Z2413⟩,⟨Z3649,(R Z6410 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z849 65),(R Z4842 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,(R Z5431 u100 100),Z1746,Z1746⟩,⟨(R u116 Z2697 116),(R Z5748 u117 117),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3858,Z6640,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,Z4307,(R Z7043 u28 28),Z141⟩,⟨Z1088,(R Z5228 u93 93),Z1088,Z1088⟩,⟨(R u104 Z2059 104),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z3034 57),(R Z5869 u117 117),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z455,Z4562,(R Z7528 u28 28),Z455⟩,⟨(R u121 Z1277 121),Z5310,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z5593 u100 100),Z2256,Z2256⟩,⟨Z3428,Z6160,Z3428,Z3428⟩⟩,⟨⟨(R Z651 u93 93),Z4788,(R Z7765 u28 28),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5380,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5667 u100 100),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3713,Z6464,Z3713,Z3713⟩⟩,⟨⟨(R u84 Z894 84),Z4861,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1814 u100 100),(R Z5447 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2815 126),(R Z5775 u117 117),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3939 u107 107),Z6727,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4197 u93 93),(R Z6829 u28 28),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z4884,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,(R Z5469 u117 117),Z1919,Z1919⟩,⟨Z2878,(R Z5799 u107 107),Z2878,Z2878⟩⟩,⟨⟨Z270,(R (R Z4388 u93 93) u107 107),Z7208,Z270⟩,⟨(R u7 Z1146 7),(R Z5250 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z5549 u93 93),Z2136,Z2136⟩,⟨Z3231,Z5994,Z3231,Z3231⟩⟩,⟨⟨Z493,(R Z4645 u127 127),Z7604,Z493⟩,⟨Z1373,(R Z5332 u93 93),Z1373,Z1373⟩,⟨Z2313,(R Z5616 u127 127),Z2313,Z2313⟩,⟨Z3517,Z6244,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),Z4811,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1638 80),Z5400,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2548 121),(R (R Z5692 u100 100) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,(R Z6534 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4236,Z6859,(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5195,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1957,(R Z5490 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z5820,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4418 u93 93) u127 127),(R Z7254 u28 28),(R u71 Z326 71)⟩,⟨Z1196,(R Z5276 u127 127),Z1196,Z1196⟩,⟨Z2186,(R (R Z5565 u93 93) u127 127),Z2186,Z2186⟩,⟨Z3333,Z6048,Z3333,Z3333⟩⟩,⟨⟨Z555,Z4702,(R Z7693 u28 28),Z555⟩,⟨(R u84 Z1425 84),(R Z5348 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2388 126),Z5633,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3609,Z6368,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R Z809 u72 72) 80),Z4827,(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5419 u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z5715,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3824,Z6586,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4275,(R Z6982 u28 28),(R u65 Z70 65)⟩,⟨(R Z1070 u93 93),Z5212,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1997 7),(R Z5511 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5851 u127 127),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4478 u100 100) u107 107),(R Z7358 u28 28),(R u65 Z415 65)⟩,⟨Z1223,(R Z5294 u117 117),Z1223,Z1223⟩,⟨Z2244,(R (R Z5581 u93 93) u117 117),Z2244,Z2244⟩,⟨Z3384,Z6108,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z589 80),Z4776,(R Z7741 u28 28),(R u80 Z589 80)⟩,⟨(R u30 Z1449 30),(R Z5364 u107 107),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2423,(R Z5651 u127 127),Z2423,Z2423⟩,⟨Z3661,Z6420,Z3661,Z3661⟩⟩,⟨⟨Z864,(R Z4846 u100 100),Z864,Z864⟩,⟨(R Z1759 u100 100),Z5435,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5755 u107 107),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3862,Z6658,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z163,(R Z4322 u100 100),(R Z7097 u28 28),Z163⟩,⟨Z1114,(R Z5232 u93 93),Z1114,Z1114⟩,⟨(R u104 (R Z2080 u72 72) 104),(R (R Z5527 u93 93) u100 100),(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨Z3071,Z5956,Z3071,Z3071⟩⟩,⟨⟨Z464,Z4582,Z7535,Z464⟩,⟨(R u30 Z1305 30),(R Z5315 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2260,(R (R Z5597 u100 100) u127 127),Z2260,Z2260⟩,⟨Z3439,Z6184,Z3439,Z3439⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4792,Z7775,(R u80 (R u78 Z689 78) 80)⟩,⟨Z1557,(R Z5384 u107 107),Z1557,Z1557⟩,⟨(R u104 Z2482 104),(R (R Z5671 u100 100) u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3722,Z6480,Z3722,Z3722⟩⟩,⟨⟨(R u84 Z901 84),Z4865,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1820,(R Z5451 u100 100),Z1820,Z1820⟩,⟨Z2825,Z5781,Z2825,Z2825⟩,⟨(R Z4002 u100 100),Z6740,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4030,Z6755,(R u1 Z7 1)⟩,⟨(R u84 Z906 84),(R Z4870 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,Z5456,Z1871,Z1871⟩,⟨Z2836,Z5786,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4351,(R Z7129 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5238 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5532 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3106 116),Z5968,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4603 u107 107),Z7572,(R u78 Z473 78)⟩,⟨(R Z1337 u94 94),Z5320,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2281,Z5603,Z2281,Z2281⟩,⟨Z3449,Z6200,Z3449,Z3449⟩⟩,⟨⟨Z705,Z4797,Z7791,Z705⟩,⟨Z1578,(R (R Z5389 u107 107) u127 127),Z1578,Z1578⟩,⟨(R u104 (R u80 Z2495 80) 104),(R (R Z5677 u100 100) u107 107),(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3739,Z6500,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4207 u100 100),(R Z6840 u28 28),(R u65 Z27 65)⟩,⟨Z969,(R Z4890 u117 117),Z969,Z969⟩,⟨Z1924,(R Z5475 u107 107),Z1924,Z1924⟩,⟨(R u104 Z2914 104),(R Z5804 u107 107),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4399 u93 93),Z7223,(R Z296 u72 72)⟩,⟨(R u71 Z1163 71),(R Z5255 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5554 u93 93) u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,Z6004,Z3317,Z3317⟩⟩,⟨⟨Z517,Z4655,Z7634,Z517⟩,⟨Z1386,(R Z5337 u93 93),Z1386,Z1386⟩,⟨Z2332,(R (R Z5621 u107 107) u117 117),Z2332,Z2332⟩,⟨Z3545,Z6264,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),(R Z4816 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z5407 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5698 u100 100) u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3784,(R Z6546 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,Z6880,(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5200,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u104 Z1963 104),Z5496,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2956 121),Z5829,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4429,Z7265,(R u71 Z331 71)⟩,⟨(R Z1204 u20 20),(R (R Z5281 u107 107) u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2196,(R Z5570 u93 93),Z2196,Z2196⟩,⟨Z3351,(R Z6062 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z573 80),(R Z4716 u117 117),Z7704,(R u80 Z573 80)⟩,⟨(R u84 Z1431 84),(R Z5353 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z5638,Z2401,Z2401⟩,⟨Z3633,Z6380,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),(R Z4834 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z5424 u93 93),Z1724,Z1724⟩,⟨(R u116 Z2646 116),(R Z5728 u117 117),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3830,Z6614,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4284,(R Z6995 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5221 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5516 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R Z5857 u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4518 u107 107),(R Z7491 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,(R (R Z5586 u93 93) u127 127),Z2249,Z2249⟩,⟨Z3412,(R Z6130 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z615,Z4781,(R Z7748 u28 28),Z615⟩,⟨Z1464,(R Z5372 u127 127),Z1464,Z1464⟩,⟨(R Z2449 u107 107),(R (R Z5659 u100 100) u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3674,Z6436,Z3674,Z3674⟩⟩,⟨⟨Z884,Z4851,Z884,Z884⟩,⟨Z1765,Z5440,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5760 u107 107) u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,Z6692,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4040,(R Z6769 u28 28),(R u1 Z15 1)⟩,⟨Z910,(R Z4874 u107 107),Z910,Z910⟩,⟨Z1885,(R Z5460 u117 117),Z1885,Z1885⟩,⟨Z2848,(R Z5791 u107 107),Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4371 u93 93),Z7138,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5243 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R (R Z5538 u93 93) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z5980,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z481,Z4624,(R Z7590 u28 28),Z481⟩,⟨Z1352,Z5324,Z1352,Z1352⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5608 u107 107),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3495,Z6208,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z722 7),(R Z4801 u100 100),Z7812,(R u7 Z722 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5393 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R Z5681 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3757,Z6508,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4218 u107 107),(R Z6845 u28 28),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4894 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5479 u107 107),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R (R Z5810 u107 107) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4405 u93 93) u117 117),(R Z7238 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z5268 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R (R (R Z5558 u93 93) u107 107) u127 127),Z2171,Z2171⟩,⟨Z3321,Z6016,Z3321,Z3321⟩⟩,⟨⟨(R Z541 u107 107),Z4674,Z7652,(R Z541 u107 107)⟩,⟨Z1391,Z5341,Z1391,Z1391⟩,⟨Z2345,Z5625,Z2345,Z2345⟩,⟨Z3564,Z6284,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z790 80),(R Z4820 u93 93),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u65 Z1692 65),(R Z5412 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R (R Z5703 u100 100) u117 117),Z2611,Z2611⟩,⟨Z3803,(R Z6558 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4256,Z6913,(R u65 Z63 65)⟩,⟨Z1023,(R Z5204 u117 117),Z1023,Z1023⟩,⟨Z1975,(R Z5504 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2960 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4447,Z7289,(R u7 Z337 7)⟩,⟨(R Z1208 u20 20),Z5286,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2207,(R Z5574 u93 93),Z2207,Z2207⟩,⟨Z3359,Z6074,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z579 80),Z4724,Z7729,(R u80 Z579 80)⟩,⟨Z1436,(R Z5357 u100 100),Z1436,Z1436⟩,⟨Z2407,(R Z5643 u117 117),Z2407,Z2407⟩,⟨Z3644,Z6404,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z4838 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1737,(R Z5428 u93 93),Z1737,Z1737⟩,⟨Z2665,(R Z5743 u117 117),Z2665,Z2665⟩,⟨Z3837,Z6628,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4299 u117 117),Z7016,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5225 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2022 71),(R (R Z5520 u93 93) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),(R Z5864 u117 117),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z443,Z4548,Z7505,Z443⟩,⟨(R u121 Z1270 121),(R Z5306 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,(R Z5590 u100 100),Z2253,Z2253⟩,⟨Z3424,Z6142,Z3424,Z3424⟩⟩,⟨⟨Z625,(R Z4785 u93 93),(R Z7755 u28 28),Z625⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5377,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5663 u100 100) u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3708,(R Z6454 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z890 u20 20),(R Z4858 u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1788,(R Z5444 u100 100),Z1788,Z1788⟩,⟨(R u126 Z2809 126),Z5772,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3883,(R Z6721 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4191,Z6799,(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z4878,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z5466,Z1897,Z1897⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z5795 u107 107) u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z247,(R Z4379 u93 93),Z7167,Z247⟩,⟨(R u7 Z1141 7),(R Z5247 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z5546 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),Z5988,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4633 u117 117),(R Z7596 u28 28),(R u78 Z485 78)⟩,⟨(R Z1364 u28 28),(R Z5329 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2294 u100 100),(R Z5613 u117 117),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3503,Z6224,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4807,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1606,Z5397,Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R Z5687 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3761,Z6524,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z35,Z4230,Z6852,Z35⟩,⟨(R u84 Z1004 84),(R Z4903 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1952 104),(R Z5484 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2947 57),Z5817,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4411 u93 93),(R Z7250 u28 28),(R u7 Z317 7)⟩,⟨Z1177,(R Z5273 u117 117),Z1177,Z1177⟩,⟨Z2180,(R (R Z5562 u93 93) u117 117),Z2180,Z2180⟩,⟨Z3325,Z6028,Z3325,Z3325⟩⟩,⟨⟨Z546,(R Z4693 u117 117),Z7669,Z546⟩,⟨(R u84 Z1422 84),Z5345,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2382 126),Z5629,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3579,Z6360,Z3579,Z3579⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z4824 u93 93),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u65 Z1700 65),(R Z5416 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2631,(R (R Z5707 u100 100) u127 127),Z2631,Z2631⟩,⟨Z3818,Z6572,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4266 u100 100),Z6964,(R u65 Z67 65)⟩,⟨Z1046,(R Z5208 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5508 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z5841,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4456 u117 117),(R Z7354 u28 28),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),Z5290,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2214,(R Z5578 u93 93),Z2214,Z2214⟩,⟨Z3376,Z6092,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z585 80),Z4771,(R Z7737 u28 28),(R u80 Z585 80)⟩,⟨(R u84 Z1440 84),(R Z5361 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2415,(R Z5648 u117 117),Z2415,Z2415⟩,⟨Z3651,(R Z6412 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),(R Z4843 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z5432,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5749 u117 117) u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3859,Z6642,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z156,Z4308,Z7044,Z156⟩,⟨Z1103,(R Z5229 u93 93),Z1103,Z1103⟩,⟨(R u104 Z2070 104),(R (R Z5524 u93 93) u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3046 121),(R (R Z5871 u117 117) u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z456,Z4570,(R Z7530 u28 28),Z456⟩,⟨(R Z1282 u93 93),(R Z5312 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2257,(R (R Z5594 u100 100) u117 117),Z2257,Z2257⟩,⟨Z3430,Z6168,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4789,(R Z7767 u28 28),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1553,(R Z5381 u127 127),Z1553,Z1553⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R Z5668 u100 100) u117 117),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3715,Z6468,Z3715,Z3715⟩⟩,⟨⟨Z895,Z4862,Z895,Z895⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5448 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2816 126),Z5777,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3982,Z6731,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4199 u93 93),Z6831,(R u65 Z23 65)⟩,⟨Z943,Z4886,Z943,Z943⟩,⟨(R Z1920 u117 117),Z5470,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z5800 u107 107),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4390 u93 93),Z7211,(R Z272 u14 14)⟩,⟨(R u7 Z1148 7),(R Z5251 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R (R Z5550 u93 93) u127 127),Z2151,Z2151⟩,⟨(R (R Z3232 u61 61) u64 64),Z5996,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z497,(R Z4646 u127 127),Z7605,Z497⟩,⟨Z1375,(R Z5333 u93 93),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5617 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z6248,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),(R Z4812 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1640 80),Z5401,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2556 u117 117),(R (R Z5694 u100 100) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3776,(R Z6536 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4239 u117 117),Z6860,(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R Z5196 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1959,Z5492,Z1959,Z1959⟩,⟨(R u121 Z2951 121),Z5821,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4419 u93 93) u127 127),(R Z7256 u28 28),(R u71 Z327 71)⟩,⟨Z1197,(R Z5277 u107 107),Z1197,Z1197⟩,⟨Z2187,(R Z5566 u93 93),Z2187,Z2187⟩,⟨Z3335,Z6052,Z3335,Z3335⟩⟩,⟨⟨Z561,Z4703,(R Z7694 u28 28),Z561⟩,⟨Z1427,Z5349,Z1427,Z1427⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5634 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3610,Z6370,Z3610,Z3610⟩⟩,⟨⟨Z811,Z4828,Z811,Z811⟩,⟨Z1706,(R Z5420 u93 93),Z1706,Z1706⟩,⟨(R Z2637 u52 52),(R Z5717 u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3826,Z6588,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4277 u107 107),Z6983,(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R Z5213 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5512 u93 93) u107 107),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5852 u127 127),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4486 u100 100),(R Z7359 u28 28),(R u65 Z418 65)⟩,⟨(R u84 Z1226 84),Z5296,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2245,(R (R Z5582 u93 93) u117 117),Z2245,Z2245⟩,⟨Z3385,Z6120,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z590 80),Z4777,(R Z7742 u28 28),(R u80 Z590 80)⟩,⟨(R u30 Z1450 30),Z5365,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2425,(R Z5652 u127 127),Z2425,Z2425⟩,⟨Z3663,Z6422,Z3663,Z3663⟩⟩,⟨⟨Z871,(R Z4847 u100 100),Z871,Z871⟩,⟨(R Z1760 u100 100),Z5436,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5756 u107 107),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3863,Z6660,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4324 u100 100),Z7099,(R Z164 u20 20)⟩,⟨Z1118,(R Z5233 u93 93),Z1118,Z1118⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z5958,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4590 u107 107),Z7538,(R Z465 u14 14)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5316,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2261,Z5598,Z2261,Z2261⟩,⟨Z3441,Z6188,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4793,Z7778,(R u80 (R u78 Z691 78) 80)⟩,⟨Z1560,(R Z5385 u107 107),Z1560,Z1560⟩,⟨(R u104 Z2485 104),(R (R Z5672 u100 100) u107 107),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3725,Z6484,Z3725,Z3725⟩⟩,⟨⟨(R u84 Z902 84),Z4866,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1822,(R Z5452 u100 100),Z1822,Z1822⟩,⟨Z2826,(R Z5782 u127 127),Z2826,Z2826⟩,⟨(R Z4014 u107 107),Z6741,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4031,Z6756,(R u1 Z10 1)⟩,⟨Z907,(R Z4871 u107 107),Z907,Z907⟩,⟨Z1873,Z5457,Z1873,Z1873⟩,⟨Z2837,(R Z5787 u127 127),Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4354 u117 117),(R Z7130 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),Z5240,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5534 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3107,Z5974,Z3107,Z3107⟩⟩,⟨⟨Z476,(R Z4610 u107 107),(R Z7578 u28 28),Z476⟩,⟨(R Z1339 u94 94),Z5321,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2284,(R Z5604 u117 117),Z2284,Z2284⟩,⟨Z3488,Z6202,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z716 7),(R Z4798 u127 127),Z7793,(R u7 Z716 7)⟩,⟨Z1579,Z5390,Z1579,Z1579⟩,⟨(R u104 (R u80 Z2498 80) 104),(R (R Z5678 u100 100) u107 107),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3752,Z6502,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4211,(R Z6841 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),Z4891,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,(R Z5476 u107 107),Z1931,Z1931⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z5805 u107 107),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4400 u93 93),(R Z7228 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R Z5256 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,Z6006,Z3318,Z3318⟩⟩,⟨⟨Z518,Z4666,(R Z7644 u28 28),Z518⟩,⟨Z1388,(R Z5338 u93 93),Z1388,Z1388⟩,⟨Z2336,(R Z5622 u107 107),Z2336,Z2336⟩,⟨Z3546,Z6268,Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R (R Z4817 u93 93) u107 107),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u1 Z1666 1),(R Z5408 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5699 u100 100),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3787,(R Z6548 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4252 u127 127),Z6894,(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5201,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u104 Z1965 104),(R Z5498 u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2957 121),(R Z5831 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4430,Z7268,(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),(R Z5282 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2198,(R (R Z5571 u93 93) u127 127),Z2198,Z2198⟩,⟨Z3352,(R Z6064 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z575,(R (R Z4718 u117 117) u127 127),Z7705,Z575⟩,⟨Z1433,(R (R Z5354 u100 100) u107 107),Z1433,Z1433⟩,⟨Z2402,(R Z5639 u117 117),Z2402,Z2402⟩,⟨Z3639,Z6386,Z3639,Z3639⟩⟩,⟨⟨(R u1 Z825 1),Z4835,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,(R Z5425 u93 93),Z1726,Z1726⟩,⟨(R u116 Z2647 116),(R Z5734 u117 117),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3831,Z6618,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4291,(R Z6997 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5222 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R Z5859 u117 117) u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4531,Z7494,(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5302 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R Z5587 u100 100),Z2250,Z2250⟩,⟨Z3413,(R Z6132 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z620 u14 14),Z4782,(R Z7750 u28 28),(R Z620 u14 14)⟩,⟨(R Z1473 u61 61),(R Z5373 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5660 u100 100),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3675,Z6440,Z3675,Z3675⟩⟩,⟨⟨(R Z885 u20 20),Z4853,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1771,Z5441,Z1771,Z1771⟩,⟨(R (R Z2741 u54 54) u61 61),Z5768,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3880,Z6698,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4042,Z6772,(R u1 Z16 1)⟩,⟨Z915,(R (R Z4875 u107 107) u127 127),Z915,Z915⟩,⟨Z1893,Z5461,Z1893,Z1893⟩,⟨Z2850,(R (R Z5792 u107 107) u117 117),Z2850,Z2850⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4374 u93 93) u100 100),Z7141,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z5244,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),(R (R Z5542 u93 93) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),Z5982,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z482,Z4630,(R Z7591 u28 28),Z482⟩,⟨Z1355,(R Z5326 u127 127),Z1355,Z1355⟩,⟨(R Z2291 u107 107),Z5610,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3498,Z6212,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),Z4803,Z7814,(R u7 Z723 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5394,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2515 57),(R (R Z5683 u100 100) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3758,Z6512,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4219 u107 107),(R Z6847 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),(R Z4897 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5480 u107 107) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R (R Z5812 u107 107) u117 117),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4406 u93 93) u117 117),Z7244,(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z5270,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,(R Z5559 u93 93),Z2173,Z2173⟩,⟨Z3322,Z6018,Z3322,Z3322⟩⟩,⟨⟨(R Z543 u107 107),Z4675,Z7654,(R Z543 u107 107)⟩,⟨Z1392,Z5342,Z1392,Z1392⟩,⟨Z2346,Z5626,Z2346,Z2346⟩,⟨Z3570,Z6292,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z791 80),(R Z4821 u93 93),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u65 Z1694 65),(R Z5413 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2613,Z2613⟩,⟨Z3805,(R Z6560 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4259 u93 93),(R Z6949 u28 28),(R u65 Z64 65)⟩,⟨Z1032,Z5205,Z1032,Z1032⟩,⟨Z1977,(R (R Z5505 u117 117) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z5836 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4451,(R Z7322 u28 28),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z5287,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2210,(R Z5575 u93 93),Z2210,Z2210⟩,⟨Z3372,Z6076,Z3372,Z3372⟩⟩,⟨⟨Z581,(R Z4732 u127 127),(R Z7733 u28 28),Z581⟩,⟨(R u84 Z1437 84),(R Z5358 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2411,Z5644,Z2411,Z2411⟩,⟨Z3645,Z6406,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R Z4839 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R Z5429 u93 93),Z1743,Z1743⟩,⟨(R u116 Z2694 116),(R Z5746 u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3840,Z6632,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4300 u117 117),Z7018,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5226 u93 93) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R (R Z5521 u93 93) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z5866,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z444,(R Z4554 u107 107),Z7513,Z444⟩,⟨(R u121 Z1271 121),(R Z5308 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z5591 u100 100),Z2254,Z2254⟩,⟨Z3425,Z6144,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z629 78),Z4786,(R Z7756 u28 28),(R u78 Z629 78)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5378 u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2454,(R Z5664 u100 100),Z2454,Z2454⟩,⟨Z3710,(R Z6456 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u84 Z891 84),(R Z4859 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R (R Z5445 u100 100) u107 107),Z1791,Z1791⟩,⟨(R u126 Z2812 126),(R Z5773 u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3884,Z6723,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4192,(R Z6808 u28 28),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R Z4882 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,Z5467,Z1899,Z1899⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5796 u107 107),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4383 u93 93),(R Z7178 u28 28),(R Z268 u14 14)⟩,⟨(R u7 Z1143 7),(R Z5248 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z5547 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R Z5990 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z486,(R Z4636 u117 117),Z7597,Z486⟩,⟨(R Z1365 u28 28),(R Z5330 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z5614,Z2295,Z2295⟩,⟨Z3505,Z6232,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4808,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u30 Z1608 30),Z5398,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2542 121),(R (R Z5689 u100 100) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3762,Z6530,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4231,Z6853,(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5193,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u104 Z1953 104),(R Z5487 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5818,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4415 u93 93),(R Z7251 u28 28),(R u71 Z324 71)⟩,⟨Z1182,Z5274,Z1182,Z1182⟩,⟨Z2183,(R Z5563 u93 93),Z2183,Z2183⟩,⟨Z3326,Z6036,Z3326,Z3326⟩⟩,⟨⟨Z548,(R Z4695 u117 117),(R Z7689 u28 28),Z548⟩,⟨Z1423,Z5346,Z1423,Z1423⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5631 u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3591,(R Z6362 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z4825 u93 93) u127 127),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u65 Z1701 65),(R Z5417 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z5712,Z2632,Z2632⟩,⟨Z3821,Z6576,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4267 u100 100),(R Z6972 u28 28),(R u65 Z68 65)⟩,⟨Z1047,Z5209,Z1047,Z1047⟩,⟨(R u7 Z1995 7),(R (R Z5509 u93 93) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5842 u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4471 u100 100),(R Z7355 u28 28),(R u1 Z395 1)⟩,⟨(R u84 Z1219 84),(R Z5291 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2242,(R Z5579 u93 93),Z2242,Z2242⟩,⟨Z3378,Z6100,Z3378,Z3378⟩⟩,⟨⟨Z587,Z4774,(R Z7738 u28 28),Z587⟩,⟨Z1443,(R (R Z5362 u100 100) u127 127),Z1443,Z1443⟩,⟨Z2417,(R (R Z5649 u117 117) u127 127),Z2417,Z2417⟩,⟨Z3656,Z6416,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z856 65),(R Z4844 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5433,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5752 u127 127),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3860,Z6644,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z159,(R Z4311 u127 127),Z7045,Z159⟩,⟨Z1105,(R Z5230 u93 93),Z1105,Z1105⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),(R (R Z5525 u93 93) u100 100),(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u121 Z3048 121),(R Z5872 u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4571,Z7531,(R Z461 u14 14)⟩,⟨Z1288,(R Z5313 u93 93),Z1288,Z1288⟩,⟨Z2258,(R Z5595 u100 100),Z2258,Z2258⟩,⟨Z3434,Z6172,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z4790 u107 107),Z7769,(R u80 (R u78 Z680 78) 80)⟩,⟨Z1554,(R Z5382 u107 107),Z1554,Z1554⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z5669 u100 100),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3716,Z6472,Z3716,Z3716⟩⟩,⟨⟨Z897,Z4863,Z897,Z897⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5449 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2818 126),(R Z5779 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3996 u93 93),(R Z6738 u28 28),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4200 u93 93),Z6832,(R u65 Z24 65)⟩,⟨(R u84 Z945 84),Z4887,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1921 u117 117),Z5471,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5801 u107 107) u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4391 u93 93),(R Z7217 u28 28),(R u78 Z290 78)⟩,⟨(R u7 Z1149 7),(R Z5252 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5551 u93 93) u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5998,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z503,(R Z4648 u127 127),Z7608,Z503⟩,⟨Z1378,(R Z5334 u93 93),Z1378,Z1378⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5618 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,Z6252,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),(R Z4813 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1649 80),(R Z5402 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2560,(R Z5695 u100 100),Z2560,Z2560⟩,⟨Z3778,(R Z6538 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4240 u117 117),Z6865,(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5197,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1960,(R Z5493 u127 127),Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R Z5824 u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4420 u93 93) u127 127),Z7258,(R u71 Z328 71)⟩,⟨Z1198,(R Z5278 u107 107),Z1198,Z1198⟩,⟨Z2188,(R Z5567 u93 93),Z2188,Z2188⟩,⟨Z3337,Z6056,Z3337,Z3337⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4706 u127 127),(R Z7696 u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u84 Z1428 84),Z5350,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2391 126),Z5635,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,Z6372,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R Z4829 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5421 u93 93),Z1712,Z1712⟩,⟨(R u116 Z2640 116),(R (R Z5721 u107 107) u117 117),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3827,Z6592,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z87,(R Z4278 u107 107),Z6985,Z87⟩,⟨(R (R Z1073 u93 93) u117 117),Z5214,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5513 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3018,(R Z5853 u117 117),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),(R Z4494 u100 100),Z7366,(R u65 Z421 65)⟩,⟨(R Z1232 u72 72),(R Z5297 u127 127),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2246,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2246,Z2246⟩,⟨Z3386,Z6124,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z591 80),Z4778,(R Z7744 u28 28),(R u80 Z591 80)⟩,⟨(R u30 Z1455 30),Z5366,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2427,(R (R Z5654 u100 100) u107 107),Z2427,Z2427⟩,⟨Z3665,Z6424,Z3665,Z3665⟩⟩,⟨⟨Z873,(R (R Z4848 u100 100) u127 127),Z873,Z873⟩,⟨(R Z1761 u100 100),Z5437,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z5757 u107 107) u117 117),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3864,Z6664,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4329,Z7120,(R Z165 u20 20)⟩,⟨Z1121,(R (R Z5234 u93 93) u127 127),Z1121,Z1121⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R (R Z5529 u93 93) u100 100),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5960,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4594 u107 107),Z7542,(R u78 Z467 78)⟩,⟨Z1317,Z5317,Z1317,Z1317⟩,⟨Z2262,(R Z5599 u107 107),Z2262,Z2262⟩,⟨Z3443,Z6192,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4794,Z7779,(R u80 (R u78 Z693 78) 80)⟩,⟨Z1566,(R (R Z5386 u107 107) u117 117),Z1566,Z1566⟩,⟨(R u80 Z2487 80),(R (R Z5673 u100 100) u107 107),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3735,Z6492,Z3735,Z3735⟩⟩,⟨⟨(R u84 Z903 84),(R Z4867 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,(R (R Z5453 u100 100) u127 127),Z1827,Z1827⟩,⟨Z2827,(R Z5783 u117 117),Z2827,Z2827⟩,⟨(R Z4015 u107 107),Z6744,(R Z4015 u107 107),(R Z4015 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34776 ok34776)
