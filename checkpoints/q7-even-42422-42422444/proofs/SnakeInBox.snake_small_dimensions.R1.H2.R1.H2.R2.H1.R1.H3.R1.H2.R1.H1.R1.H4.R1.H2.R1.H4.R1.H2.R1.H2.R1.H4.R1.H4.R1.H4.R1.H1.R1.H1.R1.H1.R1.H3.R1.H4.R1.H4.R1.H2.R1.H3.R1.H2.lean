import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s29892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 9371954895824997842998) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 7674539165976971395084) (lf 42336231399437) (lf 42336231399437)) (lf 1957999)) (node (node (lf 1188972292932182022) (lf 1008906378532012043) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 130304007577741) (lf 1103472077786349576) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 6493992588950267789338) (lf 14430134467) (lf 14430134467)) (lf 17114783975)) (node (node (lf 11879587985) (lf 1053954470104891432) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 1103478677137915946) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853147) (lf 909828291610361904) (lf 14832853147) (lf 14832853147)) (lf 3211543)) (node (node (lf 14564139169) (lf 125358016593996) (lf 14564139169) (lf 14564139169)) (node (lf 125908377182403) (lf 6125012661583527231496) (lf 125908377182403) (lf 125908377182403)) (lf 15504007363) (lf 3244369))) (node (node (node (lf 1335429) (lf 1409159) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 1144026463994773580) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323533) (lf 5682272796012252938260) (lf 130306155323533) (lf 130306155323533)) (lf 140203773485231)) (node (node (lf 1207006482449645572) (lf 1117009265149542484) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7449468967) (lf 134702523580428) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587207) (lf 8781442897289941483546) (lf 48934106587207) (lf 48934106587207)) (lf 1941725)) (node (node (lf 14161207443) (lf 126451354222632) (lf 14161207443) (lf 14161207443)) (node (lf 12752142506) (lf 134704671424600) (lf 12752142506) (lf 12752142506)) (node (lf 15101288663) (lf 1071965575314260038) (lf 15101288663) (lf 15101288663)) (lf 3195173)) (node (node (lf 10671579283) (lf 123159664394326) (lf 10671579283) (lf 10671579283)) (node (lf 12027736550504854511622) (lf 7305658325498614562824) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 13208400242012121219110) (lf 3490139))) (node (node (node (lf 2483101701) (lf 13690830859) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 8412724221582542372950) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712335) (lf 828759098391920660) (lf 1712335) (lf 1712335)) (lf 811091)) (node (node (lf 1187975) (lf 1144034160575987723) (lf 1187975) (lf 1187975)) (node (lf 7583703087) (lf 1103489670912180246) (lf 7583703087) (lf 7583703087)) (node (lf 9076770979996205891734) (lf 828753601907441700) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260675)) (node (node (lf 30238650327059) (lf 17047060606) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228259873) (lf 1103512764549021776) (lf 4228259873) (lf 4228259873)) (lf 1144037465285902542) (lf 3260715)) (node (node (lf 2214846487) (lf 128657893703776) (lf 2214846487) (lf 2214846487)) (node (lf 14564335813) (lf 7453367386077380771848) (lf 14564335813) (lf 14564335813)) (lf 9076870067985174806694) (lf 3359083))) (node (node (node (lf 13221798021) (lf 15704342535) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 1117015860944175200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101206733) (lf 6494001593950499291158) (lf 15101206733) (lf 15101206733)) (lf 2007269)) (node (node (lf 2214731789) (lf 125355869110312) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 1103489671851704356) (lf 1466531) (lf 1466531)) (node (lf 15101272277) (lf 7674638259462424887334) (lf 15101272277) (lf 15101272277)) (lf 3260685)) (node (node (lf 12416376981) (lf 1117021361992040554) (lf 12416376981) (lf 12416376981)) (node (lf 14161633475) (lf 6493920521460625080328) (lf 14161633475) (lf 14161633475)) (lf 15101206689) (lf 3162439)) (node (node (lf 6509830175) (lf 16643981424) (lf 6509830175) (lf 6509830175)) (node (lf 99740291233317385788735498) (lf 7231790286609372577804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407411962059) (lf 3539313)))) (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 9371999931821271629878) (lf 15235080355) (lf 15235080355)) (node (lf 1495237412451287052) (lf 7453250294686092181516) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 62129856897071)) (node (node (lf 106507) (lf 100063074762763) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 134702523547656) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8043744303020015894674) (lf 7453232287984164061210) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781943)) (node (node (lf 1204243) (lf 1053958868151468072) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1103486374122078256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 7969876242132420296752) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 972878685320429716) (lf 136353133035596) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15369674949) (lf 7453178234893030866952) (lf 15369674949) (lf 15369674949)) (lf 1876069) (lf 3424597))) (node (node (node (lf 1335431) (lf 112161729380363) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 9371909876321398472788) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854109071898132620) (lf 6493929535256949604372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144045712696983726)) (node (node (lf 11610988677) (lf 981902375839809622) (lf 11610988677) (lf 11610988677)) (node (lf 12819243183) (lf 1103464382010146836) (lf 12819243183) (lf 12819243183)) (node (lf 65426780905495) (lf 6493992592248802672672) (lf 65426780905495) (lf 65426780905495)) (lf 1720444884563640382)) (node (node (lf 1220629) (lf 1144050653250650152) (lf 1220629) (lf 1220629)) (node (lf 104465551409306) (lf 1103500668712976446) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101255887) (lf 972891881070067792) (lf 15101255887) (lf 15101255887)) (lf 3211559)) (node (node (lf 14832378011) (lf 14362214486) (lf 14832378011) (lf 14832378011)) (node (lf 15503777987) (lf 8781415865796572561416) (lf 15503777987) (lf 15503777987)) (lf 15504007335) (lf 3490145))) (node (node (node (lf 4630618117) (lf 14227767307) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 9371981935014948159574) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 8781442893991406600212) (lf 16040714443) (lf 16040714443)) (lf 2023669)) (node (node (lf 1302667) (lf 123152819290123) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 1103473178908606496) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769431) (lf 828759099465662500) (lf 66526963769431) (lf 66526963769431)) (lf 3482023)) (node (node (lf 10256777031044682629126) (lf 1008918478260535372) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4765294659) (lf 5682227753418909384712) (lf 4765294659) (lf 4765294659)) (lf 1144037465017401502) (lf 3309873)) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (node (lf 14564237449) (lf 7674755336560062316552) (lf 14564237449) (lf 14564237449)) (lf 2040037) (lf 3506539))) (node (node (node (lf 188423) (lf 917511) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 1053967664647323748) (lf 129204227498147) (lf 129204227498147)) (node (lf 1008921229322190992) (lf 8781415873493153955862) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147495)) (node (node (lf 3288473609) (lf 14362001448) (lf 3288473609) (lf 3288473609)) (node (lf 11437260579116744491030) (lf 1103500666968145956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885013) (lf 882806693175001126) (lf 16711885013) (lf 16711885013)) (lf 3211535)) (node (node (lf 14563942551) (lf 119858981978166) (lf 14563942551) (lf 14563942551)) (node (lf 46734412128323) (lf 7674512142180183867400) (lf 46734412128323) (lf 46734412128323)) (lf 6913040483) (lf 3293511)) (node (node (lf 15100813471) (lf 8043699250522946633782) (lf 15100813471) (lf 15100813471)) (node (lf 129207314784459) (lf 7969660049559096819724) (lf 129207314784459) (lf 129207314784459)) (lf 1071986469458690250) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 100064618266664) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 954875278705459276) (lf 1351717) (lf 1351717)) (node (lf 130306155323595) (lf 7674638245168773726220) (lf 130306155323595) (lf 130306155323595)) (lf 110620845065368920025317422)) (node (node (lf 1155211) (lf 1008918473160097803) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 1103492968507588616) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 6494019610548032061466) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 25233924214)) (node (node (lf 1812127763) (lf 981902372551442472) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1103496269726875696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 1071961177267748926) (lf 14832853197) (lf 14832853197)) (lf 3277083)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 6051252706886319079432) (lf 117111747289221) (lf 117111747289221)) (lf 195719848296484) (lf 3424599))) (node (node (node (lf 1597579) (lf 123156845821963) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 1026937270790029396) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 6125012668180596998164) (lf 5436465227) (lf 5436465227)) (lf 9372022478413690945710)) (node (node (lf 7527046280383705464964) (lf 117657073221718) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 1103486372243030036) (lf 16040452267) (lf 16040452267)) (node (lf 14564384919) (lf 828759099197227040) (lf 14564384919) (lf 14564384919)) (lf 140204310388927)) (node (node (lf 1220755) (lf 14362706006) (lf 1220755) (lf 1220755)) (node (lf 12819292335) (lf 1103500669115629636) (lf 12819292335) (lf 12819292335)) (lf 17114603679) (lf 3326247)) (node (node (lf 14832377997) (lf 125358956118106) (lf 14832377997) (lf 14832377997)) (node (lf 14027382981) (lf 7674638242969750470664) (lf 14027382981) (lf 14027382981)) (lf 16577781959) (lf 3424613))) (node (node (node (lf 9463472261) (lf 14630469643) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 8412724223781565628506) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 8781587009179482718228) (lf 1712209) (lf 1712209)) (lf 2023651)) (node (node (lf 1433735) (lf 125351842578443) (lf 1433735) (lf 1433735)) (node (lf 11879678096) (lf 1103489671583268896) (lf 11879678096) (lf 11879678096)) (node (lf 123709622509781) (lf 936849888569327652) (lf 123709622509781) (lf 123709622509781)) (lf 3211529)) (node (node (lf 12282159251) (lf 981902378054402134) (lf 12282159251) (lf 12282159251)) (node (lf 6644359235) (lf 7305541231908302716936) (lf 6644359235) (lf 6644359235)) (lf 193520556769360) (lf 3424567)) (node (node (lf 1319071) (lf 139653278580836) (lf 1319071) (lf 1319071)) (node (lf 1777801) (lf 5682263784414951669772) (lf 1777801) (lf 1777801)) (lf 1630363545429098570) (lf 3309935))) (node (node (node (lf 1237127) (lf 16644104312) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 9371999958209550696550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933443) (lf 7674638250666331865110) (lf 5704933443) (lf 5704933443)) (lf 8523800663)) (node (node (lf 5436219409) (lf 15435874344) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 134702523793446) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040025) (lf 972878685722574886) (lf 2040025) (lf 2040025)) (lf 3326223)) (node (node (lf 10805747849) (lf 128655075131446) (lf 10805747849) (lf 10805747849)) (node (lf 55531042021381) (lf 6124994647185017716744) (lf 55531042021381) (lf 55531042021381)) (lf 7181492323) (lf 3244363)) (node (node (lf 15100813457) (lf 8486457137089800208438) (lf 15100813457) (lf 15100813457)) (node (lf 8043708269824413548682) (lf 6493929530858903093260) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1071985919098699946) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128652189450280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 1026932872743518284) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713566560397) (lf 936849886958714892) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485287)) (node (node (lf 1155085) (lf 963886877818667092) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1103463281961631756) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 7969759136447480545306) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16711884985)) (node (node (lf 10403094675) (lf 1008926169741606952) (lf 10403094675) (lf 10403094675)) (node (lf 12819259563) (lf 134703329247300) (lf 12819259563) (lf 12819259563)) (node (lf 1843421) (lf 1071964475802632260) (lf 1843421) (lf 1843421)) (lf 3211553)) (node (node (lf 1302683) (lf 14227996756) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 828752500516749320) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 139649520558206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 1117009263874408532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 828753600833699860) (lf 7449731147) (lf 7449731147)) (lf 202317723467824)) (node (node (lf 647199) (lf 1008926169741606923) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 1103472078725873686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577650887) (lf 891813892027105312) (lf 16577650887) (lf 16577650887)) (lf 3162371)) (node (node (lf 1745045) (lf 15436447846) (lf 1745045) (lf 1745045)) (node (lf 17114325151) (lf 1103512763877933126) (lf 17114325151) (lf 17114325151)) (lf 17114554575) (lf 3522857)) (node (node (lf 120956615032972) (lf 136354072559706) (lf 120956615032972) (lf 120956615032972)) (node (lf 14027382921) (lf 882806691161735176) (lf 14027382921) (lf 14027382921)) (lf 127008828350631) (lf 3359079))) (node (node (node (lf 11074117765) (lf 15033524320) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 9371972930014716657754) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540220432) (lf 828750302432985110) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1859763)) (node (node (lf 1695919) (lf 139647037456496) (lf 1695919) (lf 1695919)) (node (lf 1378131176212152338) (lf 1103475378200330276) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 15101272279) (lf 828759099599880230) (lf 15101272279) (lf 15101272279)) (lf 3326217)) (node (node (lf 118209782145171) (lf 1035951071141085280) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 5534689829625983565832) (lf 15235326147) (lf 15235326147)) (lf 15101305049) (lf 3195205)) (node (node (lf 12819095703) (lf 139653412798566) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 6272559594774731063308) (lf 58829979623499) (lf 58829979623499)) (lf 13355938164155175485482) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 17046683659) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125925) (lf 1103463281693196296) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698586323) (lf 936849887629803542) (lf 14698586323) (lf 14698586323)) (lf 17114800375)) (node (node (lf 14026940557) (lf 17046683688) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 1103492970520854566) (lf 101717107859607) (lf 101717107859607)) (node (lf 190221619118106) (lf 972878685991010346) (lf 190221619118106) (lf 190221619118106)) (lf 3277077)) (node (node (lf 14563844233) (lf 116561923440716) (lf 14563844233) (lf 14563844233)) (node (lf 14295802051) (lf 7453160220494521352200) (lf 14295802051) (lf 14295802051)) (lf 15772459235) (lf 3457357)) (node (node (lf 3422855203) (lf 8634040096878999814198) (lf 3422855203) (lf 3422855203)) (node (lf 8634058124478159274122) (lf 6125012663782550487052) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 15906676941) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 1026920778115612726) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 8781343810401557757964) (lf 44535388872717) (lf 44535388872717)) (lf 62129856929895)) (node (node (lf 1122437) (lf 1035927978913873974) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 1103473177297993736) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 6494001596149522546714) (lf 14430134419) (lf 14430134419)) (lf 17114783959)) (node (node (lf 14027071633) (lf 1144026463994478632) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 134702523826218) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569931) (lf 936849889374634032) (lf 14698569931) (lf 14698569931)) (lf 3227927)) (node (node (lf 14564139145) (lf 126457528238156) (lf 14564139145) (lf 14564139145)) (node (lf 14295867589) (lf 6272586614173472079880) (lf 14295867589) (lf 14295867589)) (lf 15504007331) (lf 3293521))) (node (node (node (lf 1597573) (lf 1409035) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 8412679184486756958292) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886822541) (lf 6051207677487115059220) (lf 130305886822541) (lf 130305886822541)) (lf 140203773452495)) (node (node (lf 11611021453) (lf 1144030862041055239) (lf 11611021453) (lf 11611021453)) (node (lf 7449600047) (lf 1103490769752735756) (lf 7449600047) (lf 7449600047)) (node (lf 65426915254343) (lf 936849887898239002) (lf 65426915254343) (lf 65426915254343)) (lf 16376496348)) (node (node (lf 12013756563) (lf 128650377510952) (lf 12013756563) (lf 12013756563)) (node (lf 12752142490) (lf 134706147819630) (lf 12752142490) (lf 12752142490)) (node (lf 15101288655) (lf 936859785516154954) (lf 15101288655) (lf 15101288655)) (lf 3227941)) (node (node (lf 14698111123) (lf 125358687682646) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 7674593206973476683784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13208400238163494748198) (lf 3318163))) (node (node (node (lf 4630585349) (lf 13691347020) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 1008923971792142422) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040730831) (lf 7305703368091958116372) (lf 16040730831) (lf 16040730831)) (lf 811059)) (node (node (lf 1302673) (lf 1026943867054456843) (lf 1302673) (lf 1302673)) (node (lf 7583703081) (lf 1103490770423824406) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 7305658340891777351716) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 47830836371475) (lf 918834391085056054) (lf 47830836371475) (lf 47830836371475)) (node (lf 401441) (lf 1103512765085892696) (lf 401441) (lf 401441)) (lf 1008926177661403294) (lf 3309867)) (node (node (lf 4228128799) (lf 15033303136) (lf 4228128799) (lf 4228128799)) (node (lf 1712325) (lf 7674728314962298044424) (lf 1712325) (lf 1712325)) (lf 16711999717) (lf 3391851))) (node (node (node (lf 7231862348606289805445) (lf 15704580202) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 8634112179761805312100) (lf 11745468587) (lf 11745468587)) (node (lf 14027432081) (lf 828753600967917590) (lf 14027432081) (lf 14027432081)) (lf 2007253)) (node (node (lf 3288473613) (lf 12214255656) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 1103490771363348516) (lf 1466515) (lf 1466515)) (node (lf 15101272277) (lf 7969786164642314584102) (lf 15101272277) (lf 15101272277)) (lf 3293453)) (node (node (lf 14563860629) (lf 112162400469046) (lf 14563860629) (lf 14563860629)) (node (lf 15235375299) (lf 7231790284410349322248) (lf 15235375299) (lf 15235375299)) (lf 123709622460577) (lf 3211591)) (node (node (lf 6509830161) (lf 17046683760) (lf 6509830161) (lf 6509830161)) (node (lf 129206509478091) (lf 7305577262904345001996) (lf 129206509478091) (lf 129206509478091)) (lf 131407411962027) (lf 3359091)))) (node (node (node (node (lf 155655) (lf 9060024331) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 1144014369366868022) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920055308) (lf 7674611223571009454092) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 69826438324327)) (node (node (lf 221195) (lf 1144014369970962486) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 1103486371437723656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 7674593216869081333786) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 1543675923) (lf 116555749425192) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1103489672657010736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990912328639266970) (lf 7969885249331675054128) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162395)) (node (node (lf 972878684649324680) (lf 139651667968076) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14295801989) (lf 7674539163777948139528) (lf 14295801989) (lf 14295801989)) (lf 55531981545509) (lf 3473749))) (node (node (node (lf 1597575) (lf 116559775957003) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 8412724220483030745172) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 7231799298206673846292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1076488969238724782)) (node (node (lf 13758472325) (lf 1008923973604081750) (lf 13758472325) (lf 13758472325)) (node (lf 16040468655) (lf 1103473178103300116) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419557713788998) (lf 6494001599448057430048) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 210015244697662)) (node (node (lf 151734014066692) (lf 12215222326) (lf 151734014066692) (lf 151734014066692)) (node (lf 1564735) (lf 1103490773510832196) (lf 1564735) (lf 1564735)) (node (lf 17114603735) (lf 1071971072872398928) (lf 17114603735) (lf 17114603735)) (lf 3227943)) (node (node (lf 10403094669) (lf 136353804124246) (lf 10403094669) (lf 10403094669)) (node (lf 15503909063) (lf 828759097586614280) (lf 15503909063) (lf 15503909063)) (lf 16577847527) (lf 3514795))) (node (node (node (lf 2483200005) (lf 14362402902) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1053959968065929302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695943) (lf 936849887495585812) (lf 1695943) (lf 1695943)) (lf 2007267)) (node (node (lf 1433739) (lf 1117015862219309152) (lf 1433739) (lf 1433739)) (node (lf 11879694508) (lf 1103478676466827296) (lf 11879694508) (lf 11879694508)) (node (lf 66526963769429) (lf 7305703376888051138596) (lf 66526963769429) (lf 66526963769429)) (lf 3514795)) (node (node (lf 10256777044238822162438) (lf 1144026467081896012) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5033730115) (lf 6124949611188743929864) (lf 5033730115) (lf 5033730115)) (lf 1144034166482518174) (lf 3309875)) (node (node (lf 10805829787) (lf 128658162139236) (lf 10805829787) (lf 10805829787)) (node (lf 1613961) (lf 7969930263337716285448) (lf 1613961) (lf 1613961)) (lf 16644882660) (lf 3162479))) (node (node (node (lf 319495) (lf 1106032) (lf 319495) (lf 319495)) (node (lf 15772000427) (lf 9371999957110039068772) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 828759098526138390) (lf 1728595) (lf 1728595)) (lf 8121147479)) (node (node (lf 5435957257) (lf 14630469672) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 1103512761596231716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 891813892429758502) (lf 16711950553) (lf 16711950553)) (lf 3244303)) (node (node (lf 12416376969) (lf 123157516910646) (lf 12416376969) (lf 12416376969)) (node (lf 55530505150531) (lf 8781316786604770230280) (lf 55530505150531) (lf 55530505150531)) (lf 7181475939) (lf 3342663)) (node (node (lf 1319057) (lf 8486421108292781178934) (lf 1319057) (lf 1319057)) (node (lf 120410416439491) (lf 8781316788803793485836) (lf 120410416439491) (lf 120410416439491)) (lf 1071986469458690218) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 100059182333963) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 9371900864724097204300) (lf 55528088969251) (lf 55528088969251)) (node (lf 114912724082829) (lf 882806691430170636) (lf 114912724082829) (lf 114912724082829)) (lf 110621361578709332567638062)) (node (node (lf 1269899) (lf 1053954470104891403) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1103496267042521096) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 7231889373497756303386) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 206716307161176)) (node (node (lf 3422773267) (lf 1008923970718318632) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 1103500667773452336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 891820490707484740) (lf 1810651) (lf 1810651)) (lf 3293467)) (node (node (lf 1270031589404983306) (lf 125358553464916) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 125907840311429) (lf 6125039683181291503624) (lf 125907840311429) (lf 125907840311429)) (lf 125909316706469) (lf 3178841))) (node (node (node (lf 1335443) (lf 125355869110283) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 8634112170965712289876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 6272586620770541846548) (lf 5436465223) (lf 5436465223)) (lf 62129856716849)) (node (node (lf 253969) (lf 1117010364392734806) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 1103489670777962516) (lf 12819226791) (lf 12819226791)) (node (lf 14430134471) (lf 7305703374689027883040) (lf 14430134471) (lf 14430134471)) (lf 17114783935)) (node (node (lf 14295408787) (lf 14631141466) (lf 14295408787) (lf 14295408787)) (node (lf 12819292319) (lf 1103512763743715396) (lf 12819292319) (lf 12819292319)) (lf 14698602703) (lf 3408169)) (node (node (lf 87971266199692) (lf 126458467762266) (lf 87971266199692) (lf 87971266199692)) (node (lf 1630405) (lf 7969786148149640167432) (lf 1630405) (lf 1630405)) (lf 16577781927) (lf 3457381))) (node (node (node (lf 11074084997) (lf 14630871130) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 8486511200076538052698) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192783) (lf 6272586621870053474326) (lf 62128917192783) (lf 62128917192783)) (lf 2023635)) (node (node (lf 1695879) (lf 126452897808486) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 1103490771094913056) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 972878685588357156) (lf 14564384981) (lf 14564384981)) (lf 3227913)) (node (node (lf 12282224791) (lf 1008923975818674262) (lf 12282224791) (lf 12282224791)) (node (lf 13356277955) (lf 7453115184498247565320) (lf 13356277955) (lf 13356277955)) (lf 193520556769312) (lf 3350935)) (node (node (lf 10671579287) (lf 128658296356966) (lf 10671579287) (lf 10671579287)) (node (lf 972891882010476680) (lf 5903624713299868942348) (lf 972891882010476680) (lf 972891882010476680)) (lf 1630363545429098538) (lf 3342703))) (node (node (node (lf 1368199) (lf 16643981323) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 9372063008604333998182) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 7969786155846221561878) (lf 6107619411) (lf 6107619411)) (lf 8523800631)) (node (node (lf 9731940489) (lf 15704342568) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 1103486373450989606) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 1071957877524906022) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 12416458901) (lf 12214730806) (lf 12416458901) (lf 12416458901)) (node (lf 11953868503918561476612) (lf 6272568599774962565128) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 6913024067) (lf 3342667)) (node (node (lf 1335331) (lf 9371900852629469298742) (lf 1335331) (lf 1335331)) (node (lf 8634004080183119200394) (lf 7453160222693544607756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906726117) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 9060614184) (lf 1106053) (lf 1106053)) (node (lf 1315106069256880132) (lf 9371972922318135263308) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121509793849485) (lf 972878683977744396) (lf 121509793849485) (lf 121509793849485)) (lf 131407411994831)) (node (node (lf 1206973497100812292) (lf 1008922874092453972) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228243499) (lf 1103472078054785036) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 8781415875692177211418) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521802424)) (node (node (lf 14161191059) (lf 1053965465221333032) (lf 14161191059) (lf 14161191059)) (node (lf 12819259547) (lf 134703463465030) (lf 12819259547) (lf 12819259547)) (node (lf 14832804045) (lf 909835988728627270) (lf 14832804045) (lf 14832804045)) (lf 3244321)) (node (node (lf 1269907) (lf 136353669906516) (lf 1269907) (lf 1269907)) (node (lf 12027664488512300269574) (lf 7969732104954111623176) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 61029808365607) (lf 3391835))) (node (node (node (lf 1089541) (lf 139649520484363) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 8486484176279750525014) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 6494019607249497178132) (lf 7449731143) (lf 7449731143)) (lf 974947)) (node (node (lf 647215) (lf 1026940568519524363) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1103478675795738646) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 909828290536620064) (lf 14430036119) (lf 14430036119)) (lf 3187075)) (node (node (lf 14295408773) (lf 15704883306) (lf 14295408773) (lf 14295408773)) (node (lf 140200551833775) (lf 1103496271471706186) (lf 140200551833775) (lf 140200551833775)) (lf 17114554527) (lf 3162411)) (node (node (lf 120957017686156) (lf 139652607492186) (lf 120957017686156) (lf 120957017686156)) (node (lf 1777863) (lf 936849886690279432) (lf 1777863) (lf 1777863)) (lf 135805726941383) (lf 3408231))) (node (node (node (lf 13221601413) (lf 15301640203) (lf 13221601413) (lf 13221601413)) (node (lf 1342097980609806346) (lf 8486529217773582450784) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12396716473473078771728) (lf 6125057705276382412822) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1728691)) (node (node (lf 7600842271574581133446) (lf 139646433361931) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499315) (lf 1103478676735262756) (lf 1499315) (lf 1499315)) (node (lf 16711885015) (lf 7010555472807673069606) (lf 16711885015) (lf 16711885015)) (lf 3178765)) (node (node (lf 7896026205551422750854) (lf 1117015864433901664) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624729795) (lf 5682263782215928414216) (lf 13624729795) (lf 13624729795)) (lf 15101305041) (lf 3227973)) (node (node (lf 1302679) (lf 15704391786) (lf 1302679) (lf 1302679)) (node (lf 99739700883462732043010058) (lf 6493920523659648335884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407546245347) (lf 3457393))) (node (node (node (lf 1188959098322862084) (lf 918834384642424839) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739125901) (lf 1103464381204840456) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 1071957876451164182) (lf 14295916739) (lf 14295916739)) (lf 16712130791)) (node (node (lf 10805715081) (lf 954875276826345512) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 1103496269055787046) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 855785096081817648) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293461)) (node (node (lf 14564139157) (lf 117661435084876) (lf 14564139157) (lf 14564139157)) (node (lf 15369543875) (lf 7674521149379438624776) (lf 15369543875) (lf 15369543875)) (lf 15369789635) (lf 3490125)) (node (node (lf 2886000675) (lf 963870383332311094) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 6272586616372495335436) (lf 1679437) (lf 1679437)) (lf 15906676909) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 1035927977370370102) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104516) (lf 828753600296828940) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 69826572574827)) (node (node (lf 1187977) (lf 1053942375476805643) (lf 1187977) (lf 1187977)) (node (lf 792728653582860428) (lf 1103475376321282056) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 828753601236353050) (lf 14698569923) (lf 14698569923)) (lf 17114783927)) (node (node (lf 14027202705) (lf 963886874261880872) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 1103490771766001706) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569883) (lf 972878686393663536) (lf 14698569883) (lf 14698569883)) (lf 3277079)) (node (node (lf 828750302433935496) (lf 128656551526476) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15369609413) (lf 6493947543058389352456) (lf 15369609413) (lf 15369609413)) (lf 15772442819) (lf 3342673))) (node (node (node (lf 1138823) (lf 1409163) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 8634040113371674230868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 6124994653782087483412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773452463)) (node (node (lf 13758505101) (lf 1144030862041055243) (lf 13758505101) (lf 13758505101)) (node (lf 11879702699) (lf 1103496267310956556) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 8781587012478017601562) (lf 48934106488855) (lf 48934106488855)) (lf 2089087)) (node (node (lf 14161240211) (lf 1144042956669141032) (lf 14161240211) (lf 14161240211)) (node (lf 12752076954) (lf 1103489673596534846) (lf 12752076954) (lf 12752076954)) (node (lf 17114603739) (lf 972888582535184458) (lf 17114603739) (lf 17114603739)) (lf 3309861)) (node (node (lf 10805797013) (lf 126458199326806) (lf 10805797013) (lf 10805797013)) (node (lf 13893165251) (lf 7969741112153366380552) (lf 13893165251) (lf 13893165251)) (lf 16040911075) (lf 3408225))) (node (node (node (lf 1409392645) (lf 14227767303) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 9371954913417183887446) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 7674638249566820237332) (lf 13893198023) (lf 13893198023)) (lf 679987)) (node (node (lf 1433745) (lf 1053965465221333003) (lf 1433745) (lf 1433745)) (node (lf 7583703057) (lf 1103500666028621846) (lf 7583703057) (lf 7583703057)) (node (lf 53332287348821) (lf 7674593222366639472676) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 47832447049751) (lf 981884785868357686) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926021586976) (lf 5460866824533992112136) (lf 175926021586976) (lf 175926021586976)) (lf 1144037465285902494) (lf 3326251)) (node (node (lf 2080595991) (lf 136354475212896) (lf 2080595991) (lf 2080595991)) (node (lf 14027366537) (lf 7674737322161552801800) (lf 14027366537) (lf 14027366537)) (lf 1892581) (lf 3441003))) (node (node (node (lf 1105927) (lf 15704342539) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 1035953266137808996) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085556881) (lf 6494019608349008805910) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 5435957261) (lf 13690830888) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1103492970386636836) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 8781442903887011250214) (lf 16711885013) (lf 16711885013)) (lf 3326221)) (node (node (lf 10805764233) (lf 116560447045686) (lf 10805764233) (lf 10805764233)) (node (lf 8338874188302428700867) (lf 7305577260705321746440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1013430876934635680) (lf 3227975)) (node (node (lf 1297089471455674384) (lf 139654620758136) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 120410282221763) (lf 7453151215494289850380) (lf 120410282221763) (lf 120410282221763)) (lf 131407411765419) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 1105960) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 8486457149184428113996) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 8781415867995595816972) (lf 114912724082885) (lf 114912724082885)) (lf 61030076833839)) (node (node (lf 352267) (lf 1144014369366392843) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 1103489669972656136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 7969741122048971030554) (lf 48933972254741) (lf 48933972254741)) (lf 2039929)) (node (node (lf 1812111379) (lf 1117009263874179112) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 1103490772168654896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 891817192172601406) (lf 15101305051) (lf 15101305051)) (lf 3195163)) (node (node (lf 972878685320429704) (lf 117661971955796) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15369543813) (lf 7969687068957837836296) (lf 15369543813) (lf 15369543813)) (lf 195719848542276) (lf 3490133))) (node (node (node (lf 1204363) (lf 117659287601163) (lf 1204363) (lf 1204363)) (node (lf 30239321546787) (lf 1008922872280514644) (lf 30239321546787) (lf 30239321546787)) (node (lf 8707854109071898083468) (lf 8781325800401094754324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1144045712696787118)) (node (node (lf 112711552835717) (lf 1053959967663112203) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 1103478675661520916) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419557713788950) (lf 828753601639006240) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 210015244632126)) (node (node (lf 1243039678052057092) (lf 13691617356) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4228309039) (lf 1103492972534120516) (lf 4228309039) (lf 4228309039)) (node (lf 15101255839) (lf 1071975470918910040) (lf 15101255839) (lf 15101255839)) (lf 3260711)) (node (node (lf 14832328845) (lf 139652339056726) (lf 14832328845) (lf 14832328845)) (node (lf 127008023044291) (lf 7305703361494888349704) (lf 127008023044291) (lf 127008023044291)) (lf 16040911047) (lf 3375461))) (node (node (node (lf 4630683653) (lf 14362001419) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 1117010363386036310) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 7674755343157132083220) (lf 16040714439) (lf 16040714439)) (lf 2007251)) (node (node (lf 1695883) (lf 1144037459110920203) (lf 1695883) (lf 1695883)) (node (lf 97318457409680) (lf 134702523744288) (lf 97318457409680) (lf 97318457409680)) (node (lf 1549291054346977364) (lf 7969786163542802956324) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3383707)) (node (node (lf 10256777044239291965446) (lf 963886880033259604) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5570601027) (lf 6493884492663606050824) (lf 5570601027) (lf 5570601027)) (lf 1843297) (lf 3359031)) (node (node (lf 10805829783) (lf 15301738596) (lf 10805829783) (lf 10805829783)) (node (lf 1777873) (lf 8781623031379431981064) (lf 1777873) (lf 1777873)) (lf 1925227) (lf 3244399))) (node (node (node (lf 581639) (lf 917515) (lf 581639) (lf 581639)) (node (lf 15772016811) (lf 1117018059967430756) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 7231916392896497319958) (lf 5839167571) (lf 5839167571)) (lf 8121147447)) (node (node (lf 3288604689) (lf 15033172008) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 1103475378334548006) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843417) (lf 909828290939273254) (lf 1843417) (lf 1843417)) (lf 3260687)) (node (node (lf 14563860617) (lf 125356540198966) (lf 14563860617) (lf 14563860617)) (node (lf 55531042021443) (lf 5682272789415183171592) (lf 55531042021443) (lf 55531042021443)) (lf 6778806339) (lf 3162443)) (node (node (lf 1843361) (lf 7896161326730020814902) (lf 1843361) (lf 1843361)) (node (lf 129206509461699) (lf 6124994649384040972300) (lf 129206509461699) (lf 129206509461699)) (lf 1071986469458493610) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 126452897726504) (lf 548883) (lf 548883)) (node (lf 55528088969221) (lf 963882477960216652) (lf 55528088969221) (lf 55528088969221)) (node (lf 121509793849541) (lf 891813890684928012) (lf 121509793849541) (lf 121509793849541)) (lf 110621361578709332299202606)) (node (node (lf 1400971) (lf 112157702848523) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 1103500665089097736) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 7453250302382673575962) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 25233924184)) (node (node (lf 5570256915) (lf 1053959967663112232) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 1103512762401538096) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 909834889216999492) (lf 15101305045) (lf 15101305045)) (lf 3326235)) (node (node (lf 1270064574753816586) (lf 126458065109076) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 125908377182341) (lf 6493974564656153624584) (lf 125908377182341) (lf 125908377182341)) (lf 15369543845) (lf 3227993))) (node (node (node (lf 1597587) (lf 128654404042763) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 9371981933915436531796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 6493947549655459119124) (lf 7449747535) (lf 7449747535)) (lf 202317723713616)) (node (node (lf 647185) (lf 1117010364661170262) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 1103500665894404116) (lf 16040452263) (lf 16040452263)) (node (lf 14430134423) (lf 7969786161343779700768) (lf 14430134423) (lf 14430134423)) (lf 17114718399)) (node (node (lf 14295408787) (lf 15033794656) (lf 14295408787) (lf 14295408787)) (node (lf 17114325175) (lf 1103496271203270726) (lf 17114325175) (lf 17114325175)) (lf 17114554583) (lf 3424553)) (node (node (lf 120957017735316) (lf 128657491050586) (lf 120957017735316) (lf 120957017735316)) (node (lf 13356277897) (lf 8781442887394336833544) (lf 13356277897) (lf 13356277897)) (lf 15503777959) (lf 3506533))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (node (lf 1333091880732508196) (lf 1008926170815397978) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 62128917192781) (lf 6493947550754970746902) (lf 62128917192781) (lf 62128917192781)) (lf 2023603)) (node (node (lf 1433759) (lf 128650377510923) (lf 1433759) (lf 1433759)) (node (lf 3691405347) (lf 1103500666699710496) (lf 3691405347) (lf 3691405347)) (node (lf 14564384981) (lf 7969930278730879074340) (lf 14564384981) (lf 14564384981)) (lf 3260681)) (node (node (lf 14429708439) (lf 117659287814230) (lf 14429708439) (lf 14429708439)) (node (lf 13624713411) (lf 7674476113383164837896) (lf 13624713411) (lf 13624713411)) (lf 193520556703776) (lf 3522881)) (node (node (lf 12819095707) (lf 15435956326) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 6051198665889813790732) (lf 1663051) (lf 1663051)) (lf 1630363545428901930) (lf 3375473))) (node (node (node (lf 1630343) (lf 16644137080) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1144042956669190250) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 8781442895090918227990) (lf 6107586579) (lf 6107586579)) (lf 7986798679)) (node (node (lf 10805715085) (lf 917544) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 1103489671985922086) (lf 105015777091751) (lf 105015777091751)) (node (lf 190221619183690) (lf 7969930279830390702118) (lf 190221619183690) (lf 190221619183690)) (lf 3195157)) (node (node (lf 14563942549) (lf 136351656640566) (lf 14563942549) (lf 14563942549)) (node (lf 11953940561512599404548) (lf 6493929528659879837704) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 6913024035) (lf 3375437)) (node (node (lf 2617548835) (lf 8043744286519220420662) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478226456714) (lf 7674521151578461880332) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 15906726093) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 139647037456424) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 8634112166567665778764) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871693) (lf 7453340366678639755276) (lf 130305886871693) (lf 130305886871693)) (lf 131407411994799)) (node (node (lf 9887797105876965343236) (lf 1026937269984591883) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 1103473177566429196) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 7231916395095520575514) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007277)) (node (node (lf 10403111059) (lf 1117015860944044072) (lf 10403111059) (lf 10403111059)) (node (lf 12819194011) (lf 134703731900490) (lf 12819194011) (lf 12819194011)) (node (lf 1810645) (lf 936857586492899398) (lf 1810645) (lf 1810645)) (lf 3277089)) (node (node (lf 14698111123) (lf 139652204838996) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 6494001586253917896712) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 61029808136231) (lf 3440987))) (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 981902374027870294) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448523) (lf 7674611227969055965204) (lf 14027448523) (lf 14027448523)) (lf 974931)) (node (node (lf 81605370723245044590002182) (lf 1053962166686400523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719401) (lf 134702523662358) (lf 3288719401) (lf 3288719401)) (node (lf 16577650839) (lf 972878685319921696) (lf 16577650839) (lf 16577650839)) (lf 3195139)) (node (node (lf 14295408773) (lf 1409136) (lf 14295408773) (lf 14295408773)) (node (lf 1144019320927797406) (lf 1103512764146368586) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 17114521807) (lf 3195179)) (node (node (lf 1302559) (lf 125359358771296) (lf 1302559) (lf 1302559)) (node (lf 14564253833) (lf 972878683709308936) (lf 14564253833) (lf 14564253833)) (lf 131407143297191) (lf 3424615))) (node (node (node (lf 11074183301) (lf 15436144742) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 9371972933313251541088) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448525) (lf 6493992586751244533782) (lf 14027448525) (lf 14027448525)) (lf 1108019663920054450)) (node (node (lf 1187857) (lf 1409064) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 134702523777060) (lf 12282388643) (lf 12282388643)) (node (lf 1777879) (lf 7305703377987562766374) (lf 1777879) (lf 1777879)) (lf 3195149)) (node (node (lf 10805764245) (lf 125355869208676) (lf 10805764245) (lf 10805764245)) (node (lf 14161600707) (lf 6124985639985762959368) (lf 14161600707) (lf 14161600707)) (lf 15101272273) (lf 3260741)) (node (node (lf 1564831) (lf 136355146301546) (lf 1564831) (lf 1564831)) (node (lf 99740291179273090748661770) (lf 828743704692031500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407546245323) (lf 3482023))) (node (node (node (lf 9740061023700435124228) (lf 918834384642424843) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 1103466580228128776) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 828750302701420570) (lf 14295916691) (lf 14295916691)) (lf 16712130775)) (node (node (lf 11879456905) (lf 981896874993221672) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669463) (lf 1103500667102363686) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558295504352788506) (lf 882806693846089776) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326229)) (node (node (lf 12416458889) (lf 119860458373196) (lf 12416458889) (lf 12416458889)) (node (lf 117111747289283) (lf 7969669054559328321544) (lf 117111747289283) (lf 117111747289283)) (lf 15369789603) (lf 3178833)) (node (node (lf 11208532131) (lf 9371909859828724056118) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 6493947545257412608012) (lf 44535388921925) (lf 44535388921925)) (lf 15906480301) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 9371981917422762115126) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104460) (lf 7674593209172499939340) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 69826572574823)) (node (node (lf 1138699) (lf 100064618741814) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 1103478674856214536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 7231871359099246788634) (lf 14698569875) (lf 14698569875)) (lf 16577781975)) (node (node (lf 7674638256168252833928) (lf 1008922871206674472) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135801968320663) (lf 134702523875376) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698504347) (lf 1071957878195994672) (lf 14698504347) (lf 14698504347)) (lf 3293463)) (node (node (lf 972865490509791368) (lf 13691125836) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 13758931077) (lf 7231817306008113594376) (lf 13758931077) (lf 13758931077)) (lf 15772442787) (lf 3391829))) (node (node (node (lf 1204359) (lf 100067101294603) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 963886876006727764) (lf 125355399856260) (lf 125355399856260)) (node (lf 8117504253868195217548) (lf 6272568606372032331796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144045712696983758)) (node (node (lf 112711552868493) (lf 981902375571374166) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 1103512759985618956) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 6125057710773940551712) (lf 47834326425623) (lf 47834326425623)) (lf 210015244697710)) (node (node (lf 7748434236364146507923) (lf 139646433361960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11946770586) (lf 1103490773108179006) (lf 11946770586) (lf 11946770586)) (node (lf 15101288607) (lf 1071967774337515594) (lf 15101288607) (lf 15101288607)) (lf 3162407)) (node (node (lf 10805797005) (lf 128657222615126) (lf 10805797005) (lf 10805797005)) (node (lf 14430036163) (lf 6494019600652427411464) (lf 14430036163) (lf 14430036163)) (lf 15504007367) (lf 3440993))) (node (node (node (lf 2483134469) (lf 14228185172) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1035945569556414550) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695947) (lf 7969786154746709934100) (lf 1695947) (lf 1695947)) (lf 1666396739890462770)) (node (node (lf 1695889) (lf 123154362925152) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795094032) (lf 1103472079396962336) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882133) (lf 7969741127546529169444) (lf 66526426882133) (lf 66526426882133)) (lf 3350935)) (node (node (lf 10256632915856606773254) (lf 954875282731991116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1597507) (lf 5534653800828964536328) (lf 1597507) (lf 1597507)) (lf 1144037465285836958) (lf 3211569)) (node (node (lf 4228112411) (lf 139653010145376) (lf 4228112411) (lf 4228112411)) (node (lf 1777861) (lf 8781541966586139164680) (lf 1777861) (lf 1777861)) (lf 2040039) (lf 3457387))) (node (node (node (lf 73735) (lf 15704612970) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 9371981942711529554020) (lf 11611234467) (lf 11611234467)) (node (lf 15101206673) (lf 7674611229068567592982) (lf 15101206673) (lf 15101206673)) (lf 8523817079)) (node (node (lf 2214731785) (lf 14227767336) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 1103496268921569316) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777877) (lf 855785095410728998) (lf 1777877) (lf 1777877)) (lf 3162383)) (node (node (lf 12416458903) (lf 117659958689846) (lf 12416458903) (lf 12416458903)) (node (lf 1613893) (lf 7453151213295266594824) (lf 1613893) (lf 1613893)) (lf 1859683) (lf 3260743)) (node (node (lf 1319071) (lf 7822338321638029361206) (lf 1319071) (lf 1319071)) (node (lf 129206375243971) (lf 7674512144379207122956) (lf 129206375243971) (lf 129206375243971)) (lf 129207851638955) (lf 3424627)))) (node (node (node (node (lf 286731) (lf 1138728) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 8634031101774372962380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301387) (lf 828759097855049740) (lf 121510062301387) (lf 121510062301387)) (lf 69826438291503)) (node (node (lf 614411) (lf 981896874993221643) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1103490769484300296) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 8781397861293667696666) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 206716307161176)) (node (node (lf 3422724115) (lf 1144030862041055272) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 1103492971191943216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 972881985465417790) (lf 14832853205) (lf 14832853205)) (lf 3244315)) (node (node (lf 972878685320413320) (lf 119860995244116) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125908377247941) (lf 8781343808202534502408) (lf 125908377247941) (lf 125908377247941)) (lf 195719848542244) (lf 3359063))) (node (node (node (lf 1335435) (lf 119858310889483) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 9371954912317672259668) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 6051225691885624573972) (lf 1695823) (lf 1695823)) (lf 1144045712428351662)) (node (node (lf 13758734477) (lf 117656804786262) (lf 13758734477) (lf 13758734477)) (node (lf 12819226795) (lf 134702523645972) (lf 12819226795) (lf 12819226795)) (node (lf 14564384967) (lf 7674593220167616217120) (lf 14564384967) (lf 14564384967)) (lf 17114783983)) (node (node (lf 151738241949700) (lf 14228488276) (lf 151738241949700) (lf 151738241949700)) (node (lf 8523341879) (lf 1103496271069052996) (lf 8523341879) (lf 8523341879)) (node (lf 17114603727) (lf 7969930297422576746566) (lf 17114603727) (lf 17114603727)) (lf 3309863)) (node (node (lf 10805747853) (lf 123159932829786) (lf 10805747853) (lf 10805747853)) (node (lf 8486466157489704943750) (lf 7453277314084833198088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911015) (lf 3391845))) (node (node (node (lf 4630814725) (lf 14362435670) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 1144031961552912470) (lf 22542605918217) (lf 22542605918217)) (node (lf 1958095) (lf 8781559987581718446100) (lf 1958095) (lf 1958095)) (lf 2007219)) (node (node (lf 1302663) (lf 1053967664244621323) (lf 1302663) (lf 1302663)) (node (lf 11879694480) (lf 1103486373048336416) (lf 11879694480) (lf 11879694480)) (node (lf 1549304248486510676) (lf 882806693040783396) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3178761)) (node (node (lf 84023517546408279781031942) (lf 1008922876307046484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 7231754255613330292744) (lf 5033746499) (lf 5033746499)) (lf 53332287299617) (lf 3408183)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (node (lf 1712265) (lf 5534689831825006821388) (lf 1712265) (lf 1712265)) (lf 61030076604459) (lf 3285391))) (node (node (node (lf 1122439) (lf 1138800) (lf 1122439) (lf 1122439)) (node (lf 15771984035) (lf 1144039658134306916) (lf 15771984035) (lf 15771984035)) (node (lf 6107603027) (lf 7305703369191469744150) (lf 6107603027) (lf 6107603027)) (lf 8523800679)) (node (node (lf 5436088337) (lf 15301640232) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503480342) (lf 1103478676869480486) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711950553) (lf 936849888703545382) (lf 16711950553) (lf 16711950553)) (lf 3293455)) (node (node (lf 14564139159) (lf 126456051843126) (lf 14564139159) (lf 14564139159)) (node (lf 55531042086981) (lf 6051207670890045292552) (lf 55531042086981) (lf 55531042086981)) (lf 6778806307) (lf 3195211)) (node (node (lf 15100813457) (lf 8265096208204882935862) (lf 15100813457) (lf 15100813457)) (node (lf 129207314768067) (lf 6272568601973985820684) (lf 129207314768067) (lf 129207314768067)) (lf 1062978719843958954) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 126453166161960) (lf 548899) (lf 548899)) (node (lf 1315073083908046852) (lf 8486529206778466173004) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 130305886871749) (lf 909828289194442764) (lf 130305886871749) (lf 130305886871749)) (lf 110621361574202983892762670)) (node (node (lf 1663115) (lf 1144026463994478603) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 1103512759717183496) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 7674611231267590848538) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130745)) (node (node (lf 10134659219) (lf 1117010363385823272) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 134702926594110) (lf 16644513974) (lf 16644513974)) (node (lf 15101305037) (lf 936856486981271620) (lf 15101305037) (lf 15101305037)) (lf 3178785)) (node (node (lf 10404368998033136959498) (lf 128657088397396) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412670172895966150788) (lf 6493992579054663139336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9003074083391570215076) (lf 3277145))) (node (node (node (lf 1597603) (lf 136350985674872) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 9371999948313946046548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 7674539170375017906196) (lf 5302214727) (lf 5302214727)) (lf 202317723713584)) (node (node (lf 385055) (lf 1144031961552699403) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 1103469879702585366) (lf 16040583343) (lf 16040583343)) (node (lf 118211661586583) (lf 855785095008075808) (lf 118211661586583) (lf 118211661586583)) (lf 140204243271870)) (node (node (lf 1220741) (lf 15302230116) (lf 1220741) (lf 1220741)) (node (lf 17114325167) (lf 1103500669249847366) (lf 17114325167) (lf 17114325167)) (lf 14698602655) (lf 3457321)) (node (node (lf 120957017735308) (lf 14630649946) (lf 120957017735308) (lf 120957017735308)) (node (lf 1712327) (lf 855785093397463048) (lf 1712327) (lf 1712327)) (lf 131407143526599) (lf 3539301))) (node (node (node (lf 10000375941) (lf 15033171979) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732508168) (lf 1026940569324912730) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12396644407632502292496) (lf 6493974572352735019030) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1859795)) (node (node (lf 1695903) (lf 1144042956669141003) (lf 1695903) (lf 1695903)) (node (lf 3691405331) (lf 1103473179177041956) (lf 3691405331) (lf 3691405331)) (node (lf 15101272279) (lf 828755801064947750) (lf 15101272279) (lf 15101272279)) (lf 3293449)) (node (node (lf 14429905047) (lf 119858311069786) (lf 14429905047) (lf 14429905047)) (node (lf 14161584323) (lf 8781280757807751200776) (lf 14161584323) (lf 14161584323)) (lf 1585320401054597152) (lf 3547567)) (node (node (lf 1302683) (lf 136354877866086) (lf 1302683) (lf 1302683)) (node (lf 50033081294923) (lf 6124985642184786214924) (lf 50033081294923) (lf 50033081294923)) (lf 1630361895557480490) (lf 3408241))) (node (node (node (lf 1122313) (lf 17046757502) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1103458883646619656) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 855785094336987158) (lf 14430150867) (lf 14430150867)) (lf 7986798647)) (node (node (lf 11879456909) (lf 16643981352) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 1103490771497566246) (lf 105015777091735) (lf 105015777091735)) (node (lf 190221619183642) (lf 936849888971980842) (lf 190221619183642) (lf 190221619183642)) (lf 3227925)) (node (node (lf 12416360585) (lf 139650191573046) (lf 12416360585) (lf 12416360585)) (node (lf 13758931139) (lf 7231799291609604079624) (lf 13758931139) (lf 13758931139)) (lf 15504023779) (lf 3391821)) (node (node (lf 2885984291) (lf 8265105215404137693238) (lf 2885984291) (lf 2885984291)) (node (lf 8634058123378647646346) (lf 8781325796003048243212) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15906726061) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 1409031) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 1035940071998275660) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 7674755338759085572108) (lf 114912724033677) (lf 114912724033677)) (lf 140203773485263)) (node (node (lf 9887797105876965343236) (lf 1053958868151468043) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243495) (lf 1103478675124649996) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 7453277323980437848090) (lf 1761367) (lf 1761367)) (lf 2007261)) (node (node (lf 12013723795) (lf 1053968763756265512) (lf 12013723795) (lf 12013723795)) (node (lf 12013887643) (lf 134704134553680) (lf 12013887643) (lf 12013887643)) (node (lf 1810637) (lf 972886383511928902) (lf 1810637) (lf 1810637)) (lf 3326241)) (node (node (lf 1794203) (lf 119861129461846) (lf 1794203) (lf 1794203)) (node (lf 12027736550504384708614) (lf 828753600028393480) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13208400242012121219142) (lf 3473755))) (node (node (node (lf 1409359877) (lf 13690830855) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 9371927891819419615318) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448519) (lf 8781415872393642328084) (lf 14027448519) (lf 14027448519)) (lf 974899)) (node (node (lf 1187979) (lf 119854284357643) (lf 1187979) (lf 1187979)) (node (lf 62125695688745) (lf 1103486372377247766) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116066455) (lf 6494001601647080685604) (lf 135804116066455) (lf 135804116066455)) (lf 3227907)) (node (node (lf 1237015) (lf 16644407416) (lf 1237015) (lf 1237015)) (node (lf 516145) (lf 1103500669920936016) (lf 516145) (lf 516145)) (lf 17114521759) (lf 3244331)) (node (node (lf 2214846491) (lf 126458870415456) (lf 2214846491) (lf 2214846491)) (node (lf 1630345) (lf 1071957875511640072) (lf 1630345) (lf 1630345)) (lf 135805189808295) (lf 3457383))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966160039946) (lf 9371981940512506298464) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 15101206735) (lf 6272640665065582018582) (lf 15101206735) (lf 15101206735)) (lf 2040053)) (node (node (lf 1140957193) (lf 117659287601192) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1103486373316771876) (lf 12282388627) (lf 12282388627)) (node (lf 16711885015) (lf 7453277330577507614758) (lf 16711885015) (lf 16711885015)) (lf 3244301)) (node (node (lf 10134659209) (lf 1144039661221429348) (lf 10134659209) (lf 10134659209)) (node (lf 15235342531) (lf 6272559592575707807752) (lf 15235342531) (lf 15235342531)) (lf 15101272225) (lf 3342661)) (node (node (lf 1318945) (lf 139653681234026) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385855918090) (lf 7010429357724455305228) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 130307900334283) (lf 3506545))) (node (node (node (lf 1188972292462395396) (lf 963870384875814966) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304007577765) (lf 1103469878763061256) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 7453205266386399789082) (lf 14698602707) (lf 14698602707)) (lf 16712130743)) (node (node (lf 14026940553) (lf 1035940071326973992) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841255) (lf 1103512761730449446) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853195) (lf 891813893100847152) (lf 14832853195) (lf 14832853195)) (lf 3162391)) (node (node (lf 14563942537) (lf 123158993305676) (lf 14563942537) (lf 14563942537)) (node (lf 125907840311491) (lf 8781325793804024987656) (lf 125907840311491) (lf 125907840311491)) (lf 15772475619) (lf 3211601)) (node (node (lf 11476967587) (lf 8486511180285328752694) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 7453178237092054122508) (lf 44535388921869) (lf 44535388921869)) (lf 1067481769849749676) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p29892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fc7374e1580e638526c3c0951b0d0fc604b83f081630244058424380e6090a1f9c09707e50fde04b83f6849701cc125424780e6091a122c07304890926039824884e3025413844978cc6125a0adc07102b5165e3308596893b198c24e44998cc6126224ac6630929126e331849a8d37197c34d4d3580e634d2737c08b021a064a736c585007138060748e009cd717e43514d618ac23582385c111038a022c36787f90e16064a1d7c075075d39a62a385491ccf11fc28547418bee0a22388c7410e211dce3a987729ccb1b6c731c7f90e15398608581469cbf024c0eb8e509cbb07f472dc2b51c9301cc7244e59839a036a72bc1fd044d39560a8812682ab0554260473d87561302376c73d04c102f637680bc9ca713b42b2443f820a10fc06d4e51820a1b1e22080da813f1b1c04f4e4f85560b3a37cc7cf0df1393631984589c9703e40dd4e498b5e0912723c08d1c0539163b086ce8d8b019c04786c51c6d390e3f287ba9c5b0d3c7164de99bd202f26e2c2991b8937b63b1876f8ff61dba373c095054a036a1fac09707e901f603380bd0dce1fe4367807d000e08a2493c067124d1d9605e8ded02911bae05e86e70dd61fe43f486cf0eca249e03d80090735248e07b8e4087f3025c1fc49219242248c30589269c8301cc15380da9c7f071c0458e3e8e5f0b9c3974e3f822238f61738e029c77031c1674e319c620fe271cc6d30e7d38de2188067069e0e7271ac067073938ce3be84589c6300ac06d46f18de202f2717c067029138b62e783e09c571b4c3c04e298dce02f2114c22904691f963fe87e50c8d389e033824f008201e26f9cde30101374e073825105261cbe0338df30f461cbc1198013000e374a6f9c0670dae1c1c6f94de99bd208e2712c7030e1d1d0e3d187428eb71fa43ad4e2383fe0a223b5c7530ed51b1e36380bc9c43016413b8e1f83fe0882374c6e90179376605e8dd9032538760fe8de09c37019c06f809b00f6386636986de9b7f01cc6df4e1788de123a12dc08d04b51cde6db82558fe61f7439b82548e831f3c3a046e38e861e8c3714e15854e090a709c7dd0e6d370e05e8dc300f536fe1538dbe9c2336042a94e0f90061e6e3fe879a9c1b154c6c086928fdf1fc43f746ef8dde02f23c3c7fd0f0d382e33886aa8fff20043ff8daa8deb1bd43fd86d09c13110c06d4dd7889e151a39ec0bd1bae1cf239dc7f90e75381e2ae84c09c0b07ec2ce823a8e571fa439546d38fd21b4a700c06b04a23802701c069017a37b40a74e01807e01e236ec7fb0db937d651687ac84bb023403581fb1bea09743948deb8ff61cf26f4cdeb0e551c9e0358df48d8f1b9c3fc86da8d8b1dac05e86c70de11aee393872f0d761b1436787691bd137fe37580bc9bd337a403e4dfd817a0e743758dfb8fd21d926fcc72f0f461da26fbc4470a9537d60fd82349be701e400281469be3025c6f7c43d01b51b0e36180bc8e071fa43814ded8e0637ae3f486ea8d871b0c37647498d8a1d226f4c00907391bfe3fc86fe9bcf01a402080e71bcb01e46f1c0bd1b87370c3674de1856601cc17a82428e0b1f3c38846c38d861c140a34dcf9b9e1c9a6efc1c5028d37762e282269bb71fe4393470d8ff61c323b0c7f90ec137663868dd78ff61ba26eac71703c91cb638287cf0e59374e0a380791ba31bfc6e7c7f90d9d373638c8dcb8ff61bd26b4c0971ad13726362872e9b8f200c3e1c7fd0f8508a639780bd0d8a1bba111c223004208a26e2c1fb0465370e3fc86e69b8301cc1598dbf83fa090a3edc8070c6e1b2636487da9b7b199c6d486a89b77008c01b82209b73112c2a54a438cce290a6dbc6670d211b363ff86cd0fd61a426dac6630706146c24a4db3840e082432e46cb89221e3434986cb0fe936a66d487fe9b63055c1874daf814a10b26d6c6690d1d36ae33386aa9b531b343f586929b4f03642a44da58cce1a4a6d1c2c30c6d36866b580389b3f0b0c4ae4d9d83fe01641124d9b8ce61aaa3a6c8010e9936660ef8d97827206d26cac47309ed364e331847709aa147409c84969b2311bc2484d8f8a221a8a3f3c7e70c8d1e263f887889b1b19e435b479990021e623c7c8010f1d362e191832505c209c26c4c51f014a07bc0db4d87855a09c26c2c6a70c6a1ffc40087d49b071a3c2a88d818fde1fc43d34d7f88da123a6bec20103fe0c9a6bdc323064e02540ff82af04e135e625d84b3024d354e1ad8d529aef025c222835b07f135d622581db0976150a000c009000a000421984a5073605246b9c7671ae31f3c38245b18b4e16c432e4d6f83b612f42a0868502b535b606680d3007135ae10082030cb935a622383f89acf19e433e85409acb113c06d411b823612226b1c517085135862208d5f83a2150a6aec5170859356e2fe86a29ab3197c33c869a9aaf04041674d55855618ba6a9c097088a0fc26a7c55b0d45151604b83551a9d15062a280d70a8135460e885610882151a6a7c40d087a0fc26a6c5fd0c9a352e28f86a29a930f642ea4d478d22163c6a2c7ed0f5f1ff43d74d438c9a17f46a0c5170d4534fe1ec84fa9a7b046c09281b488bf117c23380da9a77199c2e0860114871a4435487eb145b20043ff4a27944e28b42638a42944f13242658a269a7319b43494d3788f611f401c4d35840a0ab41254d3388e613d2698c22f04a9) (ReplayFast.packedGroup 6 0x7dc12d4b6196c230a46228bdb189230ec61a8067011200f421a829d038a370a7cbc6890cb93e565f88ed518d93e4e06380c50d6a18b27c8c29103ee09827c7c1d3023a056a7c6c5d31f170cac12c83209f131e84404879f0f7e18142e8863b0d4d3e1e18d8ebe85a303dc05842cb85a203141654f8585b60c827c1c51f015e06ea7c0c6070c6d3dfe1178ce69efb15a42c74f7b88da13142484f798f2e1eb27b9c46d1ee53dde2b487af0b1d3dd670585530f5220227b9c4c51c1612443c488049ee314543514f6f8a2a12527b6c6050d513dae1b384089ed3146474c4f67855e0cf27b2c47909293d8e227862e9ec317ec3514f5f8b1a1ec43e24f5d8bee1a8a7adc6c90c713d6607c80b09eaf143c23c84969eab1e1c3d7858d0c82123a7a9c36f08113d4623c849a9e9f067c0dc4f419e8217527a6c38909393d2e23b84969e930e3c2cb4f4784d60c9a2eac6050ba93d162bc85e89e87193c3514f418f461dd279fc7a50aa13cf61c2842c9e771fb43494e6b8cc239aa3d3c7a50f4e1e1c3f784910c7a1a4a79cc3670b1915f62be857b007107be2658491091e04a41b381bb085a077c228855683d307bc0f480da9e6f04e424b4f3584d617aa799c26b06413cc63bc879e9e5f023c0448f289e5b023c0468f229e571fbc3e24f2988aa101a793cd951e4b1e743f786929e4715ac2eb4f2188de13ea78fc06b0ed237ec6e48dff001e08d278ec09101ea036a78dc01f04413c66288850a9c87390c2d04d5d87ea0fe41aa8d5c9e2f01741134f158dba1d8a789c0eb01be03a46084f11873a391403c4f0f8896072c259850503de150a786c1d102061b1a785c661044d3c262bf85e89e0f14640dd4f0580860e74781ce4500f53c0615584430c553bfe2fe842a9d57026c75581e49dfb16541cb83c70a1e125a77dc15b0962063a750c0e500923a82754c5f31d513be636780789cdb010403c45bb8b0e39b22dbc5b70b76197277bc6a50a953bd628d8ef38cc61a8a778c09103710d7e28e86a286bb0d7c1ae865c9ddf023414d8dd88ddb023414d86ec9ddb373c11a4eeb85523b7a774c24f00fd39e623b849485030a0473c4ee788de13d2772cd711dc71b5403d4ee183ea389c6e782329dbf04141674edd88960eba76dcea30e353b6603881d901b53b5e07b82ce9cfb0a6473e4ed5807a100c769c07b1da3386404e4ecf8db21e1422d4ecd807a01ea765c00500f53b262fa85ee9d8f0f440c44e5980e23962762c2a9059d3b0e12d8ea30e7d3b06020807a9d7f0cf475ec2db064d3aee15481dd1ca13ae60ee8d649d6f15fc2f74eb589a611dc6da4eb38a9e115a758c34907353abe3a987309d5b045c0ad4eab8dba1c62748c44f1d21359615b8d649d5315e42f74ea78dee1b7a752ce63032d1c460fd87109d471b4c03d4ea18806027274fc54f03c93a760a4872d047500660a48d7100313a6e3d586f10d9e1dac74d4e7f83f60a4473f4e9b80f200241cd4e998cbe1a8a747c0ef1d1d38ce3d58e329d2f0adc3174e95891a04b2749cd7d04413a4615b86b50c5d3a3e2a78dd58f563752388c10d0e213a360a48e8b9c4a065a744c6f900313a1e1a983ae9cfb07ec73e4e85893e16641d7471183261c441304e8385061a8a6f4c0e91bd13a066e486d7010139fe70086cf1cfb1cec130472383f60a4402582610e7e1c8c10b4e7b86920e7273cc421016139de022809a9ceb17d43514e738d6a0adc19e4e4d8136393436d4e718f3213d2730c6d30101393639d825e9c7f03e420f80b09c6b1b8c1304e2f807a1f8a1acc359007138b60d886a29c530d641ab865c9c37016414184230161381603c8dd11bbd37a6319843508b1379e0748291008207dc130873f1ba71b4c03c43118f521542184c3090caa0c426b7cdf90739027e044809e845301ac114480180d637a23fec0f11c991b1621b86c48d7701b435d47fb8382379a3fcc0eb08ad1fc60478e2c8fd30a7c71f47e780da38123f1c0891c351f760e08e60887f01d421f47d3838238ba3e8c1c11ba51f3e2198e3484bb0a6412e47cb80e235ba03cc06700f101fe033807e80f7019c03d408180ce02020c9c08b032508ce03582328143022405041978116065a1cfc06d073d0e76036839c8137022404d43dd811e0f721cdc06d07350e8e03683a2874301b41d0423780d608da11dc06b047508d60358234847301ac11c414f80d2053a0a4c0690291052e034814a829b01a40a6414780d2051a1edc08f07b50f7e04783de813b022404e47c788aa1012130c08d04c10f8604783e084bf023412f4195811606523e0c7f10fcd1ef63f887bc8f231fc43c847518fe21d4239ac7f10e691ec63f887b08eef1ff43bb46bf8fd21afa3cac7e90f291c8e3f487228def1fa437b47ab8ff238a235cc7f90d711db63fc87ca8eaf1fe43b647558eae1d5239cc7570e711ea63d587a88f431eac3d0478d8f561e323bdc7ab0ef51efe3ee87c68f731f743df47798fba1de23d9c7dd0f65191e40086468f4720043e0479790021ee23a9c7530fa51e163a987848ebf1d4c3af42d98f460b623acc7a30fa11c963d187248e971f3c3cb471d8f9e1c7235ec7fb0d791c863fd87588d831fec39046478fc6191a16cc74b05b1006636080188d7f1afc00c46bd8d7a006235cc6b9003137160358dc49bbf04440348dde9cdf)) (q (ReplayFast.packedGroup 6 0x166c32c844b00ea1d1c37a88430142127c0e7844b00ea1d1c1728e7316b22d7c64b8b6696bf325c0e2811102921c043b78deb16be2dac14e85cf08722e325accc9716ce0ffc2008b6907622d8a050c1cf089601d43a38b7916fa2d645bf8b7316da01140868bf116f62fd4050840116ed2fd636f86f7025a12345bbc3b116ed2fc621c85cf053a03941ff809d0db61cec3ab8b8d87ba005c1304b6f81be00f404d48439c5e0452391c1730cb6060432a8167039e0c6c26080750896036c0dc851f10850656074807a822b0654391811496c307ec5a4c5cf04c11f8e0268e948e8f025415780da8e47127c388c11119151bd66bb8d53084317d42f5434d81d601ea0cac11505ca196c0c0865502ce097c260817302fa0b840ca82b30485065618c82e5039e0c6c739807508960d342cd8421055206522cdc51303710d3617082e30632073c18d80750896024478e828f05520cdc1a68b6f0076016c37a859b16b62e0c5c68b81170e042c0fd848d04b61cfc37b812c8b37112c2cd8c0a8c27094c6f3459b81d202445fa85cd0c2630c4085859a8c2709443888e7f0c26324a388cc331bce30ba309c0e904a201e43688dcb021639fc30946f580ea112c78e828f012201a46488b85190630d464e8c81011a07ec085824f00fe1b3c39d86b904c20d2c2e68bf5193d184e096848d1931166e01f8c8d190e15ce246857300f510865fd8bfd17a22d246018bf9188a39fa0cac2e5039e39cc32c849f01b60c6418d80970be20654176c10b02222f420cac09719162fec601861317fd045617281cf0cb6060432a81671ce6097c2608075089605cc32c8115032a0bb45fb8bf10552036c18c874685db097c32a865b0302059c2608075089605f40e78f1d05522dd417680eb084231c22b9c6f5025910862b081b10c9e1a8c2108468869b0164327865b0caa35ac04881cf05c62dba176c1670caa196c0c084c100ea073c2258f1d05520acc630817d16ea06c41a6803f055e319414782d306560bb408681a718a90d3632a864f0cb6093c62e8d6b00b23a0c11042ed811a07ec03580790d9e376c35c87270ae619dc176874f07661f941a68c6c832b073c6148bcf05523c7208ac2e50cb6060432a816704be130403a844b02e605f4391828f05660abc0ca8c25179e309c5ac825101d20b940e78e73185a193c169832b034e06c461081150b361a8a08ac079022a1b422cdc0410086308c70d8c2a822b02340fd806b00f21b3c6ed87270cee166c176874f0fca045435e834d076630aa0cac2e504be05cc0b3865b03021954260844b00ea1c8c15782b3051e032c0e78e7302fa0c6c17182e1032a0cdc5b080b301d22dcc5b68b71186e1c42391c1cf1ce6196418c87e2832b0b84171831b0632195432d818102ce130403a844b02e605f432c81cf0fc6032c14782b3066e2d845b7803b0e4631a45b98c5318be043461f8e010a8e1b3c2798e63032930fe2a6856118ce18cc21a8c3d9d9e01ea391c65b0caa13045b78c370e452dbe03a844b00720d6c60547238076016461e873f0da601ec5b88b6f049a1c8a61ec2611f2207ec62d4c378caa196c260844b0b9a2fd4605c1ed1815303635e86d0981706c47344bf580ea112c1ad83f317e702ac01c4b61968e2fdc5f78bed1c0207ec367873b04c217342e78bf31aee13fc0dc47e3839e3c7406d8bf70e8f2fbc04b85f117e6184e2e7886684bf196c0c0865502ce13040b9817d093e073c17280bf018a037408180f502020cf435285350d6a0c6418d82e305c22d8412f8747179e2fbc5a38bf517ee0a4463a8633086a1b3c3b686130b9a173c6bb8bf28e8f1d1c0228c0b0fc62dca605c045052239342e68d7718162dfc2e78b789817011403d8c018da21b7404d4747984e2d64148803d00f61b3c39d825b03f6090c612425f893e0b943a38c0b0112300461e8c3718a20a440e2811102921d9438084391bd6097c6264c01811230346198c3f038a044414b8c00981b02241488c0d16b600f403d86cf0dae1cec3a48c8f048630c2606c1c5022205243b28701086a10c46f58c4f04bf097c2e68d7698172f645f58bd117ce023414881c50222300621a87648e8f127c0858747180230346058bfb052e10d404581c50ec93006085808d052230040e281490eca35c436a8c7516aa10d45ab4c75807e01ea600c29116923004601803f00f618cc21a86cf0eda184c622c5cd0b9e35dc5ff4747893e0b946228c75192e2e0c5c782910c6610d465087451bd61d4c3a38615058e166411782451701328612d81fb04862e023b2c0690ec9325e0858c8b838a064c712814898eb01140858c8b1715311624f8c751889322e0e281931cca026a622cc45194a325c645829703f6380464dce3904b531160228c449917090c6454c75808a042c03d86cf0dae1b6439d86ff0e921e140a480b7038a323c1218c74991f09446448c9b03f6096a644c633058d31d66478de907f60ffc6a98c88987701842ca822696c32d8461d8b8517622dd45da8ba7011604340e28069086a0a746ec4c3b807e01ec3678e6318763244632810d038a064a622c10b038a3a8c3878192987701d439d8c4518ea0a7461d8c711f2a31741a98c4980c200e2622c76d0dfe1cec0858149016e02e40e28ca1188a098430b81fb0b32092c6414c458b9a173c6bb8c9e9877) (ReplayFast.packedGroup 6 0xc4a7ecc071030d3f5e32b849a9fab0b9c3e84b6b8fe61a525aecb5d0b3a2daa7e9c6070b3d3f46303832f17053f3e33586929f9b07ec114472785321c9a770c24f1dc13f2e3ff8db69f8b034406082ce97932f242008b549f631a147d84fc1849e33427dcc68f1f6f191c3f54faf8ece37ec6b88dff001a052278ac6570ca21302788c76f0e513c1614f872e9d4f1bfc0a34e4d8cce1a9a713c3e90bd138462fe80af08593536708869499c30d3c1ed4cd58a1e1a8a662cea70259330e606807a98b7005c0038f109747077c0c24ba18ad21632267c4f1099d231e78a809c899f133c463880c96e3389c36782310f55231e06880c100e601bc00d80290b92089c4638ba5173609341678bb2918f03440608073003600a411388c7198e094c1678ce2918f0344060824f04a20b3c66644cf901a133c34bc67f062a1a6a267cfc5118e133c245845101a2030403a807100de00ac00d802907a617241cb8227059e3ebc34b8855098a212c6a684c0915f0d24782474b858621aa267c8c70d1a0344060807300e201bc00d80290b92089c1678faf0d2e2e842678b71173a129466282c3115d133e5d0843300e601c40758ba318b61294267874b124d2e8e039807104a60104630807b094a1b543a584ce974301d4039806f1742330c1298cdc918f13c47dc831519aa20347e288c717463edc06980cf198a150c23c8846998b3f044234ba38b92006c014822701a6034406082cf174611a47268846974701cc0378ba3198a094c67048c7901a3edc03a80711f963f3426088c7098a22ba7e6c80d1f8a3f327e5cfc501a2030416782c300ea01cc0388cdd18c212947e584c110953f3643580d101820b3c1618fcb81a603040398ce108d235366a688209f8b171c7e24fc98586221a7e2c83d045e217266ac4f101a20304037801b0052172416782271f8a203466a8fc7849a093c5d94fc5803600a411380c101a20b3c039806f174a331c6718253101933560378b9b19aa09447e24fbb81a6033c03a80710a923eec2a34fc581a2006c0148edf1f8717241138ccc9f8301d4038847709813ede06980cf0cfa3eda7dfc72106e53ef62e482269f7313c47dc4fbb88fe13027dcc0d3019e1a6c6118fb78cf21522188c31110113ed6289819f03690b2613982c89f67144c3514fb180e601c419a82db06253ebe039806f173e33641298cc09f5b09441278cc89b1f17f46c749278daa1d9c4934fab9ba205327d4c29304511aee35d82349f4f195c32d820e9f4b0b6c1914fa383ea3e8615082349f3f0e7405d82349ba7374c3c04f9d8eb61dc27cdc57f0be13e662da8bf69f2b031c06286b50c613d7e20c8f5786aa0fc27a5c6850d6d3c1e6d982429ddb352c058425f8522097a767c1c50222053a75bc4811d470d8c32e4a4b818202fc1aa805f0071291e2838d52947b0a6411d4a15824212dc0ad49fb91621972232c52b08c922c622485e106c60fca232c66b08ca149451e44658cd619b44fd83350cd618f4332866d0cd2291c4fd86b70a6214bc30086250c320b6c52584f3116222bc190832304b206442328a151a7e35246aec7bf0f3d119606d84651d4609c405385fd1ab93a8e06d823f06260c2c0f480a502c23c1a6aecd5d1ac53a560398245005e036a73fc7ed0f5e163250bc56b0ae2285a733c4771ccb1a2c32e4e4d89ca36d271cc56b0b1938d60e787469c4b3894320863d0ba2371c3534e259f1213d2707c6a1036e06d402b80b09c030fa42154ded8ef61ed26f4c6051bcf15ac7af85d09bb3180c2b885d0994b17f4057828899430dec1c68038993b138c7ab4c99812e025475b4c97857618da649ccd719da173c6794c918422163a647c7b10fb132367768078991731ac66c82e719f5321e2308564990728b43544c818f1a123a63ac3d91a6531a628f842898cf18bc2f84c658c021aa23d3c7a70aa5317e048809505120a142fd8c2e98ab138424a4c538d420a22628c0910126147409c81b8989f19b43484c458d0e1cf261fc51509a23d2a61bc56b0b1d30d61ec85d098670f642eb4c3188f2142a2aac8090f5215522d2c5a50cb930be00e802f044d30b604b80931ccd30ae01e8ed2984f02440498519184b07b40db4c238cfa1a6a26fc67d09be1a6a610c2ad040a0912605cdd1028d300e1538bf6841b016c058420b8416083432e4bfd8cba083419347a59a6613243cd87a50aa52fe604682910ddd2fde0fe824497eb1524061846897e310dc1a783a31bda0f825c7c35708ee17141cb4b8d8abe15225c5c10508d12e2621c834f0b3a0e8a5c3c59d0741085e12781f5042d2e1607b827501612e0e33786a8970304045bec1cf01b52de620b86a296ef04045b6c1d101b51ffe3ff87ea96d311bc27b4b678b222d8e6a2869096bf1d1c06d8093064d2d6e1ff83fd17c12d6679585d2908718dc391c6c90fe51bd6781839a8dc7383c27b463f8be217d41f842ef820603d45f342e985d218fc177459b807a0ffc04e425f81361b8c12d4193838a045608881928143196432a865b039e0b940be818102e6059c260844b00ea097c739831b0e8e045404c859b0dea210c0508b8916b62e0c5c78045053a173c5ac872305660aa45c08b8503f6038c71a809c96b30ffc2008b8b07622e1a050c17d030205cc0b3865b0caa130412f82e5039e39cc18d81150132))) (q (q (ReplayFast.packedGroup 6 0x43b633085f91a9543ae09c849ca1d30c5442b50e7865e382a872c68921c7160c32e50e18cae194c8704271864e0c8c15782709ccf0b6c73350e1847e170286fc659064143766a2868ea1b71a1c32e50b985b60cc4190508b89ce125a6d5d08b1b55371e30590b91b8e2e0a86cc65f05b619fc32e50d788e62532194c2db06512d8e5b18e38a05b132481650cfa172371c8674c8199021ed26d7c51f1b5d435633090d38a321a8a868c259064d433e305866f0d4d43361b78f54a1970dbc85fd0bf0f16123a864c25903220b4c19350c78ad219a46a3496f8cd225ba862c4cb137d1426284865ca1872d7c84cc0a5213143061588320a17f1ecc71c50bd9bda38e285dc6690d213a8e1b08ea29483131c2658a40a17315c430585d0a16f143435150b586de35fa847d08f13bd42ce1ad844507e542c632a8326a15f072c0e78324a15b1a0c32e50ab8d0e1702854c3f9087a10b2853c0d7067942963e287b11c713cfe3cd8f3ea14711bc84ec0af213942861c28e10a13f118c06d509d899607bc34a509b8ce60cbc354509983d606da0f7c51f0fda1fd43c387a903dd425e1b38e109f6f15c43348fb6a12b1a042e0507f931e41fc4cb5093a102416e82d8804a123120c01c508f865e25c283fd07f1339408e2ea8667204542363f686949d6f3adc1fc4f2b9e563762845c32b03220c8a844c19106561f04843c2d3064542163e190838fae18d2840c66f0c0e1a9a83fce25133141f67be8637049a168283dc08300c541e6302860b13a941de01c82e320eb120c32e50739eaa1fb2838ca2d1b3541be0788e32a0db008c113506b8f323c82834c6810b954036806818c9b03155c6c086948fff1ffc3494da98c0a36a2833c78d0fea3692832ca2d20b1418e32686a2a0c318146de505f8baa18143df88070d51417610f8596a0b71fbc6db50598c0e2e0a795cf2b1b59415e15282cea09b0edc826505583fe089a829c387085941464ea860b13c5413e158862ca09b17042e5504b899613144d55049862e2c8277ec0611df93aae0708eaa9df7076c77d4eef838e3bba376c1c70dd93f4e3378fd2924f03ac493425f81c6097a823c0e703c92fd62208bf4a08b10d43fe46c581d61b126b2c0911ac93fde2fb8ff6808f011c04e4fdf80d63f7a712c6051c4938062888e009ccf198c73342178082085a5c3c43b170d2e061548b80971b07445c65043820a0b3276ac0e51da9410614d825a8fe310dc3f847e7853a1f9a62ac51518a9089603082249fff10c47ff4ffd83ae3ff27eec0451fb9384628f8e10a07b0aac6ab4d9b865e366a739c1dd1ce50a0607c82808fbb01a43ee4f458be63d127fac5a91fe940d681a903d016140fe1fa83f308f20d5424d503d8042008c13880d907e540ee2b885d6a073167435d50378c8213ea81ac0c5018e09c401b83f2a067113c15880daa05311542a85027811e22b469988bc906b19541904833a04e20cc2f98834a04f17ec2fb88cea0471f14810c7ef0d21407e0fe824290af0b6c1854407880e40cc420440790ae408c42d808f0112101c3ba87a3203d215e811885b204e21b404780892066210422a885720421de4204836706de40a442450338bfa208a810c807204221b431990270a4a148443c884d206319c4353502790da40840478089011a2144818884120661e7c3bc84070c66409c3df9034a04f409c3e4901f9e5a407a819c8510116023c27c5027a062210481988570d42023c044877b0f42409c2045031a066215c428903110921384045808f0bf217d46da885b10ca11ac79684fd8f921e8427e50318116023c790879f0f7e40c4045808f1e421e7c3df877910da4084044808d0812101c1b78633206b216c6a485f310c940ce428808b011e40cc3cf84f8a06721b43bc87bf1e5e40c642085f90bea216c7968864a05f19ac816cf251a6540ae2698494a05313848145021a04221b2813c08b011e0d9c1b7884909c2409c24a5021a042407e80f8864a04b171c42f5021a042409442f5021a0421f0c3eb86030c6d409e2358479204d409681285c710e54086812902110e540a623c8f6ea04b022c047901f10ca40943e287c90fde1e843488db70c7a19ac43c884d0a6a409e27e8850a04b3cb442d90238bf6208a810c08f1bb23cb442f85c310b5407e2fb8822a03b0a9c124501b8066007c11346eb8dd6000c00886f4a03307f4123501787e23aa231fc63f0bd5405631c87230d29404e07486baa023196c187500f86920e7a806cead031d316e22482b10bca18aa35dcc5b0d75402e22781dd0d6a151a51ec1fb147929ce28a84968ceb19d4335867114e5402607e82ce9af70c9c1398d7aa00f1a2c25d830e9b7312cc6dc50058b22323c31b4d6580de03cc6b250038a9e116a112c2730b2a07fc11250018b0600e26d4c6671b513ffe1a583fd07b5361e1028d869ffb111c28385469ff717d42c283e70bd10c1e04b8071060e0c0c6d9865d06c600e27fcc1d9067918a60fe824a8c4f189c06c86289fef09ac1434ff58ca2192c32b8db31fe70a9c1224e7f8cd215a473f86909f6f3edc3484fa18b3a3e827f8c51f037535062fc86611a8136a66d486a69fdf372411a4fed8aba3fae27985429fd3096c3a18bf89fcf35cc1d14fe580e2062a7f1c1c91e093f862ae81869fbf02340fd86bc9fbb038404e4fdb8d16) (ReplayFast.packedGroup 6 0x67c34b46b38a6e3d9a34bc3230cc611e475b86b30d2d3c9e2648f269fd30d9c8804f73874e2502616c09908112546289819f074e196c32a82db1d6e142c61685330a6e451406880c507ca0fcc8598023226a02c40db81751ee50e9e85e893512a214d44978e71211a132c499893b08de0e9c7f4892aa11b0cd4843c4cb126624ec411881f125611bc2b5866d1a721fb43c387e51c2e124416a82d706da0dc47444fe9a1e606447f4908c874f19b42b5868f0fda1f941d38fe896d71ecc5b54f259e4a2da2816d0a521f93fa63cd84f69c630a447f44951926a24bc7388e310996254487981910d2a1fb43cd89311b2a24ca4a8c93b223a38c42658933125624c469c902d12a21fb43fa83d902521e6c3d4892d1b2a154c28f90f49c63132c49d819f21e644742b5892b126234e423687ed0fd6191c3c382d3091e38c41b7892c9ce30cfc49f4e31833e45ba6a2c68f1a8a30da4a8c4cb0d261fb43c38f7b092211bc4a84db18f6e1ce46984d879ce21eb2641cc830fa91b8e33884730dc61aaa5fec0ab1fe11ab633c81b9036e05cc0ba869a8ba7025c71843e58a26067c1f28bfc867f0cfc49a455588ea0b5c3f244db898a42d219fc33f22c50e9e0c89086867f155449b893d127644a426d83a70ad618146d8846f067e1e6c3e18b690ba6064412c8d87064e24ac16986730fc90cfe3eb88030c6e0cfc3564db19d6a24ba6c3c67d05b60c546d88d87064d136e26d8932874f0e9c26d8540a2530e9c4a050fd8ad6174a84cd0791f77180c4ec4f7382ba13025fecf7322291a5e5fe827089b7144c0cf83a70d2e3eec33e847f09b614cc28590b307e613040118355226a057c0ae83d31eb206da7ddc513033e155475b86530cb611e4242912904e20c9c19180210052361c15784f1226a0e5c897915b1ece152418a844b061e057c1e94eb78a26067c285912f22591a5e27886971d6d3dce09b80ab03713ade1d385130cbe13c475b8e989e5725047b989309d6f144c0cf84230cb6195432c8f19012e0f9420e8fbb026e06e2211c19f225243f47b34417991e18e21d3c93b22c63cac1d38191033e45c42e382cb2132105c19b8d8d0c0224bc4998b690f3e1b2449e8da311b9105e29e85c70332067c049865f1a9619e43158d8d06363adc2678417213e036c21183cb03d6041a84cc933126236543ce87bd127a24e446e892b1b1715c433b860317e708bc2d0445d889e363220bc1990126147c84f916d16bd0e9e32f91631a96147c33c84f10d36171c20b917122e6426432d82e105c611742608075076e0e9c1d98d77084e02445f9445d88ba0324066854288bb11746c580d50a85362e6c583390a85117617182e1088e11741bb83871ad9117622e80d30cb2196c28f8427015644541d28364a133147c8948271064e0c8c8af8029055e0ce429e9098a2e705840b381b4a2e30e0c88044178a3e14d429c916f0cb63c641f28411082e10741d783d302fa06da8b7c51f0a7244a41388327064600a41578339213145b60528426a2d7111c2a1509f88ba427a8b4cf2122cf35742e85165806e122285ec555126d30c628e819f186110161ec90bd0809458e32f85550bfe1a8c28e8513126624bc49d892d07b224dc1b78e390f6a1dec3e3893ca2bf09c4193803322bd45861ae83aea2bf00dc244820aa2bb13042258546a2b73d6478681b6a2b3031c2a44f278cd63c9a8abc2c32029455622785428fbf1f7c2a851538d021ada8a8c48121591c8e3918638a24318dc3eb91210fa9453e240865ca29b10f41fa514b8c0a210a8a4c1911a7d44863e18a2d170541fe4bc898f132e0f6483f47df8f521f7a874d135206b016c0dc4f67864e3d9c1914f2b866a43a22aac5c90aa9383e3cb87d48aab24fc7c68f2b033e43b449a85550a6a43cc88e892f099644844964555926a3cac0cf90ed0a2619843518e0f03be250449d892d127a11542aa91089c1f44bc0db8e0f012203140638d8b1d7e40d473451478c0a426a366c6670d9a44228a2c33d1b15450e22383f2a2831ea48144f2b926624fc87689351f1a24ec497892d07b2132c49e8f2b0b8a24e287ac19121e944fe16b82d51d133a24095513d8b8a274a89dc5c5137d1e2e0fb86bf0e7e096a3bcc7790f1544e67988404a26f0f647735135836a06e407a80b09fb7055c7ed4d3f88de34fa881c45522053e5e33085771f2d0dfe1bf859696b32d6434850a98a3e17e401180ab072642a2899c2e106413eee32e8fbb222944c633489d8a25f032487e512d888e1522012c093004a446a895d115064144a6049802f04e1449e0818daea24b199c3368669140d3cfe79f8d94a247111c1fa51218d1e1fd43d4855108aa24f288fc5710c06174a88ec66d0cd6259a88dc323064a025488a5119812602541925117818e150a88ac2e105c600e2778c0931de1444e0f581bb01e6061a888c0d9018e0b32854d0a90855443e15886b6a21b113c35b4dcd825a37340f2510b86aa0fca884c6051c99441e1ec8e24a1f3147487c51059e7e34ca7c6c38922012e0e2b8860b1f1a2e0a881c6050c69440628e813909ce127287fc1911a7d408681087d89087210c6db50fd81aa07746c550fb832213ea874c67f05b60c846c390e8a1f313a48755099a132036a87bc12921eb077c0da50f385b60cd419150f184b243be16d83350641)) (q (ReplayFast.packedGroup 6 0x1ea8dcc433094a3ac2363c0ff00de077436351b781f615928dac095055a036a8d9c437069e0e6a8d8c10d037e065a769c4011da515ce01f8572a35f0d242468372a35b179482751ab8af217aa8d4c0e900f1469e06980cf0a913b9607387dd007e3b928d2c68d062d468e2bf8f348b4310d40f18e32846308c42d051a19a221674686519f87aa17a279bc51d1e6d46762f283f2a117147409c908a895711b4255519b8b3222ba371c32b0dc538362658e0ca33308447be5021a04218da187c07300e21964328830ea32f0b6c799507da1fa084412c8286900715a44018805100e1ebc3de86c920f93f5e2fd8fd70b2d465679a826b21bd3cd62fb8f349b87010c6e151938d1a46462c485caa31f16f484649278866249a74bc0af1d2d321e28b8c869d33144c74c4f498bf23d226b2c1dd1ac9011e07180469c0317d47004e7781c239da7b2c50f1ec9461e33f8315230d2dc60358b708d8701a43614faf80d23eba6b7c59d1ade3e828c6c1c12261462e021807a8deb249c6b887d3002a001437a51898d02189435b47238e461a428c3c4ef0d3538260818e0894e7138c539518585562dda8c1c091012e10aa83ac2df20e946063298655024d009604980950192032c75f8024a2ff03cc058517d8d1613028bdc4d91e2945e638686d0a17f445428e8d37217e00e28bbc0390336446a8a7c68b229d39560cd8a498262395233ac675149145d64c88e17135d327609c8c9ca2e7024c04a8326a2df04dc0315135812e44d28b6c1dd0645458e22085489ccb11fc732515f854a0aac2f5515b8656290a78dc0331e3545163cc84f8a26b0d5401c513182160522897c36107e143ae28e90ea86cb196c32c8364a2532ef4682825119e139c60618e7086170c2c0b78312a21f0acc12250f7834e06ac0c74631856e18c2876c313062d435e2898487033a450c28550c38b3a22ba85fd061026a066c0938169036942f634482df0cb940060e087649f5b40045cc8fad1981429616f830aa0eb1a2c83a42df85ba0b7a71fc05b1c7d421e0a88186a003421c80042df85be00e2846c2b50489421e129824d173d420e345848305be1972830c51d1a6e00e409a8496a0b702bc634503f8cb60c2a65ecd0f1a0a0d0465e500199b23eb45d546eb80da1baa79ec51f1e793dd60e885489e5707ac5b64eff8586278a74bc51f1dfd29263348a4897171a446db9130805715e42fb826b0bd600ac0cf8325056e1ad40ee8ebe805740042bc85f704d617ac2f7844921da0fc41aa802b1aa6025c74b86211e56030c051828920122e2c1e984dd0a853a5e2bc85f704d617ac2f7844921da0fc40158097207e17143178e97018a3dd4192503f8cc23d72800c6611e493ee64f082c311ed3e2e82d8e4c9b7b0cbc6de4f2b8c42036c19c8f2a9eeb06640d680db05560a227b9c6611f653cae0cc83249e4b17dc869481f903e3db26dacdf50d4d293e6c989ac882310443514a45822609c628c8a4483f307e4089851904e2196c7928f368bff199c3358a4e884f199c3368a0a84e307e433181130a3217fc79281f9022609c428c838308c236d424e847b0a3215940d78d69084d3c960fc84e302253a2612c8e889d33067c2854e8987aa175a6d4c0c501860cf26ccc5650a5e07a21b2c3652229149e2b585d083f324ec49781f905b60b4c6cc85270ad624cc495846f1b51149e0fc864f022614642ff81130a4a149a6d4c66d1f7114ce154833c83f324f40fc8d990a6624ea40fcf8b21f914ce6d4894083f314cc6cc892f1276044c2b5881f104624cc23790bf06e20db429589310cd61a3c6a287ed0f0e1f9424881f9021e3a22299cd99033e14cc191832b127a24ec83089409b33366449f452785b6196c0898519033e142c2938097228a03441f24d999d3236622ffc5ff0d45362612c902c8a471ebc84142718226067c291802904e1148e0cf8323064e362429185270e8d3ade3b7877e9d33044c28c81ed190f13ac6434e71818e152a705c33903320c8a6d5c51909d607b42b24d99822614642ff8e989abb07a42b24a4583da288e2308e5292a311bc86b4697866e443c19045338a4a044a1d3c51d092d0cfe2648a22822742f449a893b067e364c089833f074e39c416d9087125d0e9e6c98950867f0cfc5228e7102260b6c49989310992366219fc3a71ce20cfc29986971281291608989510cb6067c75b85390a26142c09c8a4496d717446ae84f8948b147424d81b9083240fa3ffc58120011e462638a448dc7067c1914113822624d2256c4f30a81108e23782d98fda1fac3cd8a2d1b5613da089ce710226132426589311b2624ba089c93b0226364c2118e711ee6199c497819306560c8c0c88f248327199c3ff4113884639c45b5811321e60644793893082270b942b589410cce24c479584730dc6382c0c88803100a09c43f2879103e6044c25682d90e26064a5b5c4231ce236645b54f2b86560c8c0c88f269b331474498892b1a723c9c3fa81910f5236642a94b6b9ce23dcc34bcda9127914de5b5858e8a671324825898c88471a5c2118933033e11fc289832304e2142c29b8533066200a401b90c307e5253626484cb12991a5e34b908d12661a94738819f0a260c8c1958931125e13247ba90f71e55108e85286a5084624ca852d08d12661ace0cf85350d6542367b986979266) (ReplayFast.packedGroup 6 0x234150807100d62a646b7839d049e1da46fd876b17aa372436c87e705ca4a246ff8167115e01ec5e98be1007606fc0e18bd117be024c08e8f8f097a12d46b5831b1c5200e2944c0e7250f059c5e9528582d62f722d5c59d069210ec1d145a58b561692941c0a303754a0625984b91b65168e2b485a2a4ff2a1c93ec3411515459e2399166a4f7147c2124c4da4f631342008be6a4f7100c1fe8be49ba703ac6e991caa4f32a3491b8a90a31f11348c74e578cc2395a8c7d18f0b7a00dc1d750038866400a93bc10b0d85497e046925ea4eb10d461e527380c20e5a615c0df185548de02d86610cc648da938c3fd2396173c3bf876f07b949be7178a9aa46f0d5491b51cb87fa472a824c65f209130f60758c3ca4db04bc91fc65f0cc648fc26284c9133548fe32f9269247d49ae32f8317151149a626389c4a4cf3084601828aa4cb1d947d780150735436e19381d5064113fe1088ff6882b105427f91f2915711dc86d489b819602fc0488095059e0a2244cc899098e132c45548999132132444d526388aa155a930c46d098e12428c1c5f90a360e3c8c1516787b2459c27a525f85361b0a92ec5f719313e6e04b80951f35496e2a4850d0a150ca604a8093066a0ca275ec09501263af2633c0cd0196025c04a8c66a4b337ec1ce50e38d02438a86ed0dd1c7137a62fe8d4a885310b4214836707aa37a292bc1391f0549562bc803504d60b8c79a8ea9064e11240d183f0a4a7025404b8ea8a0bb17ec1ca905c9ec319847b05251863e1972925cc211fea17aa924c66124a1490e1b78e38a483266c1b78988a46303ac457412fa492197c331812f24a62632914c5990b9540d62838d5e825f04bc26186610c92197c32684c10756172a7abcc210641248e07580e9162108de0fa824f046d04be920816702ca2a2401f812f2486123458c83c3163e03ac03d86cf0ec240d2097d22b2482059c0b28a891eae248c58f80eb025d248e920816702ca2a247ab81cd0986198432586490cbe48a406c812f01be03a45508b070556248c826412fa482059c0b28a89007e01ec3688dcb025d3d5e920816702ca2a2401f9249025212347ab50358cc2197c2e592310b322c6c21983a09eaf059c58c8f5707862c7a7abc16702ca2a2403880eb00f61b3c25d8761163646cc58e84471eae40d2924c1ed2483130c094865f2482063c0c3924b091a492418b84c30d3e076c2b280710cc2192c324865f02ae0be44d189ab11d2213c1db845f13520b0c73f89a50b820f0c1558b0aa493492c26181292482061c32f924902ae494e82589a0a493130c0949241249137b632f83168817102c6f68590a4a309f4111524f84a240e2926c6610cbe172a925d243098604a4920818702ae492632f8317031d4916073807aa4834904246924507960f3c58c8b2f02d62b048c681c1248f1c0c38d8e9ea48b0f2c568524189861924326924324822b340b59244a483490491f854f248e05ac1e78b1ea48f490c26186490c9a49161df84c0a487198c4c6524189861a7c1e78564a47f198c4c8523d9c8a46ca7f7c76903ea0a4c7f7523b83ea48e61498234a46f10641cb4f57888e10647ab5035a06a3caa463c0e523660ffc46350358d3e06e4324864f0d2e3ff27abc69f0cc2198c1aa8f57072e141c81a523587662a32919c1c9226148c61d98b18a45f03ac8c55229a4523c32916c1290d3e3bc2915c64f22e548a6324864d00e201d4260522781f21592912c69f08ce46be0f885649a9301348d74b6b8d120c4a27ecb6b07b2352432084fc96d70f645b550ab875642aa911c5f7244315fc2f54bf38cee2fca5acc5710c062d6290fc57f0c3217aa3d9c2bb0f650d7e331835ea43b0acc783436186c2140c1fc521b9eaa3cea17fc65d0b8236cc17f521984ce0c9a17fc2b305fe090a90bc51b071e125283ad075007146162279184a42b105c2c8516d83ae45b2909c47f225d48460fe8f16a41f11dc906c68b02ae130266ac66319a9482e3358d82a413138c24e4dcd821607046e651c38a3a470a7cec34b07ba3e741ba517f80a245fa7acc0591eb1361e3338b62987f11bc2b5836f0b1a0f646c3405f987e1454268805f0929142628483268c5b113c3165207801203ac03c86d70e92322224dc51d093540ae23b902aa40b02541588e08a07f194c81f5039887640e2901c0df00f14806227862aa3ff146c24e51fd83b60fd41f98521006a056a8fdc34903f610ec6b751ed808247b2316c2b70c5947e60888148a3ef0f0c2b24ef38a2a3bca8fac4470a0e3d5a8f9c4471ead47c61028e48a3df16a432e51ed84a601e28f5c34f086e0e728f4c12102b5442e21e910aa3cf02340458bfaa3cb0f142b251e383ea08d28f0c75f0dc9477e2fb8f689d3f03bc74f51dd840a0ab412151db81fa476615382cea3af11141ad83aea3ab3c7c1ce82298022005c11451d38c0e41648e8c2c30fb535561558e3b1aa9473e1aa9142a35717cc8d54f1987d23c628e6c2b50491472e2188458a0cf11b426390670921472632b850b06c6450a8e3c44707e1471631a8c8f0b19470e69b8494a0fb41646fa8f7c8f6715ac3d987bf20fa163a842d0850ba1470603091348ef313143e387791afd404e1499012a37f09b413181129bdf072c04981031bdd46f60338de4a37736cc1235179807e0434073819722f2)))) (q (q (q (ReplayFast.packedGroup 6 0x129411d8df90b5509763008bd70b32355c16582a524462f6412e91fb0b9e2f842068be496930a745a446ed8dda47668ec8bd68ddb166421992e700da4bd42ce8beb089e0aac3158e910b9a2f7c7e286e701b62f6404981fb0dda2f4297ec59d25f730845eb4faf9f5e0e6a97ccdc914794bde6b886d525dd4bd60ee8bdf03a22f4c06180d506824bce1678bdaa5e31b4c8c552efa3164bba973c0eb01de4b9a977c3b317c14bb61e78b44a5d70f345f4504384e6410a974c0ed01d24b9e5e9924f16894b969488bdea5c716d412252e18e121dac1d052df88762faa871d00f17c13be68ee808d17b11fee17282428d8f1eac0038ef8828708145ec808d03fa2f545e792e10566077424f81f30b322a6403b86c717d610ec96f90e317ca050c5f382ef020a2f4c5ed82530ff5438e0638205040e160c01b836121c639c4283832686c3140c31f8360a5bf2f545e784a517d207cc017802901b611042238be717ca050c7f8cff11689050e1a7806d008238dc362876302861af2363c5af040a2f640fe8bd5093e00dc017802925be2f8c2528be9089e3ae435a81dd1e062e343638106a5c308145ec81fd17aa00bc014829d17d64b7475c52df889a0eba96ec29d17d60a445ed85af1e054b6e0ec815aa5b30a541518bdb17d604142218e40a5af47745ec52d5894a051c5f481c103022f4a969c43125a30d2c1ee4fe79fce0532954c599055a2f6403492b51bf616d41d08be29d3b072403482e71d3a37fc701872b002608ea74ec00d001e3a72767c2b307e62f5a396c28f054e0aa45eb8bdf03f60b9c11d872d1d9d41be319906ea3c7093c8f143058382070c5e7830517bd285607e8b45008204145f380dd01862a6405d8431086610d45f28be317d612ec8eb8a150b7a0b949548bd70466373e6e780789e0703f45a2810117a604145f380dd018a3c0c5eb92d1259a0912968c10117a603f45a281c1011a019c06e8ec10d9e1b4c3d592b5053a2f7c967ce9117d54b3654c843108662f945f1928123ad3c0e04681c10532093c77087fb1e0a0b9421a8f0317bd4b2e26e84bb030d4b26148825aa58f0edc5f3525b83ba1ad42f2925b0a954b165ee8e1d17a94b0e2cc862ea58301bc07e80daa57f2f4c0a982e500ce01dc06e818f05f20bdc5eb8bdf053e070c3d58ee1011a4af65ea92bb97b209cc1654b5b820a2f9c06e80c701862f845ad918b0d9e1b643ab87851ffe115c279854d0a854ae60e182950f554ad6046829b1bfd054e0a992ab256a4ade0b38bdca55705bc5ee415382da054a852cdcf04711b1e22186b50aba15220a9c165214a2f9c0a98bdf07722f8c21d86c7056e2faa852c16b02ae01c42198431086a2f8c5f28beb012e0d6c8eb92ab0d1216f404190a4a56b055c2178a99031e0bf417982f717be054c5f38433086a2f8c5f592b38b5a45820a9cbd302a60414957c34117b5054e0a9807105ca4a145a2818f05f22f5c95792b1876e2f8a957c0b5017610bc21b843b17ca2fac04b80db05620aac5ec8bdb03f60944956ce8104654aae04b843517d6021475c52a9849e4a9e5ee82f917ad31267148c48a54b07245ee82f9179d4a8e95292a317b54a96077834f086201bc07e83cb16b64a940e181c1037e2f7c5e78bd102da024c5f48eb91d662fac3c08dfb23660e7424f859d1f1e0c145eb52a587962d6c07e8ff901de01b4218808f1d661df43d5828f059d4a8e95181c1250a2f3a951d1f100da023c21880ef0f561df47f880ef08622fa475983cb16b547c6147829105260a5c5ec8bd723e22faa950c16917d132265ed825301e20a5c644529f81f60bbc5a28253253b01045fc529b82b62f3a94cc43517d52fe607580788f9b0fcc5eb81fd01e21f346fd8759087601b41a8859918422fdc5ec82b317f22f7c0e48bcf048e1db617c8bdc86a31f3c71b83510eda2f9294bd01f17a94a568b08be2a527111c1b0529185ea2f727e6c08d1f994a3e5ec928d863a2f42945c08d011e2f645f2843d0e8d200611c88011bb6000c77c524f82fa2f723fec251168a1e0e1f983cf17cd0fce150859d087603c43198eaf168a2f740c1817d17d22f4c80187810f0637ec3ac839d0c220d1c1a785cd17ca111c3fe83f2a217167421d8dfb0e560e7400b8fa09ff32fa47f8c18317b93abe07882a1249d1036206910a8d8f10dc2198be517ce025c3634d778a0e35da646c5cd07e52de6001800f191928560ad8a15023e16da397c72f179d1ff60ef8ff08edb10cc5bc87cd0eda37ec3be839d0ffa0d1c00b834907f63abc5f04b79852e18cc07884330c2218542e686a516f20e746fd878108b615347fe8bd1038e07145ef8bcf05660c147fc4b7995320d1c1a491431ad22f842888b789dfb1a942a44eaf852e18cc21991f32286141c28185cd17a23bf40e381c517aa2f7c5e7928b17ae167412686111d5e08d2945c0f1060a38ce6b78bdc86a30d3c5f2834917c200441a382970c6603c4219806d0de21bbc71987530e860fec1a886110b3216745eb91f30a063bf45ea8f911c6330845ec440984a62f521a8c34f06920d4400b80f1086601b420487750f4638c42eb521d86822f7a6b7d287037e070c5e88bdf1f1e12d425e8a991ade48745eb4d6f9f1e12ec18e8bd917c605ac5a2849f1ade3c0e7398bea9adf35bc5c380091e0535be21d859d03f6) (ReplayFast.packedGroup 6 0x4bba2dcc03325ea35e41538e028b6f0efc5a2814b1ae21b543838dc91c9216dc9778bdb016a35e22dbc2511e06001c119414b82422f3c7428bdf1dc602cc05c81c1038a35e45e98bd117b6493c0918125168a16e45eb8251029616dc963414b82422f3c084849f029516de6bc8bdb1c9200d497a8a99075e16642db823917d61cc431987850ea6116c30a854d1df916e615985b89dc704845e78109028d3a160908bcf021207240a34d7982422f3c0348e49021200d474282a705520a945eb8bdf17b207240468d791bfe4b9c9634e8582422f3c7248109004e00b497a80db258203740808b4517a607040a386c31ae2000c77145b9805a009c97a80db02422f3c0198a99038207145e98bd11e1e048c2dc82449c074bf45f585bd04891fee15380330ff535e6381872b029e3a1451e47139c0616fe172824684bb1c4c3a181fb208104862df812117d60aac5ed82b717be2f740b391d4824343442df811d17a2022c090811f1c922a647c98bdb054e47bc6bc9285168a09742d88be284bb2f5c035843b0dd24b9c0738be717a609749504d79a3de16fc7c98bdb054e2f5c035811d17a243440458e491af21ba49428bdd25122d128f7c11d17a216fc7c98bdb054a2f641538bd703f6434406c8e49021200d46f5870d04c2065c2e685cf09e60fe45f24f939f262f5c019811f02422a645ee82f9048e16cc8f74f939f2609443fe8b4522170efc5f14f939f2610d421d92b117cd3e4e03592e921a216fc08e8bd10116048408f8e49006a1bbc6e48f9317be442c5a2924f23ab0d045e9510ba1a201ac08e8bd1011639246ff85bf01b200d48ea910b17c5475625d83af0b3201f27c9c0d9055e2f640fd8fa11f262f8a868c5bf01b2031408e8bd10242047c7248035004e00b405981bf038e2f4c5ef8eb9249e2e041598beb168a2f6c5eb82511f2640e45f14f9395323e4a2dfc121023e00d454c925b0b7e2f8c7c9c4bb0b620eba2dfd0d117d63e4c016802725ea496c06d80dd0b7e2f5c08e8bd11c92167421d929917a606fc8ea529981ba493c81c8b449f2700b401392f524b6036c06e8f9317be16fc5eb806b023a2f440458e49260a2f8c1d983b7077e2f845f38b45008609445ee8bdb05ee2e046d48bd3037e491436787ab0d6a4a62982c02d004e4bd492d80db01ba3e4c5ef85bf17ae01ac08e8bd101163924084803521a22fac2ce87fd08762f6c9608b81020a2d145e98be7037e2f7405e86ef0d8a0bdc382875917ca36a40cb86a509e6185c2e683f8a1a3496c7c98bdf0242047c54c85a521a22f64317811f02421694982862aa1a3047408f90d0a6130bdc5ee525ba4b64b9c979c44117cd496e7c98bdf24b62f74972c2f71add496e21780c70b7e2f5c035811d17a2022c72486ef1bfe37246fd844f17d6496c2228be30b3a4b9400b8fa10ffa4bca972c42f0739496e08e8bd10116392421785bf17ae01ac2278beb1bfe37ec5f2844b17c616741a7839ca0ef009c01692f501ba4b9c06d844317cd35e608f811d087610e45f18be51af2475a7c9c11d0656047c19145bf8eda3e4a2dcc5b90b7e19727c9c033048539267c9828f0066090c7c98e4917d60a8c9724e499f260a3c0198e489f270a3c013802d25ea2f5c150829f17d62f7c98480db1f262f5c14c8bd9053e2f7c18e8035005a009c00f911526120a845f5803325ea2a642f1925b090641dc25e8126a4b71ad492d84870a954c265eb82a1260f113c5f553058d62178c32e5303a6062a649405303806e3b72872c1f30b324394172823f17ae0efc150823b168a376c36783b717ce4b9c97750e580664bd41d5815aa1c30b7487090e4a5fb10d421d843917ce2f8c5f28097087d4a1e5e98bdb24b32f7417a921ca31f0724369806925ce4ad45ec86cf001a1eac14f8bd70b5e3082718c1c900d24b9c3848c030d9e1b4c3b086ff029a051c24f800d002a466c5f5918f17c610cc3e792b50b3238c2601d2e700f51c260e4806925ce000c00480050082051c5ea87090e06300c3b585990f9e2f8c2de8beb233710d41518dfea18701ac5ec808d0d9e1eac5ee904397be07245e781c3250d3fd67758bdf053e3fd45ec81fb1fea326c5ec4ff5854a410a781c2512351370e2cc92fc86c30c745ec430797c22f8c1a4843300da025c97392f5088e370c5f590c317a60c1c03780fd2582390437382a917ae2f645ef859d0386496495a4307812e111c6e18beb17c62f8497a8a99168a466c2cc859d17ae300c1538e411fea2f540318c21203a09145ec8033006e3c0c1b08307179d466e21992e7115d430e5f1843317c24b9c97a924f02022d1472090c317ad370e5f18be10556370c6ab8bd29b874bd422382ab25822d1421992e7233610cc03692e718b63a445ec8bdf011a070c14d8dc2a4eb1dac5f092e724ea2f8c2199003069218cc1ce8beb0b324c06748921ca4eb2f842a783bf26022d145f580430c6649d2980c54f03be4b9c228807505760efc1d98b45020e2f848c586d90f0a4c0404b8eb924394c06973845117ca31342188456a5ff0d2421d8599073a1dac36c8043248a2f4c97f8bd704ba1ff45ed52ff80860d2421d8599073a1dac36c8df9032a2f6a8fdd2b517b137e61538ede84bb16649278b4517ae0a8412e824f17ba2f5477582cb04e62f7c5ec81fb02ce0f0c5e78be105ce)) (q (ReplayFast.packedGroup 6 0x13cc0a285bf17ae01f45f18121179e39242ce8e9d17e22f7c2e782af17b1067606c814502422f3c08480b325ce4ba45f38bdb1af20aac152814f17d62f64380876f0d8d05162df8bd700fa2f8c0908bcf25ea127c2528be9028a4b9c9748e0917ce2f6c06c855d1af20aac152854317d62f642ce8a3d1e221b1a0a2c07d17c604845e784a517d2127c2df8bd702962f440848027005a08b40e081c9028a2f4c5ef924f0abe16dc5a283a317d62f942ce834f033a3c345f387cf0ece35c496a8bdc833b157c06c819d1abd08b62df8bd700fa2f8c30b8bdf045a0aa415782b717b62f645f5808d03f616743fe8fa8845b127c11681a30bce2faa116c121179e16fc5eb843f0c2e2f7c03e8be3094a2fa40a58bd100d239246ff86e90da637ac3788713045a0c7412d8bd88e2716fc5eb814b17a239247e683608de308bc0408ff0887f04845e7849f1c92042421f461782422f3c24f85bf17ae392408482e7087f10fc5f581a30d8510fe21f8121179e392408486c30bcf01f45f185bf17ae1674300814b17a200d4013802d25ea0234047885f17b22f94223850707f2036c73885e7212910fe2df8bd702962f4403e8be3006a4bd406c843f011a023c5ec8be50562141c1fc8beb0a96179c2ce909510bd10fe090843f179d16fe03e8be302422f3c0348e4925ea16fc06c82ad05660a9c15a8bd917be2f6c5f5808d03924ba437887730d8e1c4c5e98617093e12942a1855f17d1185e30b8121179e16fc1538bdb25d20acc5ef81c925511c4e2df82a717b60acc90e46178b7e0a9c5ed82b317be185c8ea46c782962f4403e8be309e6141c3f88be48c2f16fc1568bd9011a39241538bdb25d204845e7806905662f7c0e486f10ee60ad45f580d902962f4403e8be30c2e127c2528be90abe0e8c6af8be509e61fc230bc5bf054e2f6c9748121179e0acc5ef81c9055a2f640468e49021200cc38945bf82962f440928035003e009c01680331532090c12285a9217916de22786b517190e8e223903484bb3bac5ef41a382962f4401a808d011e2f645f284490bca068c1fc42299e3e08a41d1414b82962f7c01680270d8e16fc5f5819100fa2f8c01a801f0d6a097421b8be5235a185a12ec5bf17d6052c5ef86b5005a1cb45ed825d004e4bd497486c701b604845e781c5011606440348e49021200d400f86e90e1a44540cb812709e6120c738414b8e5a2f6c0a58bd702422f3c17385b68e5b16fc5f5814b17ae04845e781c5011601f45f18e490212009c01692f5055641dc36380db020a2f9c21986c305ca0b9c394ce7317bd1b1e2df93068c2f445419345b784ba4ba40a58bd70b6e01f45f18121179e009c01692f5085e10cc06d8be701fe0bbc5a28fd517a5097697485bf17d6052c5eb8121032246045e781c500fa2f8c084803525ea036415b82b117be2f64173825d0b6e065c21b843309e62f945f383f90c42152c6eb84831c0d16fe0a58bd702422f3c0e2807d17c639242ce843b0b7e185c5ed92e90f061fec5a282e71dc62f7a30bc5bf01b201f45f1814b17ae16740908bcf038a042497a82a505522f645ef872d05ce127c25287e70ff62fa439492e70e1a2f9c7f681968b7f009c01692f50b7e01f45f1843b02962f5c0908bcf038a022c0348e490dde372430b8bdb0ffa1e0c7d086c71689185e0908bcf02962f5c3fd82e717be01f45f1843b038a392404580690de21dac37787590dd21c34742859d021200d497a833d0d4a185c0cb85cd09e640245a282cf1dbe031c5f383f91c6e2f923fdc07d0ff62f8a742c07d17c610ec0908bcf038a022c724810905ca1b0c704c027005a4bd42dfc0dd25ce4bcc06d414b8066052c2df92e91fe62f6a2dfc14b1c1200cc2df85b69c1301f45f18027005a00cc97a843b08662fac5f382b51c123944943824a9bf34a441214d7b8d6a39c20a5c14b25ce4ba45f38df917b5052e2cc85a90b5e052c03e8be317d61fee21d85b782422f3c04581c5087f042472486c2829701f45f18beb087604845e781c5011601a47248109006a00cc97a82e50ff62f6c974824323ba1ba437786f101b22f6438687590ed6065c279863f07f22f941a785cf0746185c24f8ef680fb0efc5a285b70b32052c0908bcf1c92009c0168ebb17ae0b9c5ef807d016607040e28bd317a2112c18e8b8117b22f6c0fd82511d0208d203ec121179e052c75d8bd705ce2f7c1df8b451d0a16dc2cc82e500d2392401a801f004e00b497a8a991dc63bf45ed843f17ce0cf497386a50d02445403e824f17aa169c2d6865d17d604945e8808b0dde1d6430b85cd1af501f60168121179e052c1738bdf1c9216dc2cc8e85077e2d1477192f51dfa2f6c21f8be725ce3f345ec831d17a2022c03e4efd877e2d1474285b70b323924974825116f201f2771c2a9055e2f6c5ec92e904a23f3275dc5b50b6d3a162db83b717ce10d4701c5ad17d535e60908bcf004e00b497a8d788b6f16dc9634d799d7604145ef8e4105ce2f5a2dbc44b02422f3c013802d08a24b9c1df8b450b6e02e40e081c9038a2f4c5ef8bd117022f6c1d98be123161b643c2875308b20fec5238c4c8ea718cc96745b980864b9c6e9845917ca0fec52345b7806a112c1d78121077e2d14973849f179e042497b81488297112c0a58d710daa0efc5a285b717ae16e45ed8615a5d2) (ReplayFast.packedGroup 6 0x36416746af88a231346e9834b17f2180c367875707b918a63148bd71c9e2fac2ce8be30c522f5c7278beb05420edc1d98be108964bd403a86e717b20c1c5a2804317ce4b9c3148bd7086a1abc04b80db0552430c03d46af97ce10d49738307168a2f94626834b0b9e0f7497887708433093c0fa804117f2086439286d68c530a9c3148edf17cd18a62cc86290dda2f8a314c2a705d908de11b86178082373a30acdb30489179e25d8bce8bc30a5c6ff4307a2160c1c5ed91f1250a2f3c1e78be7249e2f4c9738ff9002310cc0e084a50bc20044932430787960f3c5f3924f17a60efc5f192a3060e2f922f0c1c1094a3eba2efc4331cf50fce5f18bd707e64c1a176d30325c5092e97a844b04960a9c2df8e948497112c54c8bdb04960ebc24f84bb25022f3c30a86cf0dfe0bb2182d2e705660ab415a8bdf17b22fac0e4808d23350bb6123824505ca0acc0a681c917bd092e9738037068e0d4c1ad8be117ca10c4610908d17b22fac3199270828b2f7492c8bdb054e0c1407382e500e60be41258bcf17ce051492f8e5f05d9051608292f5085e051472045bfa03a04145f385b797ba092e17282f905ea2f3c7188bde83471b3c39d85b717be092c5e782f902ce068c0e18bd284971b3c39d85b717be1bfc0638a990392068c17282fb05e2053424f84a52529068e06e80c50346092c96682ef23a916de06282f5049634d40f992c917b116ae02080dd248a01e45e9825302022f6a0a0c25125d23982050cbe1008609443a98dd317ca1b643c286cf0dfe094414992e925ea2a648eb83b3093e2f8493a8bd3097612cc5e7855d17be1d4c0a085ab029a05245ee82e501420bb419e90ad148e35dc2ef8d4a8b5702e40e285b917a1050602186cf1bb61b44128829325d2019c15782b717b22fac0468dc5086a1eac90381411fbd15765e781c90e5d08a621d829725d208a45ec808d0aba2f5c3fe90388abb2fa470e901917be0be45e784a503924992114c29725d208a461087fd17ad10362bc8596845b010414b92e9207201e45eb86cf00e61cec116425d97b2070c95a422da5ea0a5c7c8903917b246d45eb4229a0724bea092c55d0b32097407f8b4504522f6c5ee822d081a2f5c128829317a64ba404086cf1bb608e41a081248abb08a45ed8bdd045a4c045e9440d818a16bc943824884bb110c97a840d25d62f741148bdb04ba0f3c5a2829300d608b45e992e908864bd426183c317c2010c2ae834117be3f6406d85ab012606fc5e845ab88864bd406d928b028a37922aec2b72439097622192f504ba2f5c12892ec845b110c97a924f02062d141168251081b2f5c12ec2b50b5e3a52116c10325d2110c12e855d17b21b3c39d840d17ae0ad4116455da49e15160408b44881b376c3938dc50b32059c5e782e717be0adc31585cd1cf909769278b450206110c97a80950562481472c8075179e2f8c0c08be9094a020472291b317ca316c2f28599081a438a116d2f500e616bc8da8bf70c562f645ea85cd1f2108a611485af17ae0f3c5a2859907862f84021903d1dd62f4c5ef9245053e1b3c7fa8ddb23c62f52114c2ab020a110c97a8f011d2a2f5c81e8eeb17a62f7c16681c3053e17dc1e783c3168a2f84073804300f63fd45ea828b049e1b9c038872e8347019c69a862917b22f54046829b008237920cec2a71bf1053e2fb828c82430d3c21c8761073a16745eb85992366127c03687570e76023c0908bd90fe2173c279814f17b60a9c12281f304c1053e39d92f525d23e4495c8bd517a62fdc06c81ed0a8504861a784390ec2370c1ce407d97a62d1403e812117b6097403a8be3086e2f9405a80bb00e62f5c06880c1085e2a641738ee117aa0b3413f86a31a9e103c234407d828a4bd403e814b855639420a2c09717ca10dc958412180e605145eb407d97a62f6c90e8bd3168a05145eb842f25ea01f454c86b5029615240908ffd17ca10dc5f185bd25020912090d2f505da04845e8414b827e3f820a2c7d11faa0496172872882431ad405c842f0a92402c24f84f31d161f4a03ec2b5056e2f5c7ea8bde804f2a6401a807d17c6052c5e88123024a009c217843b086e10cc5f58be517ce141c1fc83f10bc2197435784611ff9009e013822917a5009e03e8be30b7e2f5c0168027033a2fac8c28bdb045a493c5a290130b3204845e78e4900d205140a78e0903463a6c21fc1c91d222f7a116c19d17d616fc5eb8027005a08a45e9924f230a2d141288bda8453053c0ce8beb034638240a28121179e39240849000833b053c704814502962f4403e8be302422f3c7248109004e00b497a819d17b6397c5f3822917a6070437a8b452582111c5f2808f0ec908a60a7819d1aae2f6a0cec07d17c616fc5eb859d029e38240a28121179e3924013802d0ffa08a40e08bd3249e3c345a28eaf17cd053e0a285bf17ae01f45f18121179e39240ce814f045a2fac2ce8e9d17be0aa41578bdb17b21ff4767872717ce1cc43b58b890b562f942a28be0829f03640a285bf17ae01f45f18121179e042405992e725d22f9c5ed8d7905560a940a78beb17b21c1c2ce92f8845b05142df8bd702422f3c7248109056e0ac45ef8bd903920b9c723419d828a16fc5eb814b17a204845e78e490212141c5f2808f033a08b45f582b717be072471e422d833a052c5e8850717ca))) (q (q (ReplayFast.packedGroup 6 0x3141838b4500ce070c0a08bd7053e3b845ea81450b3216745f592c304722f845ad918b17ca1b4c62d91fa847316542e583c7062a35620a2c00701ba0c1c5a2829f1dc22f540808bd30386019c4578be1044a1bc45ec4141804e4bd43b6815a82434aac01392f502b6054c172800701ba031c1838b45153204845f382ef020a2f4c0c78bdb05f20bdc17e82f317ae2f7c8b082510526070c2cc88008243009c97a815b000e031c1838a9902822fac0908bdb0202063c17e82f3256505060a0812117b505061838b45004e4bd40ad800701ba031c06080bf153204040c782fd05e64afc8b0835d0d9e439401c803b00f504861838451000e0aec050d2b7020d001e0a28be3089605145f18307168a09740908bd704a205040038bcf03922f7c0e28bd1012601d475c8beb060a2f9c319829325d2111416386d6800f02841828be705da05145f1807504ba04845eb8293060e2d14128802725ea056c17284450d9e376c6e2823304722f640038599012a475c74380db17ca2f8415886af17d511161838b4504ba04841f9cbd704a24ba404040a1828a2f8c1d583f317be0c145f3814517c60c1c5a2825d02422f5c12892e9095e2fa404083b3014110fe25d8be287e705040a28be30392179a0a0c30517ce0bb40a28be300ea09740908bd705260c1c5a2825125d24bd40a08bd907e62f840218351237a2de4367808f001e16646ed8be523ae08cc222874717be0b9c5ee8bcf02ce4b2a1f9c14507470ecc5f1414185da09740908bd705260c1c5a292e900ce02346ff8307168a0974090814117ad0d460218bf885db05145f192c704ba04845eb829325d20c1c5a2825105da15745ef814517c601d421a843117d62f9404b8eb8860b051495842ed828a2f8c01392f502a61c4a116c59d024905160a28be7045a04960928bea845b0c1c5a2825d02422f5c149825125d240e20a2c39904ba04845eb8293060e2d1412892e925ea3abc1f9843317d61aec2cc814517b2025415880db00e22f3c21f880b045105160908bd7060e2d1412e8251052610cc97486bb0b323abc5f5839907e607ec0a28bdf0d6a18c40a085cd0e7e0982114c0671be505160908bd703f602342198307168a0974149825125d2019c6f98307168a09740908bd70526094497492ad03922f3c12e92e905ca38ca090c22d056a2fac12e812117ce0ab45ec808d05662f7c14780cb25d20c1c5a285a917aa0514176822917c50bb621a92e9060e2d14182859920320bb40fe8073060e2d14013803b008600e45f0837b044d0c1631983510c51051612e812117ce08a45f185a7028908a61838b450b6a092a0a2cbe1060e2d1412e8bdd25d208b414782b517d60ab45ec82b317be16a45ea812117ce10d406c806707320d241e982292032051417c82fb17a62f3c1828dfb0736127c35b8b8c84530c1c5a280670b321f3c0b78dfb060a2f3a090c22d055a2f6415a8beb051e09749748307168a16a45ea812117ba0edc1e683c317c62fa45f092ff045104861568bd9011a0acc5ef82b517d60a3c9748307168a0edc1e18be317c210ec1a4804300f246f436781c703861d840908bd117a60e6c5f28561093e0e8a2d4c04104a607dc64d80788b4f0c1c5a2825317aa07f461d42eda54a46f2116c07304ba4ba41838b4500ce4bd41768be71be22f9404785a717c608b421b834f04a604945ea8bdd17d62fdc70e901f05f20a5c2cc8bdf179e07246fe45a785da4b1a116c2ed17ce01cc12e8307168a4bd422091b501b62f640928beb0b9e08b45ea8bf71f362062176c25d060e2d1497a8a9905da2f8c21985a70b3216bc2d985a917d60a5c31983510c52094c5ea8bdd0f9a387480f82f90c222f7c1788bcf0b9a19740e486c517ca111c28185d28c534ba41838b4517f200243e78769058f1d241634351860e2d14367876106a1169e12e82bb060e2d1497a8bf717aa01041298bf90dae1d2464493071d290b2614882c684bb2f6c12e82c917ae0a9c176c5b505d90b263638be717b6097403a92f50b4e0b2421a843117d62f94155809701b50b265ed82c91c9e2faa164cbdb0c520b245ec82990d8e2f9c9738307168a019c373808d1bfe1cac51e82e50b4e097403a802725ea1c1c5f2809701b60aa45ef82e7179e1c4e25d815a8e0f0b245ec82990d8e2f9c9738307168a019c373808d0dde1d0c5b046e797ba2f6c76290428b4f2f6c225825c85930c1c5a285a7049e2f541648bda8b4f2f6c12e807525ea169c22586e68b4f2f743638be717b6097403a862925ea2f64393872b0e0e169c22580da8b4f2f6404b88170b4e2f92383cbd9011a4b9c1838b4500ce0aac1548beb17be410c8cd45a78b4e16b42f88beb0b9e2062363cbdb076e09768ec8be30d8e0f0c5f08349024a2fac21d8629060e2d14033839d1bf63bac38382cf17be2f4c15280e704b91c1e5f186c7024a2fac21d86291dd62f745ef83cd0786059c5f48be1179e12941a482e703923f9a363c6c70e261c1c5ec47138e262f945f18be723b218a41838b451c6e1d8c6f581fb1c9e2d245f5471397c62f9c2198307168a4b9c363862900ce009c97a80971c822f5c3838bd9059e393c5ee82a917d62f7c82192b51bf61cac1d087e7093e0b94173929a8e0f4bd4380cfc50dcd1bc695a872b14790b2615282c88ddb47746df828a8d8f) (ReplayFast.packedGroup 6 0x17ba003c02705ca01f45eb80a1179e0034003800f1b7e2f5496e92d6801f0c1c007800d016e001a013c307001e00340038027016f2f6c08382970249009e03e8bd7001a02845e78007016e2f7c0138bd925ba2f540fe819c804f02dc5ef807d17ae009c0508bcf060e2d1400380dd040a0c745e88e05007601045ea8273044102de003810517ce01f45eb802701422f3c1838b45001a02ec05b80dd05461c245f580790d9e463c753407d97ba02845e78307168a003c00380dd00fa2f54020800d053e2f7c14c8bd9004e04841728e052519048618b8699030d01f6006829317b60a6495d4027801a0c1c5a2802717ae0a4c14c824f257a2f6a013c00d0176001c05f8307168a4bd40138bdf052a4b645ed8be70b6e051a013c00d01760482007c00d000e04048f88bda801b028400380dd060e2d140068141001e009c177843500fa2fac5eb855d0e51003e0a18bdb060e2d14128800f17ad009e1838143000e041c00680272561003e0a18bdb001a0c1c5a2800f0811050e006802717c60284003830702020eec0c34141801a009c5f180b901422f3c00380dd018e0c1c5a282e502822f5c0a1843508622fac5f2835b0b5a0ecc1d78be1093e3eac8c5414381422f3c0038307168a2f9c177810517a61f445ed4141804e2f8c963807d804e2f8c1838b45086a2fac2de824a804f02845e78007060e10cc21d8be705de01f45f5400f83fa001c06282451f3216bc96f8be2801b00340078bd7004e048694880a1179e001c06e80c5060e2d1412182491b822f541298bdb020a04042da8be717a62f8c0a186f4804f009c0a086cf0e7602845e781c517a200340078bd70242068c5ed831d17b24b140fb92c8804f00340078bd7024202845e7800701ba0c1c5a280671bca001402086c317aa0b940a2400f860e2d140138bd503ea001c06e800d001e054c3678ddb04661cec1128bdb25922f6411a80a1179e048418e8b71038a2f420a9c00f0281009e1128bdb001e00340508bcf000e0c1c5a2812102a607140e08bd117a60bbc0a086cf0db2376c3c2802717c63abc5f58e7305ca37141b04027800e02845e781c117a60bbc0e28bd1001e003406380c1017e0c1c5a2802715323c3c1148be10b7218cc7018752845301841a9803903e635ac11a84b90b323a1a0a9c00f02a6001a112c00f001a04840d1c0a1179e001c0808bd30382054e06e830704522d12007c00d01422f3c00380dd060e2d14033825117b604140808be717a6070409087ab1bfe1b3c6fd918b001e2f8400480050d8608bc3e783a282430234045928e801f001c06e830700f62d12006c0a1179e001c06e8307168a019c5ef81c9001e2f6c0068bd705ce3b840908bd4801b003c5ed800d17be051e1838b451b7e2f54020800701422f3c0828be70392037403391dd17b24ad43698c02801f00341838b45001e094c128815317aa07f45eb400f800e03741838b4501422f3c5ef81c9001e3c145eb400f801a0c1c5a2800f00822f540a2c1fd000e0314121400f81422f3c5ef81c9060e2d14033800701ba37940068bdf01422f3c00380c5011a000c0078bd9028a2f540ff8153028e1b3c6ed81a3203e2f5a0d1c2e70465054e00380c5060e2d14128824317ad051e00380dd060e01e45a24145801a02845e78bdf060e2d14129814517ae0b9c40941459df200365ef814517ae051c006800305ca02845e781c9000e03741838b45181601ea0a3c0a1179e072400380dd018a0c1c5a280670f5637fc3678dfb0346051c0a98bdb17c20d441298bd51f322fdc5f185990bbd068e0038be705de04149578bd282a702845e781c9060e2d14033800701ba1eac36780c1017e009c54c8451028e2f6c0838bdd05e20bec0a9929f17a9054e0fe8c48828f0c1c2db8b44828b0b940508bcf17be072400380dd060e2d140338f051dc209445ea8bdb024304843d586c30d9e3b2a090c00701422f3c06e8307168a02340068bd9028e08946b88be10daa462a050c12102ae02840908007060e2d140a28bd70b7e1a1c0a94145824210fc0a28761000e0284080810517ce048424f80dd060e2d140138433170e46cc1d08beb17ca166462d8bd905321bac6b78efa82a705143b080070142048424f80c5060e2d1454c85bf1b7e16645ea8f071c2a12dc0f98be3142a0e820a2c121000e0c1c5a280a1028a2f5c2df86870d9e037406080bf004e2a642d5918b17aa2f846df81fd060631220a2c6cf000e02840828be70242127c06e8307168a05041278bd517ba462c5f0822517b20ecc14c8be308661bac97290428283001c06e83070a890286090843f17b605045eb8293060e2d141288121093e051436787611bb602841168235002e0e7a050c3070142001a0a2c307168a2f6c1f981418242001c0628a9902ae05045f184b7097e3c1a0a0c12102ae2f6c00380dd018a0c1c5a281410d9e47b494b41418242055c5ed849f000e03740628307168a1d845ee816f203e2fa45ea825323da068c2cc83a1087616bc5f54121804e4bd40ad92a7028204845f1802725ea056c00380c7060e08ac0a2859d045a2fac08381f102ce152435a868510ad05160a08bdb05260c1c5a2825102422f8c01392f502b6054c00380dd0d75050601392f502b605049848bde8283001c0808bd302422f8c01392f502b6054c17280dd018e)) (q (ReplayFast.packedGroup 6 0x198c45547cf8cd2168a3e6c5f91e7907e62c481f88f2b10dc670479387fa4b4a3c1c4331d610bc62a682f084ef09dc6ce462d8d6a18b23b9c0df1d991dc601e92028edb1354907476989da4892012c031004919d634686748ecb02248f343e5812e0f92012c01d004919d633386748a2f145c51142c78a0e0b1a3a8c05d1b411d0e07081e48de307148fc402784fa009a377c5170ac901a603481c90ddd07560ea87468aaf141c6b445518ca64042275c13d026a1ffa238c3cf07963842229c2b30491105e1b784cb24350e0e09c84e71e99017e02f89da83c30d0c6c0405f80be078489e405f882e277402f89c10706265c265845308a211544c286950fda044c4e5841713ba017c4e08383132e132c2754453882e277402f89c10706265c26586f083c741cc34a41e180be27042ab845303c215440f184708aa3017c4e0841713ba0e0c4cb84cb1b5a1fcc364876488a7017c4e0841713ba0e0c4cb84cb1b5a1fd43d484530aa1155e20b89dd00be27041c18997099636b43fa87a90fda498c4c2855706ce0e147aa89ca88e321844328dff1bf611c41b3841713ba017c4e08383132e132c6d687f30d92155c3a8898502260d0c3a18e108ea336b43f986c908aa1d42238c41713ba017c4e08383132e132c6d687f30f721fb43c38d7f1c2e123c4d389b50c8211c41cd8fd30a6a277a2abc05f1382105c4ee8383132e132c6d687f50f52498c4c2855708a2384449d47658582182431b43838706364c4d34383882e277402f89c1099219ac34787f30fea1b243d48383130a1d4e22a85570ea30d0c31c4383882e2774335805f1382132420b89dd0d1e1fd43d4805f13820e0c2ab893b03be495a1c1c05f08a20e0a3a1c4510c71105e4ed805f1382197c397898508aa105c47982c30fbe18e2397cde902251cb63a882ea882f17242e389d313b623cc161805f13821cb44d3865f139615a40898d93132e37a420b89848e5b1cb439789848e7b14746cb472f80be270426289970b92171c4e589d313b623cc2b48455058618e43eb91010f5e3ce2396c05f138213148b889968e57147481543598c0e0d6211dc2a104750e0e1c18e1102251ca623c908a8e2718047c5470985b60c846108fda89d7425c7aa405f9276017c4ee865f0a321a8c0f685fd09d62612383cd9b05863d6c40346f5a30e056a212d1e91d5a125a16cc379092905162718f3680bf017c4ef8525136a14ac4d384730cd624ec34887ed0f3613dc0c88145132e198c28a86a30a5e14c44318867184a028c13d80db066e0c920a2c2d9130a017c4ef852b134e19ac26386930fda1e1c0a289cb0cc2146437a86a285b3017c4ef8525136a14ac4d384730cd6145c16c869d0cc619844cb89cb098e1a4c3f6879b1eaa13d41b383d508c2109216cc5170d4617f4522405f9f960cac6db86a5211e0b6c43188670a320c8c190819f033626d40ce82d9134e11bc02f46f58d421a7449d86f50bf6261486689ca8deb356c49d46f1a2ae23ca375c56917e513ae2fd89cb13b61a842e384eb0aca274c2288569078623cc16186390fae43e43d782fb132d017e02f89968dcf0c742f846cb8cbe19f4909865c8a4718142918e388d8f17bc2f482b10c5d0d6664186348417146c24a405f8cc61a2c23b84d11cce017c24a820b06b11b0e137820e8d7741943d646af8ad20bea31fc6290c7e24bc35785c9126d1abe2e3865f0a9a24e42b481130d3224b420bc455082e0bea34cc5f51a9518fe49f8631899624ba206c5f3081918a616188dc8c4719bc30388032101179e3ec85e18f7a2fca2e9c43308b116fe024837323c202722dec5670c7631942f545b989923f3a2d5c51d0375169e236866b0d9513662d586b5036e067c80584d91ce6030418e832b0c02461c727862d0b720a242d345b98c0217dc2d3c837148620e226cc6b50b5607740db819f089e152c80585a709b2119c2b245b788661bd22d9c1c103c916ae28985192015169e35a81dd056e113c75c874701263afa2aec5af23990c0e22383028a8b2f0c1ff8bc0899b181487e40b5899a1e4c3ca87610e360e6c05c80b503c912fe3b186d1073602d403d44b79aa60f4c21e83f0888b04342b9443f80ba01640dc440989ba1cf21fcc5f51c4d0fce264902e875b161c05b43a387460eb45ca824f19550eb6129824d17250e8e6548b9104a2329a1b0c5f704d60a2a1aec4550c690c361b183f684ab1a44161825485f70dbc2c642f3935e0bc617982f10cd619b4332852b05f61ada183c481075a130217ec05d00a6062a178c2f105e7199c4dd42f185e60bc417e89ae860b17f4146430386aa0fe217ec52b0c021894311866b0a620bf434a87f30d920c0a17ec51905f90c0e31b82c312210bf6261866b114e22a422f8d5c85f70cd44fa42f38cd619a4529852b14750bc62328a5485df10f420983f485db025c2238b6c858f075c8b5425d8c7e0fe2125c6530cb60c32121d08d0bd508e61ec8f8909f108d62b491c484670f6489c8c74845b11dc90b42298c0618d20a0c2db028108961c191fe834717ec2cb419d88e60b620a9c1111d19051e1b383d51d2d051626390b4828717dc91182870c02325a0a0ce9922da44b2092c1dd0a9102ee2fb826b0bdd02de1f48ec8814317f482d407d856e2df2013c0f700b23bb2007c0ed0bc10036313862f0892) (q (ReplayFast.packedGroup 6 0x39e25ebc60122b506e628f81b88ff741c43f544d189a21fea5eac6012155207628f881c8c37186c30e80da97a7480435b4bd1a35e036a5e7c6a105192f2629e80da96a72f3c5a983ff07fa304a5a9cd150806305a162c2c517920ff42018b52979f306469184011a2d2f0e77880db03d2392c4234bc1827214740f684e30376159471f895290370fa440d4bb784d217ba479c2871dae0a2a423c519108d006e00d88f28903006c2404a3b803628ea204c01b08111d4600d875090cb006c4324133803604ca275c01b09d5075600d81d485db006c1764ba5803637c25d1c01b18912e5600d91c08297006c0a5407d803601f22bec01b0af92e4e00d91c29723006c8954b8d803645da5c4c01b1e550d9600d83649703006c85f4b77803644d25b6c01b20c10b7e00d82de87cb006c1f24b6b8036427a5afc01b22292d3e00d911a91b3006c65048d3803638d2459c01b16ed1d1e00d87469117006c5af488780362e02441c01b1e3907a600d81e890ff006c786487780363ae2438c01b1ca1036e00d80da88bf006c22f4039803600e2435c01b1a6d1eee3e187ba90bb0b0c40c4855833e43ca425c5a71e69211e00d8d98907b356c34c8a448373006c0578f831c223a5c6f781b88c7b096415d8ca4882f0dbc20b863b0c7a32042c64821a19a3cea40ec0af1d2e06e41ea90fa903717d440b480d8bfa02bc14547b38d921ecc31b47e787b2379a3a5c03322c91c1e13590df01751b2e32d8e98816f02dc18e8f188cfb113c73440b78bea0fa405b85ed0afe3a422ddc1f31819169e00d85ba8a8b18648d144cf866e188435b44918a2239d2196c04301ce330a187c2f523b90c160809056858b15145a740d38cb61f9a068c4c92415033e1268a82818317dc2f540758a1e3d42038c433073501be27983f080370b1400d807100de0c542e540658cd20192039c60300bd01c600d8071058a0c54438407180de006c42e90bb0fda1fac3e18a2d104200ac7d882db00be2e0c43b406f901a1d2c162801b062a21c4435806f00361a2403a807300e2212c335869120421fac3008a2d0b8215fc02f8f6d1f6221da038c68900ea01cc03884dd061e3c5432d85c11a762dac35a887680df20343a5807300361a2403a807106562dac32c85c10c02196c18782c5062a21c4435884b0cd64082032c6032041006e00d886b05862032014c0af0609006e4068065107a0b1406880c100ea01cc03882cf062e13c42e3801b10ba08bc63084a519b9006e039806f003600a45d98ce3049e3f0a032c491108e212c2d3807500e23c5441e80d301a2033c060801b005219f426782cf098215342e3852b03da146432d885d0b920cf43178c870aca19dc11386cb08a2019440d87071039019603a807300e201bc03283a3045e318466e8b9d19b6339466f81c10876039c196808f1ba9211e27884dd11652056059807a8f4f374437845a7862e0b12248d1a505890c3e03a807109ba45f2162c30f058a211a187c4e702722db2162c2c510e2124442a84ed061d1246038806f099612440ef8815030a212c09485a6892312442a687a71f62469a248c49110fe212c3d3c4cb09ba2db409487a690ff12440ef884b102b01c403784dd03191246265807100de3f3c23687ed0f0e12440948ba3093e21fc706430f80e201bc0f6818c858b01cc03882c50aa20c3c86c42c5858a20462788d58858b034406082cf0b8e033c0398071067a221c40a85c701a2033c19e888701a618bc06082cf058a220c40886071f92341a162c5c701a2033c19e888701a618bc06082cf065e0b12443c073110e2364469881b065e3dfa40ac88b103a0b0c64542c580ea01cc0378cfb1a2234345db8ce705860b0416290388e0f361430388830e0e20525c3c61921292df61298ba496f309bc1934b718bee3d0c7a3487f8cd619b443f4b6d80de3f925b0cd8b1c1e18da4a9c51d0939253e30188ab915618d24a6c94d12a6131c4a74b5b96b630640788c0e96b7038c0728d0296b312940a64a6181e229825a2c089011e2ffa54cc503088e44ba530c0ef1965295621d83a093bf277c0fe8c212032443c7c24a319a5e18cc6854a1994d2295c5188d3f1431294e28a849c94870d245114a3ba29e41d2492c6031249288e036843b1bf9277e02989de942b31c462b854f18e5120632e848714291026204848121212856242803893eb34b43198d0493bf07f46ee49dd8d6e152a489c4c70996244a0a6c43b25c205324edc4350c66116a3fec5790ffa1b1a4e9c66916b1272e05d84491e6913fe02c822683e3431c15d84fe820f07c408349c1944e298452684c5147107ee0fd829904c1269e2fb858704d217aa3b8c0790ee200fc003498584d61d02488c449233923ce04a903291570ff42e848a9935a131c4ce48a7886a41ba433c43b115d21968c286b690c702341488dfe90c309ac8d548578676462241cd2170cae3d22112c4e704491aae33786aa906f457c76f481988aa18e240bc6191e11204e6698d05049a33c204fc0e5013d0e161c2840c90170c5c0c4480188920fc23ffc09105091ff630e8f08813f0ffc04f47fb88ee3dba04fc431013d1fc6167828485370a7c14d8cd68fcf1954260413b823e4b6a099c133027600e23a1c1bf0e851cbe34c872e88131a1c20447df837e45e2008c0ef00211f4e07790028fa3) (ReplayFast.packedGroup 6 0x26cc4758d8b136d08c610c8d930cda3202114c2191b2634e43f5849f0cda1a3452d8c810452166418b8231130220fc42088e5191215ac86e8d450a6a13741d5837106da084c4be8d1f073e11bc3b1864705ae1af2118c82117c226f2114cd390fea1ea43f986c90f7219b411889811306285c86e82291a8908c64108231137a0d0c931478b8bf63352392c5fb1ee5183679685271e460a743c54219843218343928ce50e4a198433686910fd628b43f6879b1152131c60789308e4b3e343a2421984323194392866d0d1a318409486910fda1e1c4989261125d1c9630682190df717ec86a4219843231943068113065b17e4196863d0b8a42845f888f0865b270c4d4899908da427210cc11318ca183434683170b8a19b464086910fda1e1c64b8d7f0fea1ea43f98e130432084419689c313aa23d469883430aa50cb633686910fe61ee41b4821b865a15c410d43699306362c472432d8d221fcc36487ed0f86253c10dcbe1137d08663368c810d221fb43c38c971afe4984026836708da17ec33085890b2e195c2b386510fca0cb48dd82d50df60864392821b19a50cb63c3866d08da49843f282d7025508662fd85970ace16241e683d1065a2ee46678ce90432345a196c66d1902162434887f50f521fb4196836913422f844bd43698f0e19b423692610fca013416b82d502561bec37c87250daa086c5cc834d19a10cb63c3866d10d2270c4d4886d130e275447a846d1ef60da411787e502522e7c67782d705aa320c1fe832d0f4a26da64bc9a112f62f844d44c81932225e45f0899898cb3e343064bf188a2455a5f0c4551a5d1836640860d17c2268c263899297c319b434887ed0f861ebc2b58b631a8e0d9c1088be1098e0bec4bd8c8b12612f8633686910fda1fac516879b115326343a281ed1332451c45485170a4a348c4bc474597e2263426489908c1b320430687450cda1a443f687871326268c347c68d24c204a4630460d8e8a320433686910fda1a343068c610252325c33690dd0ad61a443f687c319be1a3c6138c650d221fcc36487ed0f861e1c9308979133a253c5f08d1513291d16640866d0d221fb43c38745139a26f44d189931a5e35fc64b845108aa0d9c70889808e8b320433686910fda1f0c3c387eb0ad643746a28f2d06ce013c108860d192e1a3c64587451a5e11544bc883f08da0db4930913f0c8d348e63a898e9903348c261866d0d221fb43cd81390a3a12741b38b631902268a69ac13918c1348e69189a30cda1a443f6879b190134be0f087229a4719b47f490dc9a2b0cdc8c44d118a0e075c6fb4ce58a320e0a670c96d1b0e25da5e4c36f0fcd2eae1e883bb078e2eac67f923119f927be014830510191a3e34787ed0f8624f44f7899894b719b434787ed0f8626644e689ef9042337c4c34135827a04d42be40a19c222ddc0504745932220844bf460d8c1a26322cfc9ef2136278a118c72300ca115452d42298462261c30189d30452167c0fb825b0f061dac3a2453f8a7e2f2266fcd450ad6437466dc21106ce322a306c7c31a8a15ac86e90cd04220d9c4bd8c8b03f108c62b8860d046132a643582671f4d18f64e9863d00c9068606f8ca8805b00b40d044178996105a41ec51f1079276e07889da994303bc65045b781ce16da661c5131e9d00d601a90d6968b022c5a2413b860204ea655c43124e116a614885a8914f0a5c4534ca980923b4a653c0ed257108de1278236994b111c8fe42a1854240e2650c4331d65326e1289012972344645c84c9783f224da645c80d1d123a5a644c98712c631944c54c8783d206d2031c0ab00c5222e19c83371115318627681ed0a32318240ec3671039320e7da81df0aa532068b88729130231d44d84c7190d6422a632c6051b7931864058f8f0369316e0cf8f6691a3235479688d093df414402f42d184fa0b424f6c267041d1e464f6879113dd27b626584c913d9302e4b584cb12c92fc626584c713412d3e4e184cb1331299e3028a6694bf39148f542d989ce125c27382d9026528fe6c89261147d27de19788e28f23131c4fb44d589aa132c3c84a4194822fc20d0c035003e2e445a782630342036a0aac4dd02aa290632d916c867f290419f496f8cda25ba51ac657181615f24ffca350996297a4f9d0c5132927c64ff84cb13e11a1e50084cb13e5055634383ab02a9315e2738f6488cb17f477a442788ca109a626ce17136d31268d58ea90c3e0fc2122cc210489309602c805d0375304e5c481ba97a314bc5e84c0f8bf6434a606c2db170528be00691aa859b035406182cc848b28bc1224913818a0364234451b9226146a539c86b026629ca605c1350935300e33085792105090e6108242945f0a9c1434a298262421a26aca2f099228a21cac3950af908b626a822c97ff18047a54b6d86f22db230acc2117ee0a1a125c24b0c292fe606191589457016c0dd49058cc611e432e433f867e28aa28dc9050992241a1c8c3310666036a1bec51b0722125c24a837d02650e4628d847b10d604cc1c8849c97e715245f8c1d70a1513ae28e865709d6125a5f5c28709fe0a225f4c6671b052f9e76c818c97cb077406d48578a5e215c5e845ff88ca17fa2d5c1390b552f46276853108be2f425f1c85717c313b45efc8470a62117a3b6c3ab0ed92f7619585bc97b727d46944bd98a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38e21bdc6630a3a3d72199c60511550c362fb8f7085bb260c1b78994847b05dc24e41bb8c6224d20d1c467010a041a0acc68d0b95049e2e2823d024e0e246288a3a824f08f43f881a3047a1fc475e802b0376130c09389ed006600d40cd891b21e60cac199830d0d221fac5168159144e13547b6805e82b31a2c0ac848322b906ee11e87f11d7a0b7419a90ef0af60e340dd42dd847a1fc416e81a38346195c75e82db037639542be42dd8fe208f475e89ed03360d9c015872505b61a543f68787149211ac247907e847b08f41c4840d0e1108f6093823d081a044a11ec12702261fc4361812706f60b7444c9253066a08f216ec2dd12990dee3f886c30d0a19841c6837b24a60b7c2bc865d08d60b2c1e385f30b2e0d9c09386950fda1e1c40e88991842123c27588fa903b1b0c42a87f08d87049c089838d103a049c3f886c3129920762f9812706ce1fc4330869512e23ecc5274709824e044a33ac0a922dd049e09387f1146a296a093c675184e049c3f84675946a1fc438486750d220b6c40e89408e131c241958fcb128106ee054813720f5049e28c81ed024e27b40d1857d026e06ea4f6c5fb05b60e3446c857d13fe27b2093c2db033604c40a88d3d024d24ee09b8a2a837706d40dd819b015215f240ec7eb145a1fb43e1893b170624e2361c2db0af21984601881d0af2103492985f305b61b0c102800c94cf18048cf4a5b8d0a0b6c23fc3351e9643045e942dd980615e4929866105ba11fa4f9c3350e110b7616e88d892172a642f444e189c222d209ac657026a126a2bdc267171a246c2bd81a28b2f0f2c2cb423d84de246a006c23d001923ee47d890a93e30f1c8fb47f1843200ac34683170aba1fc446e491b871a0dec5c649198af227cc5c3490192361154480490784de2e0247dc7ed0f0e23ec4f889071c2e2462527c7ed0f0e23ec3f6878722ea27c447a4a3b8a3a068c09a8fd6946b17cc86a4a2f989a266250ecb5f243127c63f986c90fda1ddc4f84a178b8a23c247ec1d701b523ee47d8e1711f928160c7818b039a056a4f8c7c706ba0f544f849ff984208f447949f38b5a354c7a249f18c023d12361c6c311b125c62bc85f3078e0f2c16584eb1842090c11e8a2e8fe310341e582cb1f59032e04a8091017e032c3f849678186445a489c9131dbd253e0be91e4923b0f8c06d461f8c42187c06d42d180b20b4248bc571121b180c1ec90848f770f646ec87bb1b15232e23684c5219522d622f85648a37146c48e8917098a243223fc47f215922a6751842a9143049465e489998920d547544075871601d2434c5eb0bda16141f84845889e1b1a420c6690cda27c241fc32121b60cf23fdc44f0a95176e2c385a70bb602542aa472d833e144c24283ef0a15178e06c90a68bb7189c2d385e30bb6032c3fd46a98ce61aa439688049043226445088cb098a22d21acc66f06b120766338a3a8ff716142aa8d6d0c5d1e961f38ec88d1f180c533463da24a1a4a2f3c3ff0b3a28722cfc24f0541083e107801b0b8115768ee855d2355003600685ea8aab17ac2f680970b4d13ae2758fc71736094466644eb99c62df466343e5807e00f4003438f98f631e43198c6a86e3179c1ae432da3060e3c51a430d8cd2199c4ff42d78cd6199c527422989d6399a10cc219045225c2118c6050c162812114c2310452086437d892a84630864114823105ae25b449583710cce4474295897685af25b416b852b19c225941b7896285af0b5c3f6911d0d210b5e3c389650d1e259a118c2290d1a364c69a422985ae0c3411885f90432044c4b5832d12ca08a48518968865b302c19642d7861a086460582d6861b45c411842d78462086434a87ed0f861ebc4b681130ad60c3471c423184620864605821912d6086434a87f50f521fb43cd878704620b5c1f2896312ca320c89b896887cb044c09489651b221c944b442d7843208c44b6896512d6105c4b142318432364c4b3896b12c625cc22a80d0845b144c0cf91c88433086402f421b898e208210cc219045a14ac10d8230845b044c10dc21b04320f9411682291a8215542cf863d05ae44ea359cd911c2e175e094881c85af19b434885fd0fe61ee485185c505ad167e2fe89c3214626da2aac9990c7a17144ca43e584360864114866d0d220dc46c985fd0fd628b44e683e5228e14ac4e843e5932626f485189b086e31a443f687c30f5e0da21b6c51f1ec1082e23b820a86d315ac5b1830d99b630da114c47f1d320f94359421b8432086c114852b046319b44a0893d04621a42114c21b0df6086410d8d930a5608a433686910fd628b4186898b228e261a186c66d0d221fac51687ed0f5e490c1869147139908a61148978861b19b434887ed0f5e490c4e842318fd628b48a3421b822619b410d82191b261a443f687c30f360c3411887250b8a27cc2b88369099626bc23783d91a7e1f9486485d686d3263c1ec8dd9169d0c364bc84cb12fd08c633686910fda1ebc11484cb248626f2114c66d0d221fb43e18845132615ac5b18d47009e0dac1188229131d08c629a87fb1339086e10d811284530f642aa860c843708a469c87f30f72086c4c385c506d1086e11882290cc234e43f58a2d0fe61ee43f68787043219b434684dd0b8a1c9418b82d708de385c1ec821b1a4a275418683f71f6e167c169915085af) (ReplayFast.packedGroup 6 0xd04673450d818e1ad46bd850d024931a66098c65981e33c405e8b9f0fa6301407a8cad01fe33bc2a780f719b218ac3a586d90f0a276c3fc8cf319da0d6c1a08ce70d6a36a480385ad1db9306e2188cec8fa702f438ace2f173d1c1657886a2858303fc7508cee817b03cc60280ff19de00246748403181e33c407d8cad0a9e037475086e10dca1c743c2845701723a7a004c009076a33aa004c0f3180a022407d8cad01fa33646078cf101fe33bc06e8c1b19d200241fd83ff19da0d548f985f909e632140df80bd2362065c61c8111189902f6219806d0e2a1c143c280bd05821f4a004c0ff19de10cc07d8cad01e630146078cf119421e043bf8dfb0dba3f7461c8c2b00120e6c2528c4d82be318a615c0f318ca301260dc0fb195a03cc60280ff19de100c65087811bf61d6c8dc8d4918c6057c61c4c0f87a2303c6028b9f189a30aa023ccd91982306c70c8046989b303c60280ff189a33ba633cc8523ea33b2632c0dd0139312624f84b10b6e318a607c3bb189218ae07a8cad01ee33640798b9f01fe33bc675843300da037406380c5008622bc03d85990d9e1b6436987570f0a303c3198cf31d2218ac67385cd03864ad43c98cd70bca33b2607c0ff19de1d843c1849f01ea32b407b8cd9086601b406e8af12396116c676854d058e321404581bf194e003c4318ce719e6303c66b4c5b877633aa626c40318930f1c6744c258da61dca60dcb9f1f5a4a746604c13876633a20b6c16d18c5303e2f28319252616947ca4c0b876633aa5b7ce6f190910a61e68cf081ff03fc07c8c05020632b45cf803d248a1b4436e80ff173e03e45b78c04828f15ac057842908a2051a5f2c65f0e5d2dc60cf8b708053163c2c6821100512dae7088367200927763a3801b13b902ae133826f148902862fe8b6b015602825c6c0e71ba9175e2378fcf0fda1e1c3cd92610bae35fa188c311206117e628391c68afb11045f244d99aca13621d0ceb1074234642ce8ce884433094110437f9a820cd487990ef10aa066c1c9837f04de099c089439387261034854437f8bf215f41bf8b8c980700ac5e94bfd843243c44e94bf19116120a5f0c21f043a00e2091c65d1ad6048c5ca4bc381ce02025dec06d011e10dc6ff4a4188060dd636f875b1bf60d242ef83750b3246423a8c1171c521d424fec2a5201124764fe908088c73d1c32c80ba87d3144c2fa83e9123a290432686571a9e118a5dcc19f1f66193c193452386de148a3d9c6030f652e6e09c920897331fe475b8ffe8e0f3d641418d4e84e709cc11142438fda1fac3cd8a2d0e0d0036610800d04851fe621883fd0ff12e4e25d8f8e8e97010c03d922f01ce32ba208c74b1ad5103e207841096fb03545be4b8798b6152a5c0c44b22c12df606182ce96f712945bd4b6d81b238ea538d1dd203a0a12535cea307e1299e07f91b6893321ac24c4a4f85523632525c2c312a9292622991cd1b1928fe33f869a8c5f110c31748e19b3e23820c2cec70309138e32b905d10d5125632f8de8870314542718a7310d60e0424a44e18a2a13821cac3950269289e0fe82428c37181c53541478a46051c8424029901a00a41b382a51dbe3842184c2c31279092e33f865f04960c22269c4d30c3604f609e838b093501d609e80748d771aec5d0414188f2050223fc2db108a11fa4fecdf5174127be4e2904b1335211616d83351e6521062fa83e902a920de71c805e902f41e402f47ff84ce44ca394d1010e52422c1bc865709051e4604a87fe8c372db45c943e78a3207b472943778bea0f9c1bb927a8157147c0559052815b02b423080ad0c3607b4377461b89da02b2231c5f51ac617a476480a500350fe60cd832682ab21142f44119815e17d428f89ef101a00a47c181b704ca09a476f8119059e31a4525842c815b45c410c83f9015a1a443f687af02aa02bc2fa8361130a08442c8858f06ce159c41b8e1087f305543468317015e0fec4fe8471183630ac5de415582aa45c40dd4155a2e208642fa815507d2464c40b83f882ab464c10c857f0bea326434a87ed0f0e147c4978f5506ce118c30d81e702aa06645138971036a19f409486010c323e2c51f40ad8bea199c33688410f22253405643f9923a195c1fc4a3b8bea147c831891c88c7118c6d74a2b8afe186a513c19b026206d2500c5f507c6110c93d49ff91161d424fec3c7079a384233ecffb084209bc01c461b8c3619f24b8c13717f924761f48e988cfb17d421085e9237e24721fcc51f07d20fe40cf8a410cf9222e01b906c8e1345043fa468792e22e32056ca010d0e132475a89fc814f17d41358361015a029c384809116be2e4486d888b0c3e0f8c2f649ed84d620fa4b8c26f172125362bf8619243e0eac8ee9094923702b41c38e008e0f393453384f4816f0fa405d87070cae02da389c71307f123ee13591a30c3a20fa455c4171329226630091a2893b0e2c24e481d845e272210dc66b0435124e1b784928ffb181c37547f19eca26ba3d2c7ed0fe61f0c36488aa8e4b131c487459784a2165a2bdc5f30af51c262c287a48d8714645e1468b8a32321a318cef11825143628685648b530d2c65545978866404a2bdc0d90ff9050642a814089d703a42d44027a492009a247ce39174229c20dec1bd0a85120e05d89cb07e1050e1358142861b198c186438d9fd2)) (q (ReplayFast.packedGroup 6 0x124002854d0006044404e86db0dc21d5c38e81e50172070c673844b148e075443b8ced19264b42088c401148e33b2004c009094a33ac00280490a9a044404e86e10e3a16cc08bc1ed195904462018cef07721c52004c005009204443b386e10012027467583fb080233b46a984f3148e32140e28152822300142a68d710e3a1bc42d98123190900261a480490a9a46e41cd8cef017215847558cac800b2bc40028009081e044208ac77301be3b42088c005001210f40018468818f1d144f7405582c633c2004c05502be2e7c0048ce919da0d2c00283b719d610dc0638c050ee6100407b86cf093e1d5c1ed844103b63faa063cced000a0edc6758437001233a4001805502be2e7c0218067011e02440d781ab195a32140739245037e1b3c3d5844103b60a3c06d405599da001463183cd076e0f3c6788ceb173e12940048ce90086068460281af035632b464287a7248900261e1800599de044467880050a9e32b40ae8c6319de0444678800919d2045c67584a50796031c5cf4005801233a4677800502ba318c02a800919d204446788115094a302a08ac005022e33ac08a81c50401045e0048c12822b04446788cef0002015c3678115069a2e7a08ac171000b002467483cb0009015e3b086ff073600540a44005973e33bc65680ef001233a40888cf100ae30140d58c85037e3a7c38e86d51d823304002818c80af03bc01e87730da21b5436e871d013a166c3a183fb18cd001608b8b9f001233a40888cf119de04e40018af10356386c64281bf1d3e1c6c38c871f0e3a1b4c3868785248a00140cb84f30f9635d467589271942165424f83fb04ee088c20882d117d500260048cad02e200246568cef06022e7a004c367022233c4677813915e2153c08a8c6303b6057c5cf83d3245e35d422584bb0d9e1b5427985490eae3ab438e8b991ab200246768821190a0d6c8eb85030e8616c4602805705bd04560e08cef022233c474f87190e1a1b747508c050356045464241118222316a004c44b058e075c67680090a8504461e3816318c605d46568cef02f22e7c21980ef19d2010c9178349115e1b3c36886d30dfe3b546028c830b6e129c25481c100ce03bc04581111bbe1af416a85750fca390c3a7919b05d50c060d78ed518090b061a78bbd23d60f7414786090b9a4804679425d82be2e7a063c927018e35c465686f104030694642411f82ba32b207fd22f07fa0d2c7df86d081f7129407bd23d0ee503d60b88cac818730bc4ff40bd82d2318a038c4030b7d011e70c8ea0801313cc7ff4003801233a40388cad01fe33bc00180fd01e6336460284031d421b943c2904519e613646404003817a32140048ce90006011c0388cad01ea03fc67780dd173e1d2c76a86cf0daa3014731871d01ee079466c854d0682259c67384f30276065c0888c62817b00246748003008e01c465680f50cb2195432d80ff19de037457880bd173e019c3a58ed50da6301407b862b014a33649288a4719ae33b421888628013030c0048b9e81eb070c0e08ce70276318a061c07100ee030c1e3818c818f12942db40c38006011c061811f05b6056a038c0c7018a030c4418c0501f61c52023c0ff19de127c0238ce900e22e7c91786cf0daa1d8437f871d0f0633ac25784bb19e2318c10086f119ce321491981c9187203d4091c1a5195903d62a7904680e3011c67480ff19de037407980fb00e230146568ceb095e12ec6788c630a9e0b04370871d0b6501c60238ce901e6301402480ff19de100c24f87830ec61b74615404781fe33bc02380558866302a023c49f000603fc677804700aa33c425784b119d6318c1e48b9f124e35c4091405580e2130c00186550cb602fc02a80f509820d4c5af40f581e6301402a849f000603fc67780bf097633ac0af8c39008a231c676835516bd01c6023849f000603fc6778b9f00e232b412e8c63097633ac493871d1d3e06fc07a425d81fe33bc0388cad0382491c100c49f0246000a038c49f0006031c06180c5110630143b986cf0ec21bfc0388c6302471bc407ac31b190901c624f80030cb203fc67780c7060212ec6758071236636a4739834719da0c6429a825c808f127c00186590caa196c07f8cef018e031405f8af119ce03d4602831f195a03ec4598b9f19b20a5410081c70392321463184bb19d61dcc367876100e246cc1a38ced0bf2048c1fd804684032e7c01e8089000603748de8fad040230ea18fcce7063e2e7c07e84b38682336218fc1c301ea3014044800301fe33bc06e8067007a12cc678854f248a1b3c36a87ab0e3a0a6c3a1831f190903d607b80f519b20d0465644b3895e3124675400381fe33bc3e98c0501ee03d466c8cad18ca33a400184b3096a3202259caf1086a10cc2188cf319d633b425984b9083227ea25ac0030fa630146328ce900b6303c67880bd173e03d465680ff19de153c07b8cd901ba2bc425a9245187a1b64319878519e6115c74883fb171e169225ac003093e319467487d3180a03d465680bd173e03fc67780bf15e200fc0208c39198231a467585b718c612f425a87508007303c67880bd173e1f4c60280f5195a03fc677854f01ee336403380dd18d233ac219850d19e60a5c31989db187a1df4001803f0f5630e40df8c8383563212286c0ff0fa6301460780f5195a03dc66c850d1903) (ReplayFast.packedGroup 6 0x1c60028e771871004e03380128013015467382a30386005c676808f000a30e40048b9f00ce00fc07380139bc64912004c01319d2015467382a3016633c41da8ceb00da00240e1801719da023c747401380aa339c15181c3016633c400b8ced011e001461c848d00e22e7c009800b00da33ac05e83fd01cb0ee467740bd802e33b41a58005187201341b9875d0df204b2009c01719da023c0598cf100aa339c0e182a300e22e7c00980ef00a30f3c6774013802e33b404781c3054601c45cf834b000a30e4246804d1bfe1ba437b875b1bd60dcc1fd8401180a01441a087e319b2004c5c28b4919ad01c603380e71bc6027202ac0b303be00140c783cf016633c400b8ced000a30e40018cef002a03bc2a78c05012221dc6798071173e00fc08f9245187a33a436786d90c66016c39d878519b201545c282d119ae33040fb8b4880e3005460280b319e233bc077801719da001461c807119d60f2c67483fd02da0ff46a440718006024443b8cf303ba005c676844b01b61d1c1548cd719b218cc2d4807081670eec675801719da001461c83c709da02cc24f84b12366048c63140b3879a33a400b8ced077633ac1a7843719de03bc1fe83d1173e48bc45786cf0db21b4c2cc87610eae1e147ff83dd0ba613cc3018cf3089e06f416040b197e6150200bc017180a047400a40178166111c08e8cef017a32b40728ce9002e001461c80b1093e12bc2588ceb18c610cc75881239ae64632058c0bd195a005c0028c39016233ac6a98a4709e60ef464287df173d02c605e8017000a2bc40588b9f22fe048c2ac81b51eba141c891412381622e7c028811d19de10cc03680bd195a03bc0028c39058e32140da810d0a26150c0ee8ce71dde335c5c284b28163047467780e519d202f46568005187248bc3678e63016215341638b6e8163047467780e519d248bc36a871d086601b405e8cad01de025c001814901b60a3c0918c850a0e17e42a583f500460d8c30f8f350161048e04581bf171904761e68016817b005c1e6801719de316c00b80bd0866005c08e80e519d2048c5cf922f0da603ac03380030abe0b1c1768c85051e022c0e28dfe824705fc00b411d81ca33a400b811d0d9e48bc091411d893e039467480170ec21e0c2578cea81cb0f1c00b4071876a33a200bc01700e23014059c41d08361c1200bc447000a30e400b8c85021a01c46028cf100060394674811d016245fc0118b9f0fc611141f886f3016613cc752411d81ca33a422380051872005c642810d00e2301467887e30de6398c0b18cad036204741fa84f3032e02cc0e2857318c605945cf4163800a30e46788017190a04343f186f702c504765788f5c81cb01c4602800315e2083420a8f5d239d02d65af8326802f03946778cf100e2301422385071ebe33a40028c39091a01340eb8003012e036c05a8c6302161f8c37986fd0e761d843af91b919d6354c6bb83fb06e6005c2e6828f04da098466b40b580e2301487b8071180a069c6568507023a111c7af8ce903ae000c04b80db01ca33bc6788051016a0fec20e81750aae09b434388770aa905d60028c39091a01341a3835b06e633ac0b6c75b0f02328205ac071180a014467880e519de069c656854f0a0e04742238f5f19d2001461c848d03ae025c001917f238e291c1fa834719d6212c05a861f093e1fea072caf1000601c46028413012e141c0eb85f905de008c2c280b10bee3cd46a7861f1bad01c638a83cf002b1c541e58cef19d23a8436f86f71daa2e7c0028c39008a0054678812b000a30e4085816c802b3a8436f86f701ca12343f1801500e1058e0028c390e1e39ba0a9c2ab056e320466c414983b6074463185b31959048e0bf8b9e823f48bc71587f882230edc67740b9877233aa04ec043248900261e28cee800b00142a68009180a06bc0d58cad190a06fc04e8ce9017233bc07781e50e361b4c9178b9f022205e46784111800a002460280b9035e14642618564817302746748009180a06bc65681ab190a06fc002854d079e2e7c02180e71db6079204ec009180a06bc65681ab190a06fc002809d017203d61e28b9e8173153407381e50e361b4c05c8ec1198102e620f8af10e0d02760048c05035e32b40d58c85037e022c002854d19de03bc0f2871b0e3e1b4c3c280b919d601b42198dd5013a2e7c5e18ec100aa116c15f8cc105a2336204eccef017233ac2198009180a06bc65680050a9a03bc0bc809d19e102e605c83b5173d02e60048c05035e32b40d58c85037e00142a68cef01de079438d86d300062bc47608cc11c36434a02ac3fb0832306c22b400980121c52024c3c119e1002607a805519de00140048ce9009205e4678854d076a33ac219809d989a07042d984a500ae1c5a02ac009078a33a2024c0e1022d002600480df01c203d45cf4009800a0024678804918c605e42a68b9f1daa33bc2b18cad0b66309438d404980aa00260048c630092097464280050a9a1dcc36a871d0e86047a024c00918c60d9c002854d00062bc40e981a5195a0274675804907f6100c2008cef19da2e940af8b9f0ee61b3c36a8d4f0a0e1d8438e914d03ca09b42ee80b921720e8424f8eac8093012408a825c813b069465680930012318c02480050a9a000c08883fb013a1b8438e81e50386339c2258391172504460d28cad0126))) (q (q (ReplayFast.packedGroup 6 0x24ac4a082290a5606ea009c013126a24f400c893e8027114449b8009059624fc49e893108aa24b40568eb5125e132c34a8d0503c61fcc3fa87f70b960d9c36487a90eaa0eac31b801307a5002649f866b0596006c004893d0e4640843008223003a34142e5831702ee005400c8934803b24fc26484c7126a2f04497401b927e19ac34887ed0f0e13b400484e7126a04a47bd892e8033237416180170e4619ac33389310a56250200bc45107cd00562a68455002a044c496882503d6079c51540158a9a0b94228801707a60e641d585b5002a13242a783a311d1005e089892d104a28a42bf83870cf9004e172859908a20f441df817d02d6002c49a8a150026154c51881c10299004e2a78345196607245ac400b8a321592004c93f127a24dc16585cb093e1c8c81084350c02088c2cc800900160c5c5d58c6113ea132449a400b85ca166434887ed0f5e1c8c81084350016005c03680130032006c6238bb318e6012c08580eb115e3b042c686cf104615bc2b686b880371c8c8108435002e0e6434485990d221fcc36484510c02088c2768bab078e24d440c81130afe3e6c2e082f5125a018c1bb8686803310d400c816f1755006630089f517660be4075859f19c5004e1cc86890d221fb43d7872308a2408430084c30992004c1e9893506ce16342b385c105f207b40c7401785ca166434887eb0f1e005c26184c9098e004c49a80190766294c497401985ca2eb467f80eb05f208dc66e4017802a139c255892e802b16645d98d0b01d616d411b8ce28027130c264818703da24d2005c4510c020f2c1e883bf0016310c67f8a31009605f40b584c9098e32cc5308dcd18dd002e0058cfd1a1205ac2528c6c8017162c2ef87630ece372c6b8800b002a05ac6828013188100566398c29002712843f2810f0fc5002e2528c4713ea1f740be8cb480131a443f687af199216446a383170ade0b940028b9703060efc0b58ccd1996129462e40058b3210d407588af245e332c36785b51bb608ec65f40038c0e181448f40018002304c0048cf1000a30e40018b9f007e000400b8ced091a03fc088400987760002001c3bf00030024656800102ca2e7c0028c39007e000c00b8ced19d60d3c0048cad01ee12fc6028dcb034e3214086812a80070024656800102d2002c5cf849f001232b40028019003e28140f68003207e006a001c01d001232b400081cd19d6000c00a8c0519de016c0098ce88033127c0058019001232b400081cd002e01248f4815b1f1e042402885130a1501466788b9f000a30e401f849f001232b42a08d611ab233bc075807b0da2372c09684c524d101260048cad0002073424f800b19d600645cf8005187200fc00b8ced069e01b40478151003640fc0018c050122069c642810d002a33bc1e980eb06ae01ec2dd8038802b458c19d887e800700246568001039a005c6768ceb069e10dc00180150ee611046b091630d9e234c27986b50eae324c1f0401b80162e7c0028c39007e000c00d8c05002a045422083fb08d1006e00283a7001232b4678849f002e069c0d8850b0a82356406340198012045a005c009195a0594000cceb001232b4631800b000212940bf8cf080030004631801719da33ac8d980051872005c676834f086e000c3b187670ede35c41ee86f124663214673809310ee0c74649400b98c633ac00b8ced000a30e45cf803f001600648d9400b973e00046318ceb093e12946788009195a157c0e88005187200fc00b8ced19d60d3c21b83cd19de03ac03d86cf0db21d843ab878523d61e541ee800b08b1004e0048cad03a2005c6768437245e03ac36786d9115e1d5c3c287931ffe472c005c60309e645546794001800a30e4631801719da33ac21b800119de002c6748401180a004c5cf801b094a10a200dc04d1d6200663b3876b1ae21b6440a91308027001461c810b002e33b421b8009195a069c0bf8c8519e2071425287e300ae1bca005cc63000233bc675800b180a03d400b8ced078203ec678400b98c60004677801719da33ac21b8009195a001461c8af1034e32140e2800b19b20f145cf803f01d20124252807b00ae1b3a005c05b050238b2000c3fb000a30e4085801719da33ac1a7806d001232b4047800307fe0ff46028ce9041a069c64281c5001603ac0788b9f19b205fc13a827d19e2335c66084a5000207dc00c400b838a33ac0048cad002e33b40058703177a0a3c0e88883089e33cc14b829d19b209d466b400b838a001461c8ceb001232b489884a519e205fc5cf803f0e1601ea004c01719da002421b843119d633bc00583b119d1002e059801719da002421c8cf319e2001461c800b173e00fc92286d10e4210bc001848d06960dcc20083d7180a1f7c0488c8503ae054c06d400b802e33b4004843719d610c40724009801233cc02a8ce7038602cc678801719da023c0028c390006002c5cf803f01ce491400986d10daa0a5414d86dd0e3a336400d80710292075c602854f190a09d467784451c7e33a2005c00919e6015467380b303be001400180e10016014414d811d0035002e0598cf1002e33b40028c39001601b467580b919de0ed4674848d07fa02f205cc06d0171038605981df000a03bc07080ed19de301466c8091029604760ed818880a3015467380b319e2070c00b8ced011e1eac38b8e9f00a1) (ReplayFast.packedGroup 6 0xe2c435804904ce43bc16b4179899201420bac9bd0992268a0b6c7eb145a44220b4c2ab149d058e7e08bba802b084400a40b9833e02e2071cf1301e2038c5aa41539072049a0a8c2c32295053680c8a70829714745cd414980aa27820a3c583041d048e04a890681ff15fc2ed40ab8ae230d2028c0ab00a2171c4df40ab80a226fc055805f138601944e2821901fe17144de40ab80ca25fc0558991024626f41b78051137e15fc49a89c31e6a02ec30083d511da0b0c31b90050fae08443bb8c2d06c1048e015893481570dec49a4077a28e426c44c805e803b1e1c3cd801c80cb01dc032893521de43cc16d88591c16066c055406580ca26f409180ad1389048e24a8934814f1f6c84d4077938e270c49a807700be0db403889bc80ef01444df80770c0218744e1893506da02bc08c826b137a23b43a0821105863b7c5b5407780a226fc8d1893480a3166402889c7014e27145c587eb145a01dc6cd896a80ef270c2cc80a700a227145c587eb145a1fb43e189c720b201dc16d8b8300bd029e02889c71386029c4b58fd1100a1ef42e489bd0ffa23b2053c12300a2271c4e186070cde23b416191d3100618dc03b87d705b6017c3e18b8280ef24d4195919680a301444e1406586da24d2028c077138a029c4de8669126a23b4161806500a24082053c93500ee271473f90bb218e0d9c3f687f304221ebc053897f0d5e44044c840a78bfa029c3d9805e80ef01dc091c5c9137901de32f893509e2356418a88ed12d60b0c09184511bd225fc03b899122021ca41b3805f0c06043203bc22f0cee197c357836f0f5a1edc08687970e72180430185a304ae017c1cc80770bee09ac7ae83d3082a17b2095c67908fd0146028805e81ff25fc07f86010c0a271c09583351b1904ae2e6897f138a04ac4d0866b043601247f48990825718144e38603137e180442c812b132214d461f89ae82570eac33190e108ee134a07fc0ff025627140a3866b1b2626820a3c56b0b9a1a443d28048825715ac27288ed058618dc3eb87af0f8616342e8836707b21fc207fc99124860dbc49a87ad0fce1e8c4d780ff017a271a091c65f126a1cbc4bf812b21e6211419a885521de3d2c0c8805f135e0964091412b926a23b433c896b0c721f6439a87bd0b8e26fc6988d8b0422017c1b08ff7099e3b5a091c60109f9047e49080031249047684c8636822f037c600877081f726e407d89aa80e701cc4f041158c3e212a07dc0fb131104467a48126821f457c76b410d8dd63de45d040ff908a43bc6c4805e81f731d402f40f79b76387c80b40f59b760fc2076c04504bd0396351864f0641038653c926d152902f60cf8605099a149c12c83d501731b2c19340ab8156098c05040718c0a147c2fe814680b7468c02f405792e608bc47a4055927a0154038802b00bd012e02a85790be6016c4db804b13322d3c02b8da481670e140934071927a012c0388b4f0b9a1a543f6879b04320b6c02d89b700aa2664211836d13c6261c8a490f280e3015449e85fb21aa015202dc0711386012c4cc805b00aa049c0cf85211352149426389e320ce064c094832b19863884192407180e20154330854d022617ec7d94071927a21bc02a805b024e018e2bc80bb043a087c92a83ef0071016e2888e6b00ab012c4cc89cd00aa26a4263866b1f9e1fb43d787870f8642d44c3805b00be0da40fc405b80b6270c03189cd00aa26a40258999098e3f3c3f68787216a0fa44c3405b80c6273402a89a9009626642638fcf0fda1e1c85a89871476016a031c9cd00aa26a40258999098e3f3c3f68787216a261c4db85d71279015603889d52176273402a89c300e227542b48669009626643f687f30fd61ebc3dc82fb130e02b429589e30a4226dc237864705a6018c1cc87cf04563f6c1958fca80e301544e180710a4226da038c68d139a01544e183ab000a012c4cc806312e6109c05682190a8a1a444c385f713c61fb43f5836f065e1ebc516858d04d616f2031c4d700962664906852b0cb6278c2118db680ab01544e689d521761fb43cd87870096266420b89870996016c038893d00c60d9c51788410c961242031c04b1332132c03140718096266420b898713aa42ec3f6879b0f0e132c29a8a2f06ce018c49e40558096266426589cd082e1a544c387ed0f0e016c2bf807106ce28bc40d805480e3016c02589990996273434a87ed0f361e1c3468417130e0014031c01d015e38044db405b8096266426589cd0d2a1fb43e187af082e261c02f856b186e38e41088367191624f202bc46f0485015638989e280a31804430404b809601444e6851d06be3d842f9811280a301446c989a880a33fa4335917100921ca449e404ba2e214547c689cd1b2617fc5cd8bc106ce1ca4024cb6300bd007e1178000803b11bc359401b9416281c3018a088007000c490401981520a2200acdb11ef9004e2898b708013180c1618b60800b002449e8937127e088c16588dd00260b0c66485cb062e0b9400a8537199a405431d856f03062d9c8108005172d005649a84c90c7e1db44984013978213b4111893f0a3224f449b800911ba431c1658939104a24bc1848cc9199a0c5c42b84c7128224c439b88430756055c11586011e2a42aa004c93d0c52002449884dd001224f449f893111ba209400991570e4619a433686671272)) (q (ReplayFast.packedGroup 6 0x23479687c50f6238e41b387ef0d2a05146db87c90f42022c04781e109a214840eb41f7811a00d4045808f00be3cb43e287c90fde1ec43d08db70d221a5471c84c3028a0d9c10581eb03c22294790852105e107ae01a8849099601420dbc035028a132c6c9889e827b36dc0f088d6811b017c046886d027a21e2046c2010cc207dc42f81eb0fda1f0c01a808d041e274c41981b70d45083e047808d20762352100c1f710be07ac3f687c3006a0864047808d119e15c419a8bff0bb107e613384e283ef171442d41eb806a086434886950cd2051442f81e1006a06ec3b688c3099622720f0c0350d2a14ac0a241d791823c8445241c5811e02247a941938116023c0c941b78f361ddc0478089038a22f42928511036d0716045808f1e4213ec239889f1b2622b20dbc8c51e52224a0c9c8491e42214209ec035011e0234811403590e607144118be5027a023c0448193006a0c5460b4035827a02240478193011a30241358b45063a30740cc8263006a359c0db85470a8207ac2208d9303c2307c0fb8455065e22220dbc5c717a5064e01a819304d6448a0c9c035027a1d940cc81b70326448a0dbc31b088e197c1fa8a6b130a19fc33c853283270d84015919511622fc201ac13d010e022c044808d0a26067c6618013168a06dc5fd826704c62f9401a8b89026e0fac6b6413d810e197c0eb813d0326028c29d8fb304f614e4192833701b5064e04380a90146078c057865f0116023c0469123192a09ec716819283c73d1c13582e3064a0ce408a41938116023c0469123192a31fc13a8343193d04f60eb80af027a064c0fc808b011e2334460889703c63cbc6c9877520d622920fcc1d7027a064c05180a9015e014404381f91e8e17dc13582e30aaa21dc19241f9811e07e44478e251125064e045808f11b622fc27c879f0f421efc4048d9b11120b6c7d28f47065623443558192827b075c100813d11b6023c00988d5219e409209ec0a9015e144c0438013006a47240df848521b221e4047808d027a224c43e8673065e417a09ecf2f027a1dd483888848403144c0eb80a9015e023c04688c9119a080400991c9118a2a6430285d521b21efc440880721350806043850b090e12140df41f98116023c0448f29027a1dd48a288bc83ef022c047808911b623044528f291e622da20f5c08b1122231446488cd047222e207fc0ff0175078e045808f0112236c46088b71e523cc46ca41e1811e225444b88931c4a067c44741d7835a197c20386a283ab149489141c5880e3da20c9c5c310bd04f60478089011a3d0479441238cae11e405ac47b090501de79380b51a65012e0258077125601d610c80ad0e51012e0288077043204f4091804b015a25ec0c88123043201dc03a80ad1e4e25f2091c21900ee02b43948123043201dc03a81c5027b314409e826f18e20e2c880413d864e064c32d813c838b16e43f986c909920644793895708aa078440c4193864e0b84638407598a201d2091c66d0096048c4aa84550e46292c46f41238cda01dc628804b015a08642fb826b002607144d484550e460aec00c8c7080ef012c056821900a2075403b897b002625f479383f3016b06441ea846280ef447434887eb145a086420b898d12ca439c4ce854503c5012e10c80b50246364c0eb819303d636dc3f58a2d03e2012c497807712c907c620b805083d7014420b899c83af39fc1b7899d21761fac5168d9b12c9064e6c9812311560142091cd9300a202d40568123131602b40eb819313ce07961978fca832702b410c84cb1b4a1fb43f587f50f3628b43d4819313d621ec43e801313d239345b48be90aa61aac849860f038e16820ebc94b1286251c0c9c32f0996064a091c0ad125a086405a80ad131636dc3f58a2d12c6226484d40b580a208640918d930d1a162405a81d703c70864346896f0292115420b872303e226520ebc219015a075c091868d0b1202d44b7814913061a4486387f304221b2429a826b1fee0aec31b860116da21a2091c0ad125a1a342c48219016a048c056894912b239fc1b3836f0e5626420ebc2190bee24d4056868d0b12086405a85f7125a048e49c8e7f082e0d9c395892e816b25342fb800480eb01d4396819f024602d20eac935125e105c49641cd9c460a320e2c0370bee161c13481bc837f287401c415d82ba31120dec5eb100217ba0ddc5c513e506d626e920c83631ffc08941a180c2014c1e94197955e1a8a0c7ca411d4106260fe84fe82ff197c33c8b8082f3171c76e417584ce0c8202bc05713a9054e32a8f328297221c432414582fe05d42618219028a1a1429882db0d2e14bc09c86c2828b05fc10c81750a2a198c26181890cd61a443f687af0f362f040a981ed184e051464e814b0e7a0b6c0cc846b08f605e41b3893b032229cc13383210c5a36e427b90e1091e29620a9c17f02ea130c0c78153043a087c2fd889b0701063e0bf8175028a32740a583670cb6017c335869116c61b340ce8a56831326b40c4805e82ff05fc2638997043205d40bf84c70986063c4ce86cd1331063e75e82db0d0a1a5c5ef417f80be05fc4d681898d9a26a20bfc1750a32309c10c817510ae296a0bac74502ea08620bcc47d08f62f840a941758272044c2618179044a05d409385fb0712087410f889b093105e608984c302f2213c4a98f3706ce) (ReplayFast.packedGroup 6 0x2bf20a5c76917f1022632782a9011104f66ab82a90c9e0c1419040c782ca0efc1e88171157a2c6c59084a50279027e32f8663018d00f60da865f0cc6027c10e803d005225d204fc1b504361a74926864b05523b5c3768e73215500f60da821b16da1a7444d8b7d0cbe0c5c9268649162e087435b8535029646244388619159a4b0476b8b1f038649ac3768aa100ce000401e829f05ce0eac04f8abd163a12c418183d2843b06d410d8b6d249a193c799869f0c961a7407291dd209e42aa10dcb7d0cbe0c5c331893f125600a42998941065e2c5a0dad24d0c9a0eac0da420f8cc209ca0fbc1f70c16180c537420b94c61a3c53241f78c3629a20f8c13702620a9c8ed869f0c921a74326889b1dbe3b5c5b69267047e00e40f8817b02c2159418383a907a616bc5bb86b7016107c65448e2f1541078e16d912100bd068e8cb80a306560d842de8c908147028c054919705b60e447a389cb0336169a0abc6050f8a201440f4115866a0b6c34b8c02815b1a34422800480ef0b845bc4029805201dc056868d000a19843978029043202b4346800524a6049c6dd8f1b022a144c0cf8d7d087e00e208ac029015a1a340028317043215740008919125624e411788dc815b0864052c68d005615142e540878122028c05481e30336066408a402980521a344228005005243bc03b91bf10aa211487982db066a01cc330857924a2021c093815717ee3f6c0d140878be615e433090ef04de43cc0cd82db1c160ca419a80730a3e0dfc5d1808701b60294893820112e21a1a014c0290b8a296a014c0d30fea1ea43f6879b00ee43bc879885504b2064401480ad143226f44c984cb041d02b606987ed0f8601dc056805f0ad607da056c0d30fda1e6c0f88b6912f900a603b80ad21de099c8df8028815b044c03bc077184e02b45f1884514b502b603b8c27043217dc28c852503da2f4428b80d90c42099443440778a56082c10c8a35125e086c05680768437082c10c8a35126d082e29280d30fda1e6c29590f303221a9400b895109ed01de49b892d043624c2039c20b00e601dc2f9864921a501ce3428219043a082c29286790d02275c32489cf1372017c039893f1bd249043f38988843b089410e8d41041508761058679043a1bec4b0421d8cf2082c292868113ae1a144ba89b913121eec47b420fa0522602105c20b041e089410f86650d260144384868504320874496422580aa083a10fc20f0d0a08643248698843b194432a821c841f19e40a48679127e194432a820f00be087679986b11e69083e33c88f70d02275c342800912e9082e3418679018d0076528801d1321080671488a881930324066854883ef25e402f8c33131d06ee3e18a2d1819068e6dd8f1b0911055e30c85f30aee0b6c4858f9681a71a4433580d30d2a05140ab88451261055e3488db70cd626b4069cd9301a5051e346800481a7051c34a80d3034606ec26181570a7a0ca419a854503ee06c429f8b890812021409b8186834714ac069414793e6034e5c581a3040214640dd869509861a4433281ed07ce27c423383cf0cea309c1d5852d02ae034c45a8241028e10220d1c695040206ec261820f1d7a082c2fb827f05060eac0ab917b0346034c294852d01b60904855862d1fb5083e1d584c30c9a4832105d0d304031a546db8051099626720ddc1bb1b6e25020ddc68d037600120fbc2db066209047ed4035806a49da0f7c035148507ae01a8a2280d300d403441e1806a329a007c035001d075e01a919a838b00d445341b7806a1afa09ec13d1641064e22786b50249050629789dc8257113c7ba40a1a442275a032c6a5002f005c4db4029a1e60b6c19a91191c16066c0504017937604ac4dc88eb058600a44be806500a20bcc00b872280cb11548ab84cb0992263c6c9899e805326e403280290d2a16e4265899f1d6a263a014c9b922e2263c49987ed0f5e17f4057836d03de26c4320802880cb09c4032412b8282263c47585c9136204ac4b485c7136624cc004805f23be014424a897d0d5e323c42e412b8b8e04ac49941418b8e23ac49989b30cbe04ac28e8f5d12d2002402f4111824e0e4c1968110827b04bc55740b786b60d8c2e0408f85ca08da046c2af012a234c5f3408b8b9616541e94089854a0c8203bc67920d1018e22088fc806b00d403187ed01161a44334885f0cd61a546db8077107620b4295883109961db4415407781160224422803500c61fb403b408b811600d403187ed189e36dc446408b806a018c3f690bb10be02242a28c4f104d01de6db887880c7208c031879b011200d404580511b26004c426807710a1022e1868088810f17d41f18a010bd1018e4248063010e1e6c0458193016e0222045c08f01161e6c79080890026223a043c82b1052023c045879b1e4220bc51d808880c70234411808f01161e6c4248f2107f6018c0448035024e004c45d406387f61e6c044808710b6018c0c9408d8eee07143cd81930112004c4154089811a07dc0eb8893027a1fb43bb8089038a227a09ec14103ae04f401a408983ee075c449808f01121ddc7b5879b036e31540a041b783ae022c047846b08f213ec45e4141811a07dc0eb8893006a08644628417036e227c34a8d930fda1e6c0a0902683af023401a8f2d0f8a1fbc3d886951c72130c0a2836703ae2f640f541d7806a)))) (q (q (q (ReplayFast.packedGroup 6 0x477414b863311ea094c5728add0d8a0c3c17c8adf03922ae2036c599001e00f434e8b11150e16d42d780eb161a2c5403c807f153e03e414391dd160e0c3c17c8b0915760a8c0e481ef0d8a01b4585407f807a2c4403c86610cbe1a7404c828d000901e601e86610cbe018c72b8189161600ec0c78a9e80db48dc587406380c2395a01fc44100c61a2c234400f879a110401f86610cbe003c57483b701de172a007c079001e00fc01e807f076e0f0c0478095012e040c03686cf013a2b6c7818ad6813b00f40708ee915dd01b601e869d050e1d846ed80dd013a197c331825301d2038491d806d0dae2bd45768749201e184c164849f0b9a18fc2b0814512b5037601e8adb15ae2b641288726812f00f40a586cf0ec2376c04b8adb15c62b5c06e80e904a20a8415b8aea812f00f404b809d961a2bbc5858349049e039204bc253247601b457a834923d6403c1ce8af9093e10ec04b809d15fd025601f800f00f201fc1db83c3011e04fc04a82051bc2040c0a586cf0ec22b340738b1b163222bc807843b093e0274591414b807a491456580e1158d040e08188d2827f00f434e828701f3198432f800481c3094c8d440dd95c62b841a491eb201e0e74572849f0876025c43f809d15d501fe2cc924c80f3197c3309229076e2a3c1e18a8d007e2a0454a803d150e003c330864b0c92197c03c8a83209a0adc03f824d1fdd01fe80791eb247e2a4423381dd174901e6007865f15120bd418b406d807a2c3491d8af6801f0f349268599007e00f432f8663076e003c56d8a8115c62ba41e1808f15c20d2403686cf0ec2376c8f5900f073a2b9424f84a508762ae457585af15ae094406e87270a360b9456c84610bca3292036c03d032a2b6a007c3b7249a166401e864901de01e45438a8b151e0f0c0368a8d069201fc126800f150501fe03c83c3151a49341db8a8f007a2a1c077859900fe2a0c91d87310ed6403c91f856124fe29fa03fca8f07862a341a4806d15161664324800f8b5e1adc54b843b073a37ec01e8a870c9a01fc0078a7f0ac2027c0ae80e080ff110434f869d0386071c53f8a7d020635442b0850708d203840d7842a80f30edc9268599007a010403f8b0d164e094c07480790d9e376c91d8af709d62c1404a82ad10fe0d04569407f87860104033924d076e03bc2cc803d00fe2c94585825301d201e436787611bb648ec57a85af166610ec52a81e1247e1584568407f8082166401e834901f201fc1278b0715de16bc58a843b073a1dac36c9245159605cc556856124d901fe0208599007a01fc36787611bb60e74072843b15de16bc58a40f9869201042cc84510c92197c331825301d223d403c86cf0ec2376c1ce839f0876128c91f8d8501ca03e42d786b70e4a24a207ccaf30ac2056a077c599007a2a545898b370786010412980e9166201e41a486cf0ec2376c1ce843b168616bc57e80e583ea3e7a047c08f151a013c540403f81de00fa04ec69f056e077445a8192807f0edc01f814a80fb00f4330869d03fa0be48ee8beb044500fe330865f079a172c01f813f0cc2088c61780e5007a1a7404e818700fa07f45f582ad10fd01f609f81870206192c324864f0cbe1704221807d21d902763308223185e00f432586490c9e197c34e92111e2e17040e680f910ee43b201fc65f0cc203942e58223185e00f432586490d3a00fc9088f1702c205cc2e081cd15762adc07c834110ee2afa01fc65f0cc203942e58599007e2acc5548043062e00f455682e505f20374555403f8cbe198407285cb0b320f3401e86630c9a00fc6228ac51576061c2b0851b0586270201fc03f007a37b417282f9013a2bd406e8b0a813b0be41728167007e00f40b88acb15de027436786d11bb61b7451e8e771602388454f417182ce0b9417c82f701ba2bcc0adc3411591052e072803d0cc2197c5438a8f151a0d241e6901b0b962a542cc813d14f6058453c812f093e076c0ad816705ee49f453f413d8cc2088c01e869d094a04bc1cf8a790ece3c5c6b881cd0de206ac53e40e581ca2c64077c061007a1984331869d0446222c7858397083e0732072c03d0cc2192c324865f0cc6222c5838a890086172c1db83cd0b322c6c59080e5000217041288f0319361b3c21b87611bb62c748078727093e2c0c28d84611221039601e8b0701d239744338b2281bb094414990a51e05023e021804115c100f6915803c81132a2c4578b24806b2b1456a8b3f15fa2ca459b8ab505ce03bc14f8433006900f609e869f16fa0224153803d09da22d201ec089054e3b7c32f813d0d3e198434e90090b960b3c0028ed70b5e0374376823f007a023c1078e5700c206d46f080e4807b197c33085cb0d3a00141538ed70dda08fc5b690091dbe00f4108809f0516052c0b883c702f606d655081b5163d05ee1728de105f205ec5588acf15163b9455f41b595123b5458c417196520c3c590414b86560a9c34f81f10c61023e5638add15022b9c54d8aeb05f20bd4033877315722b7c36981c103ad0226044814b0d3e2f440da865f007a198480485cb059e3b5c2cc80dd043605c404f808e8437052c04486490d3e2f440da90090436193c19a830a8437198c014865f062e49ac0008add049e23da0dac03d0d3a083c1678bb912cd052e044803d02960b3a0b8d26f1501023e8248a95011e) (ReplayFast.packedGroup 6 0x1944dd805f022601c471c8d9300c625f2034c04712d223ac00b8065137601b46d187d5145a1f5c3e1893323be017c606806880db005c03289bb0c0e01a62e389b2808f011c49940678c0a017a023c9b711d601944dd832f23a6011c300860500b626ca031c36f131d011e8e8909a8087028c1b04017808626d400b89b71372010c10c816d01a5010e47580631372011c0218067137600a4088821112d219b412a8933045608bc1b689191365019e023804300ce00ac4a2406783ca26e2031c0470056255a023c0431362001400789b90bee434c0254043808626c40158932808716240028043137226dc1bd8029137626e4849821101a61fcc36481431365010e2c480050bee26e406987eb145a1fb43d7858f015a09ac8cb8bdd1375010600790d2807f08ac5ea40238af217cc75481bd06aa0fb401180f7081900f63008607014100ee00782db0d0a43bc0fc865c806b01c4522400f807600d4261800f0d3e1924326804302fa01042b283bf00f900ee01a84c3001e1a7c1e7816b02ca15940234035806a018c5a1803d1626003c32f83cf00ce2cfa01ac00f00861a7401a86610446014c7858177007a07340b580f3185e05f44ef86490c9e21dc1898078806b010c0078183007600d40978069245a04a4021800f007a1a7c32f869d02fa021449f923f050e159423082b1007d00d6034803b245a04a4021800f007a197c34e83cf077e24fc146828701e605f40b582b115aa2b140e08877006a16bc30a403b808600ec007818300d900ee021800f0c92193426183cf077e05f40b5803b00fb130404f40698086003c0be922b00d204a403c8043001e02140b5844f0c92193c43b8313056a45b406d4079801e010c0b581830cbe202a034c043001e05ac031804300d22ad433180290c02003c34f86490c9a3e2c1e783bf0aca130426a406380c6010a036c177156901a60bb800e80c7060c00740438086011e00783cb16320f4459083bf16360f3c58f803d160e1a7c324865f0cc61a7432680c7159a153c4c8848d032e057c2608abd0a360af400840438082003c34f83d1018e1592020c3cf001d00ee34f8e52801f018c007803d249a166401d804300822a1c5808aef12463a043934041808600ec926859900c6003c01e86610d3a01041118beb03e601a4491804715f63a0491c4047807a248c34e803d0cc2088c5f581f30512222c2cc80810d9e376c91c804680d300ec34e803d0cc201041118beb03e60a2402188f5249a1664031800f15262a0c3199239152e1cc42d6876b00f9010e01d924d0b32018c007803d0cc2192c32f869d00da088c144804300d22a4c5418a89150a01ac03c807f151e16b41d583bb152e17ac54a8633028a278203fc367152603c41cc84330bbe0f4c6fd816f0302218c53d81c114fd01e6330888b0cc62a3491a83c7246e49cc5478a9515220fec1a791eb027a37ec53d878102ce328453f40698d3a00f4330822317d607cc144888b04a22bec023caed05221664330865f0cc6011c57a922f0d9e1b6439d87610f0a09842ef85cd15ee16b41d583bb15fe2bf4319904513b6051451c8a6d11962932023c6610cc6011a021c03b0d3a00f4330806300da088c5f581f30512222c0078663150e2c04577892300862c2c023c0af24e5010e02182991d8500ee007803d00d207fc7108f0b00c200ec5888a87153e3b54585403b808e01a40ff8f0b00c23884031800f0076094457d8a9d1daa2bd201dc00f00d238840ff8f0b00c200ec926865f152629dc5468ea108061b941ba8785151e41142d68a96808f01a4710800f03fe3c2c030805d00764934031865f11ea011c03c8a9314ee2a343198ea108062a5c1ba85ad151d01e603c8117154901e62cc863300f22bd459985970b5a2caa03cc59906a21b3c36887610dba177c7508aa70b5a2a8a023c03d16222a1c54f8b0b008e0d42034c03d00822b6c0318aef150e003c491806d1cda1b4436082168083018c03688f5249a1664007803d0d3a01e40208a93150618cc91d8a970e6201a42d6876b051a01f654791eb0bbe49e2020d24d00c601b447a80790b32003c01e869d1246010457d863315fe01a42d6828d15ee39b436787611c6e177c57c923715e90106926806300da23d403c80410b3248ec6ed86cf1e0501e62cc8063001e2a0456b8ae70b2e18cc57185ad15d501b603680791502094456b407984a6033a036c03d150e2b6c1278aee80d349342cc865f00d2018c007803d11ea01b45438adb15de248c11b8e6d127e19b436790211bb63e8a036c6330cbe198c49f80291f162502034c063001e00f45498afb16222b9c49182510c2e48ea031c6610cbe172c32f86610b6a0014036800f0cbe018c54985af152e019e319814880c701b4007866100ce01a459a85af167218cc47a825316362b8c03181891c3a01f45958aa3164e2b0c20181c9038901a62d7806d0b32003c330807900fe01a459980430bbe1d8c3b586dd0db23a840708aa703122baa034c433007a003c491806d0b3201a44578b1880d3197c18b843305ea0be403488af158101a621980890c660a5c2198067039201a40e281eb03de1b143ac83fb068e2cb42238c8d0c2101fe01e89231682219c5974079807a1a74031828d050e48dc03c8ae71676010452f80e080f301e45758b3d008203847228e3680f3)) (q (ReplayFast.packedGroup 6 0x3ea03ac00513ad01c6002924080cf00147dc4055800a24fa026c00510e9012600289aa808700144c4403f800a25d201dc005133500a600289e4804f001447b4023800a27940338148803b07dc105400f88f2005a002c03b001e029400780290d1a3e34002400f8076007451a803b012a00fc00b8027098600ec00e80b30d1a00ac92985790be6003c011826f04da36ec78d8e1f11b2014c25b8f450d8e18bc226808a807f00ec00e80b3005601d2013c00f01ba1fb43c380271b2200ec00e802b0be60d7c49740278092003c01d801d005603743f68787004e17cc0598579144e1734021803f00e2385c1ea8367009a3aa47a2857b0d8e388470f862f085e014c7ce82c508020ff402a404980fe077c040803b003a00ac05980490a3a35344c8408180fe00ec00e85f30352019203fc03b012a13cc01d801d016600ac011826f044214744974071801e2e2c3f6879b1dcd009e01d801d016600ac92982cd222215e42f9915f01b6041401387cd00ea003c07a86c680db47741238453226500760ac800f815a00ec2bf800f003a468c30e806d0176171408c88fb2036196c32a82e1172a028c0dc406d807615fc135806d0b8a222c009848280db012c01d401d8a8a00ea007c2db015a00ec00780bf007615fc3448071139602ec040912e801f00ec2fb807f0afe1a24038846b01a6171401f800f003a00a419f806d010302ec135808e80db1fd43d487eb145a1fb43cd803f002e13d41ea8f090c02393452e8a1b205229ba00ec57f0d1201c448280b4801f00ec03f85c522e217dc2bf868900e211ac06987f50f521fb43cd803f067e147c057800f0102005c00e811b00d9020692e857f01ca039a03fc081010a01fa05fc57f0d12350c038407f807602042bf87d100fe1a24038846b007617d42bf80170052034c2e2803f0486257a040c03b0afe01fc0408483015b17140a34055980e0944608404f86ba440c7dd403b8076013c02180550432034c3f986c900be1714161811c809f00ec01f89d1008601540a8805e807700a428e803b009e0864342868d000a032c05682db0d2e2f42056c03f137900ee10c802905b60cd4194832303360e5401d8bc10225013e014804f043202fc8b88127065202b205fc04f0052364c0a28219007e268c02a80bf08ca2602027c54d0225010e46e80430056033c02188f50186013c01480e109961a541b687091205033e47a804f0a9a45c46c980cf1202034448a40e98f16005a070c0c30052243a067c04311ea013c2e291711b26051434a87f30fea1b243d487530186240c5fe88fe8187010c47a9093142d01d6289819f0091013e01f88ef11da14647b088dc809310fc749404391de00fe0218049007e033c070812300bd010e02180d30fda1ebc1c6803e809300fc067804900e9012e2fb8287021e0a2a024c03f0272012401f80d30fda1ebc24d8367106d012606785f706be00fe01f80438432033c050804a807f010c07080d3005200fc02487ef05b6017c02a898b0cce055a024c0d30fda1ebc17d863b06de012201fc03f01c228440148a132126283433380d30fde033c16d8157141e465c5eb91a2807f2664021803f002e017c01480d30fda1f0c05e899c807f010c16d802901a61fb43e1879b0f5e00fc06188a3146e15ac71c83d91866013c1b582590c1a0c9c23a90fe8187034c3f986c90fda030c02f403f80860b6c06987f30d921fb43d78029186e163c7be8a33146e159c31d819d144a24246d1803f04a9010e16d80cf1d7a00a406987ed0f361ebc2fb8f470086004c0c880c70422005c1ea90370b1d039e48d8096819730bc06540e584d20eb2070c085019d0376069863c819f16240a3407980f2089a063c19b04d603fc05d85ed003215fc6aa4087810e0d8205fc45521e6064479f8855002d02b601d85931d7a04d401d402da17223ca005c4ef00160f0c6d5400b80160edc6d5400ba30e171c01685c9001602b43008d8d184e0cdc5ef40ad91ba0f4c228893d0c6a1f643de892b126e1bac49c400b9ab205f41e7800a805b00b4056851900f902b605f855b1ec214ac016901b1116031c2928679015a028c2d5811a815b00b4277852b0a62406c37a80c7015a061a063c561017f02fc01685c9111614ac0bc40bf89de02b41e9802d00c2165444581ed017d03165ae8b64817f1bbc2b28515072d02b601684ef1ab2149433c817d00a60f3c2b285150a5602b47de402d89de00b40628105017e05a442340c5805a05a4167402d8cf200b4142852b018a14942988140818b00b45e784ef14ce119c083802d8a3213bc3c8852b0a5e14c406380c50a4a19e44ee880d005a02840ea80a907ce0edc1b28696805b1e4429585250cf214c429780c7018a27746ac894f21720cdc01683250dea07b40d58120818f220c91380da811311ec2c0808881871f0c3d7856b066638e2007c00f040102b600784108147003c06140a1801e3c9204fc00f216d0276007883c812f003c2404095801e1a62047c00f0a11022600782fe810b003c6f44081801e453a03fc00f1cc901f60078e8280f3003c6b54071801e1972036c4f721ea154a034c00f1b1d019600786a280c7004c00b4047833e005e02389b10b92005a023c9b711d6011c4b4885300ca26ec0368da30fae1f543d78a2d00d240c44cf8063126617dc13581a280c7) (ReplayFast.packedGroup 6 0xd5c0388396806f00dc030c06100b100de0518bf900ca00bc1678d2d006e2f6c47a80b919f202dc05a8d250166173c53a40b781462fe403282cf005e34b401b8bdb11ea02d405b881681733084894881300a607fc0388226816f3d140598c212252204c0299054816b028c5fc844700d22282059c5f10ca2016201bc0a317f2019416780c90afa21fc65e402f80ca3d8a00dc037005e008400d400b8042025a002c00b000902be0bf80048047008c00240ad94920012055ca3f00090296125800481473564002409f88ba0012041c6ad000901e6611800480d7363400240618cf6001202cc69b000900ee40e896c805b13c4002401f862a001200ec4e90009006e34381b08027178c5c3400d800a0074695801309e2356400689410036171c4ec89e30c060b0c02f8d030bee492c00081630b3a0efc68e401d800a003400d84f11ab2171c6aa8eff1a050036002801b09e235642e3801319a2007c00e8d2b0c4e35542fb8d03049a0034000401f85960c24681401d800a171c0098cd10036007483c88170c0208541098059012617dc4d3801f000201ac030816319ee17ac04183cb077e07ec2d38d171a3a1cfc0848349036d007e00285c70026091200ec005003613c46ac85c90b8e004c01d8d2b003a01e44ae8ff7000a172403c801312ba17dc2e38a652496000400f8061005a280a03cc0051a5617242e38607139100ee002801b09e235642e485c7002633443138d551a06093447080010bee003672d91cd0412003200dc00509e228fc00284df000a13c469480591f1e31e400d8d1d094a23a200dc00509e201647c783bf031a06940c5401380e60014408801309be0012009c0050b92222c80d80590026074c7c786f50cfe13c476e84ad034200ec03c4013800a172404f9019000231e4445822300b213c469482fd044e07fc1018edd1a22347425280130c4e17dc0aa4013934a34ac060801b045e004a00dc01b046227e204fc0050cfe13c417e8079044e07f42a8405980b20b2c681805d8c5224f202cc00500b213c46ac85c700ba33dc610800100c2027c695826b0c4d027e0028cf709e2356447c85c704d6000a030ccd1049a058c4fe8d0280bb001412c84f121621a6a02cc0050b9230bc445901b044606fc00284f11a52328c041806100b201745dd8d171832312c06f8444812f00dc5af8174811f00145af90d9107d019e03382d8811300d402383230cb6005a03fc5c3000901d625289a480e7171c00240718b920012034c06505d9019e273847b10d604cc24e406581aa369a02acfeb221a12b2027c44900dd00160028054809b09ac04085f70c6a206430082bb0032212a024c327064a07747c34029801e00a424b404389e6152a01fc4f307ed005e2858016807b140400b403b8a0a005a01ac513002d00a62878016804f0aec071402380162f92009c599023d000e3528002800b0214009805f0292010c01380050052014422a8023002e0f6401a8d9300924414261823306ce43aa01ac04300be005c0a4845500e21012011c0230a6a00f4024802900a2009c0028043029200d401d80710ef100d60118035007e180400984790d023a6442a9143216602dc04491dd015900fe0a4804300520144009805f004e00142b5803d0a4e1f243bd87c706ce01c46c9804922ce315c00b403d804600d434080430026017c02683d507b2005c1168e990a2602e432d806504f6099c04b8137198500d60a480430052014422a801300be009c002856b00ea180c11a890d210a01c400b83d5186100a601380050086004c02f80230292149400b802900ea180c0558bc90f9200ec3d08d9300fd00a6021801300be008c292801707b2009c002804d0052180431285270f8a1e242958bdf0092130c27390b5007500a60118013004e001402086a10a5e010c2928017009a14ac8a98049066e0ce423980db00fe1e743c481e9250604a427084930075009e01e8043004e008c01480730292004c02f86030ae217ec01a803f0f760dc400b809f00a100d62cc811480530524009805f0c0615c46c9804922ce03a2011c1490046005c0148013006a017a011c02300d2010a011c3fb014a00a403a8067000a008c038891c8047010c0148067000a004c02f80230ad6364c024867122ce005c05280a300ea023c3ea804f00a1029602180b3015e364c0248479005202941b38c551eca014426180b4814b00a40338005015e364c02486710026029402f40b380ce0014014803b0026017c05d80490ce211b405940bb808600ec03380050026017c014852100a2115429140b588aa0c42059c56b017a1f143df87c1100e0b4c3718f6c815f18048d1802280cf05242e2807506da010c2fd80290c0e00ac02f8027015e014404f8ef3002e019c01d40af80ea15c4014860706e2013c01f87d703761f52033c5710cde02ac1ec846f0f8a45a48448dc6806b441c021836d000a441c02185cd006900f62e28074802705242fb803d0f5e004c05983d5018e118a01ec733007a00a42a28845010e01d401f821100ce34c4013403d8fae17dc135803d1b46009a009c013002e1e6c69980af009102ce01580050a8a021c8cc8074815f364c773803a815b067c19240a58ad636d42c640a3945a1a9a047c47918aa0d9c48e408b8a6a005a040c2e307f1001600289ce807b001401e407f800a))) (q (q (ReplayFast.packedGroup 6 0x1f5c42e8073010a260a00ac58d1c7216442b3805f042209ac025400380e60054001800500a200641618017010a260c22a8819242a1f5c10887af010e20da00bc0190586000c0028051002a2e843da87b70f5e1e343aa87d71b4618e4300860300d6017c1958063068a005c2a78e1680330004001800500a2003c00a80731332015c4b989d50cee04340428ba10c02261c3d687b500d61e643a6878d0656136c17482eb13521c4432284f70115000e00a80731dfe278c4ec8ba10f5e1f5c6d186390c06017c2fb80850082000a00ac001002a26741b78085131500560078073010a005c1b7898712c6260c161800900be00540434017800202140028051001e01cc4b28995133225e400482c31032017c3eb87af2332021a009c013042223d446e801911f2005c00088e700360dbc04288e480370014028807311e22e843d687af010e1e8c3eb805f223e180c12c835d101a239200cc07111de23d446e807311e2006400789f68033000447386bb06b20d9c1b784511c222392009c013002f01c447740138026005c47c832f11ea41f403988f0802f001447688dd010a000446e88f511ce239422a801700be0064477807f1ec223c448b803480330dbc2058c3f013200d40238082802f11544078545009a00ac47887d71eee23ba009c00f11c50046300860500b5002e47791d31391000e01780508003002c016851d0706003c6c980030196019c0108033012e4b6c09c91010002061a003c0070c0e00360078972800f182c303860105ca1a9402f893d0bee21bc8ca826b1e6a020432c85a713da0aa400c400187120de41c5851d0022125c23e8003019600e4133837922e20044014851d092e000c1c5847d0712032c01c800d134e00fc0f980010036003c32d8d93091601cc009806b015e02b41e183371952355c03e8007003e009c00b80c5003a042c0118025169616745a84025808a331404d4023975203b45ab4017934a005c4ea8633179a2f1c2528b7e803f2e9c5da8baf175a2e745a68bb10b9e179a009c37900220e2c28e8497001e196c6c990af00262e42006c38b0a3a004424b847d06f20e2400180cb0072195c014917100e6013c00686270bee2eda006cd93002200a428e84970ca6074435a800c803b2dcc5ba80ed168d001e78983e500f61b3c368873b0dba372c04d8007025a042c5f68bef0532096a000c1670001006e0be8000802f2f2c5bd8bc4802305cc000400f803e0002006c00500a9000e5e080028017000400e851d079608f2001c9350a9a007428e91010272000c0058113004a43a403b837c80170004049854d003a3cdc007800308f6195c28e801f02260664005801b00cd002e2f1833d063a0adc210806f0be1000e000801d1e6e196c32b86530272440428e8d93003e000c2128023022645cc26790e92226036c30f809f088e1b9a001c001003e079c0ed83cb02410006016806100e2000446e8001127a000449b80010022188c49c40018156000c03c80011f1e00dc191400380f200047c7800d0146178c6d4813b011a0c9a000c00d014600042f18da90006317c032818d0e8e062c0d281af026204dc1448285037e17ec445400396fa14ca000c00101460184313815300b1000603c800d00022df4806818b060a06941924001801a0634000807900c2000c1d7803100162e2413182b88007000400680cd01ae0e94001818b034a04c409b81be800701e48064001807a014c00580610002005c0068079014611042238003095a0222001d19500b21954190804100160004008827904f63eb45ad88f500060e3c7f18bbe807b44640068079014601a402c865506420c8c131807508be036c021803d235d01d60e5818c80d3003403c80a31eea0632029c00d16fa2db40298b7d00f2040480640538e020c8401bc65500b1005e03c8c772342343403a8d0e801b016400680a316fa14cc5b680fd0e0220d2006c00d079e0f9a006c3bf00f2028c0478471001a0f5401b8069095a00d400b403780c2002c000847100ae01e41df83cf0796014c01b815f1f1e05940d9403780f200341ea8b53015201840518037029e189a01bc079006e0e3c252897a811f194c02c40699f1e069c0d5818480a7014c1e583cf077e0f9c02c865300e2089c0ff82031116032c051806901b2023a034c071044e07fc80d888b00d2314c06581ad037d01a602c865300f2028c03e8069001a0f5405840698bfa10b2005c06100d202ac048824708a6002a034c0ab00c20532032c1cf03b20632017c4551315004603080a313b2028c47c8011005e0acc0558247040e3d5a017c0b3014623e4008c001045e02ac4bb400d81462fd4051803700e602a405a800d01e210cc03280b700020a4c5fc802f1a4e01a422380a50a9200440ed8c7a80cb0034051803700e602a405a80b900ca000205cc6330b3a275205bc0730146019603280b2814b00dc0518cbb00ca111c7fe81250a9231f465b81db014a316412484a50fd2000205acd01088e2fe45fa8069005e04942a4800d1962341c67d81db0546004463540b381560922054c0a301522fd400640a999fe028c05486331a4201cc01740a999fe03c401b80a300a2153c65c8bf9095a3dd40958069085e348468d80730152116450f877f0ede0f7c3058a20815300d468d83ff07fa3054689820d015206bc0d38029002e) (ReplayFast.packedGroup 3 0xcbc00182c3001600440534017800601c449b401580e22732001c003002a25040008019002e000c002863f00a10066039801500060b2c02e802d1282003c056892b19c608bc49c4017800624f200ac003127a0054001805d013a24b400b80731271005e7c08c8f0d5d0056000892f000700040018015133202744c3836f002e017c00c801b00e6275200dc66f1b6a2e8200cc601000e468c4ea4017802e01cc83c40178002266404e898706de38e43d68a2d0d4a40b484d87e704b225cc02390b900910056000801500060214039862305b90056001801700be028402886230029005e3028e39191e368a00ac0150f5e)) (q (ReplayFast.packedGroup 2 0xb0c2a68599000225b401d800900be0254036898119c611544898cf480030004001800b000a003c0288015058601cc00b863f00e225b4004805f010e084469887390fc221740428980802f01c44e4400b802e000c03889d1001e002a00cc0a103c5002e001896d00162732008d09b0d52201432185e08017) (q (ReplayFast.packedGroup 1 0x1e038800705860004028800500062744004896d003224da003c00100a20014001800700e22742004c007045e0cbc008400180e200b40078003139a) (ReplayFast.packedGroup 0 0x1300060004038807313910006003800100a200144f180090019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29892 : (runProg 6 (evenMask 217) (s29892,get4 s29892 0) p29892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h76 h78 h84 h90 h93 h96 h100 h111 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5493,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z6927,Z1931,Z1931⟩,Z2825⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z4343,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1118,Z5974,Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z7309,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z368 71),(R Z5144 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1379,Z6450,Z1379,Z1379⟩,⟨(R u111 Z2325 111),(R Z7691 u28 28),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3424⟩,⟨⟨(R u76 Z591 76),(R (R Z5367 u26 26) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1746,Z6766,Z1746,Z1746⟩,(R u121 Z2547 121),Z3691⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4190 u22 22) u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5751 u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1966,Z7037,Z1966,Z1966⟩,Z2866⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4584,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u7 Z1148 7),(R Z6062 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2191,Z7352,Z2191,Z2191⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5184 u84 84) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6554 u28 28),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u111 Z2428 111),(R Z7753 u28 28),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3489⟩,⟨⟨(R u93 Z637 93),(R (R Z5383 u26 26) u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1790 u36 36),Z6811,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2635 u52 52),Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4271 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,Z5796,Z961,Z961⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z7118 u28 28),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z319 71),Z4647,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u32 Z1191 32),Z6202,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2239,(R Z7491 u28 28),Z2239,Z2239⟩,Z3323⟩,⟨⟨Z505,(R (R (R Z5207 u22 22) u26 26) u90 90),Z505,Z505⟩,⟨(R u32 Z1614 32),Z6686,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u111 Z2448 111),Z3522⟩,⟨⟨(R u7 Z710 7),(R (R Z5399 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1855 100),Z6857,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2665,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4297 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u29 29),(R Z5850 u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u100 Z2067 100),Z7216,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5067 u22 22) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6370,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u100 Z2279 100),Z7583,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3376⟩,⟨⟨(R u76 Z575 76),(R Z5308 u22 22),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1703 65),Z6737,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u111 Z2489 111),Z3642⟩,⟨⟨(R u32 Z768 32),(R (R (R Z5415 u26 26) u90 90) u120 120),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1897,Z6893,Z1897,Z1897⟩,Z2757,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5505,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6976,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2832⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4359 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5990 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2131,Z7326,Z2131,Z2131⟩,(R u121 Z3059 121)⟩,⟨⟨Z387,(R Z5153 u84 84),Z387,Z387⟩,⟨Z1388,Z6498,Z1388,Z1388⟩,⟨Z2339,Z7708,Z2339,Z2339⟩,Z3430⟩,⟨⟨(R u76 Z595 76),(R (R Z5371 u26 26) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u100 Z1752 100),Z6773,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2560,Z3710⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4211 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5760,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1974,Z7042,Z1974,Z1974⟩,(R Z2873 u120 120)⟩,⟨⟨(R u78 Z290 78),Z4592,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1163 71),Z6102,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2209,Z7400,Z2209,Z2209⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z440,(R Z5192 u84 84),Z440,Z440⟩,⟨(R (R u93 Z1499 93) u125 125),Z6586,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u111 Z2432 111),(R Z7759 u28 28),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3500⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5387 u26 26) u90 90) u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u100 Z1794 100),Z6828,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u116 Z2643 116),Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4275 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),Z5810,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),Z7127,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z324 71),(R Z4663 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6298,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2248,(R Z7512 u28 28),Z2248,Z2248⟩,Z3335⟩,⟨⟨(R Z515 u12 12),(R Z5261 u22 22),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1663 1),Z6715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u111 Z2452 111),Z3550⟩,⟨⟨(R u7 Z722 7),(R (R Z5403 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1859 100),Z6869,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u116 (R u100 Z2706 100) 116),Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4301 u26 26) u90 90) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R Z5857 u120 120),Z1056,Z1056⟩,⟨(R Z2080 u120 120),Z7237,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1362 u28 28),Z6386,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2284 76),(R Z7589 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3384⟩,⟨⟨(R u76 Z579 76),(R (R Z5319 u26 26) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1717,Z6743,Z1717,Z1717⟩,(R u57 Z2509 57),Z3649⟩,⟨⟨(R u78 Z788 78),Z5456,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1905,Z6897,Z1905,Z1905⟩,(R Z2766 u125 125),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4130 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5714 u120 120),Z864,Z864⟩,⟨Z1953,Z6987,Z1953,Z1953⟩,Z2848⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4527,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z6006,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7332,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z5157 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,Z6514,Z1392,Z1392⟩,⟨(R u126 Z2382 126),(R Z7740 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3446⟩,⟨⟨Z599,(R (R Z5375 u26 26) u90 90),Z599,Z599⟩,⟨Z1756,Z6779,Z1756,Z1756⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4227 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R Z5776 u120 120),Z935,Z935⟩,⟨(R u7 Z1981 7),Z7055,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2877⟩,⟨⟨Z296,(R Z4612 u120 120),Z296,Z296⟩,⟨(R u71 Z1171 71),Z6134,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 Z2222 111),(R Z7434 u28 28),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3255⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R (R (R Z5199 u22 22) u26 26) u90 90),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u93 Z1590 93),Z6614,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u111 Z2437 111),Z3506⟩,⟨⟨(R u78 Z693 78),(R (R Z5391 u26 26) u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u100 Z1845 100),Z6834,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u116 Z2647 116),Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4283 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,Z5817,Z976,Z976⟩,⟨Z2030,Z7166,Z2030,Z2030⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z328 71),(R Z4683 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z6318,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2269,(R Z7526 u28 28),Z2269,Z2269⟩,Z3352⟩,⟨⟨(R u76 Z522 76),(R Z5277 u22 22),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1675 1),Z6724,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3575⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5407 u26 26) u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6885,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R (R Z2740 u54 54) u61 61),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4306 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z5865,Z1072,Z1072⟩,⟨(R u57 Z2091 57),Z7243,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,(R Z6410 u28 28),Z1369,Z1369⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z7593 u28 28),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3390⟩,⟨⟨(R u76 Z583 76),(R (R Z5323 u26 26) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1732,Z6751,Z1732,Z1732⟩,(R u57 Z2518 57),Z3665⟩,⟨⟨(R u76 Z802 76),Z5468,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1919,Z6906,Z1919,Z1919⟩,(R Z2771 u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4176 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u22 22),(R Z5740 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1957,(R Z6996 u28 28),Z1957,Z1957⟩,Z2862⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨(R u7 Z1141 7),Z6030,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z7339,Z2186,Z2186⟩,(R u116 Z3117 116)⟩,⟨⟨(R u65 Z418 65),(R Z5165 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1484 93),(R Z6538 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7747 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3470⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R (R Z5379 u26 26) u90 90) u120 120),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1765,(R Z6796 u28 28),Z1765,Z1765⟩,Z2613,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4250 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R Z5786 u120 120),Z942,Z942⟩,⟨(R u7 Z1993 7),(R Z7097 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4623,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,Z6178,Z1177,Z1177⟩,⟨(R u111 Z2232 111),(R Z7446 u28 28),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3317⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R (R (R Z5203 u22 22) u26 26) u90 90),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R u93 Z1595 93),Z6650,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u111 Z2441 111),Z3515⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5395 u26 26) u90 90),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u100 Z1851 100),(R Z6840 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2655,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4288 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5827,Z1023,Z1023⟩,⟨(R Z2053 u36 36),(R Z7192 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z332 71),(R Z4726 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1256 u26 26) u29 29),Z6354,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u76 Z2275 76),(R Z7578 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3359⟩,⟨⟨Z535,(R Z5293 u22 22),Z535,Z535⟩,⟨(R u65 Z1695 65),Z6731,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u111 Z2481 111),Z3633⟩,⟨⟨(R u71 Z748 71),(R (R Z5411 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z6889,Z1879,Z1879⟩,(R Z2745 u61 61),Z3828⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4311 u26 26) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1109,Z5958,Z1109,Z1109⟩,⟨(R u121 Z2115 121),(R Z7252 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,Z6426,Z1375,Z1375⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7648 u28 28),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3417⟩,⟨⟨(R u76 Z587 76),(R (R Z5363 u26 26) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u100 Z1740 100),Z6758,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2538 121),Z3675⟩,⟨⟨(R u1 Z819 1),Z5477,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1923,Z6919,Z1923,Z1923⟩,(R u126 Z2815 126),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5496 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z6931,Z1937,Z1937⟩,Z2826⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4350,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1121,Z5978,Z1121,Z1121⟩,⟨(R u121 Z2125 121),Z7321,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z369 71),(R Z5147 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1381,(R Z6454 u28 28),Z1381,Z1381⟩,⟨(R u111 Z2332 111),(R Z7692 u28 28),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3425⟩,⟨⟨(R u76 Z592 76),(R (R Z5368 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u100 Z1749 100),Z6767,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2548 121),Z3694⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4191 u22 22) u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5755,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1969,Z7039,Z1969,Z1969⟩,Z2868⟩,⟨⟨(R u78 Z287 78),Z4585,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1149 7),Z6074,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2197,(R Z7357 u28 28),Z2197,Z2197⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z5187 u84 84) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6566 u28 28),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u111 Z2429 111),(R Z7754 u28 28),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3491⟩,⟨⟨(R u93 Z644 93),(R (R Z5384 u26 26) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1791,Z6813,Z1791,Z1791⟩,(R Z2637 u52 52),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4272 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z5799 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2013 71),Z7121,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z320 71),Z4651,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u32 Z1200 32),Z6206,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2242,Z7494,Z2242,Z2242⟩,Z3324⟩,⟨⟨Z506,(R Z5211 u22 22),Z506,Z506⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6698,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R u111 Z2449 111),Z3524⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5400 u26 26) u90 90) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6858,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u116 Z2694 116),Z3803⟩⟩,⟨⟨⟨Z87,(R (R Z4298 u26 26) u90 90),Z87,Z87⟩,⟨(R u93 Z1051 93),Z5853,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u100 Z2069 100),(R Z7217 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6374,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u76 Z2281 76),Z7584,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3378⟩,⟨⟨(R u76 Z576 76),(R (R Z5316 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1704 65),Z6740,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2498,Z3644⟩,⟨⟨(R u32 Z778 32),(R (R (R Z5416 u26 26) u90 90) u120 120),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1900,Z6894,Z1900,Z1900⟩,Z2758,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3903 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z5507 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6977,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2836⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4366,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),Z5994,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,Z7327,Z2136,Z2136⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5154 u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z6502,Z1389,Z1389⟩,⟨(R Z2346 u125 125),Z7714,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3441⟩,⟨⟨(R u76 Z596 76),(R (R Z5372 u26 26) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u100 Z1753 100),Z6774,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2570,Z3712⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4215 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z5768,Z917,Z917⟩,⟨Z1975,Z7045,Z1975,Z1975⟩,(R Z2874 u120 120)⟩,⟨⟨(R u78 Z291 78),Z4596,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1165 71),Z6118,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u47 47),Z7412,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z5193 u22 22) u26 26) u90 90),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1553,Z6602,Z1553,Z1553⟩,⟨(R u111 Z2433 111),(R Z7762 u28 28),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3501⟩,⟨⟨(R u78 Z683 78),(R (R Z5388 u26 26) u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1799 100),(R Z6829 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u116 Z2644 116),Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4278 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z5811 u120 120),Z969,Z969⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z7132 u28 28),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z325 71),Z4668,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6306,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2254,Z7515,Z2254,Z2254⟩,Z3337⟩,⟨⟨(R Z517 u12 12),(R Z5267 u22 22),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1666 1),Z6718,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u111 Z2453 111),Z3560⟩,⟨⟨(R u71 Z733 71),(R (R Z5404 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6874,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4302 u26 26) u90 90) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1058 93),Z5859,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2083,(R Z7238 u28 28),Z2083,Z2083⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),Z6398,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2285 100),(R Z7590 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3385⟩,⟨⟨(R u76 Z580 76),(R (R Z5320 u26 26) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1718,Z6747,Z1718,Z1718⟩,(R u57 Z2512 57),Z3651⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z5459,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1908,Z6900,Z1908,Z1908⟩,(R Z2767 u125 125),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4131 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z5716,Z868,Z868⟩,⟨Z1954,(R Z6993 u28 28),Z1954,Z1954⟩,Z2849⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4539,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z6010,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7335,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z404 1),(R Z5158 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1393,Z6518,Z1393,Z1393⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7741 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3447⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5376 u26 26) u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1757,Z6780,Z1757,Z1757⟩,Z2596,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4231 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,Z5779,Z938,Z938⟩,⟨(R u7 Z1984 7),Z7056,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2888⟩,⟨⟨(R u7 Z304 7),Z4614,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z6138,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 Z2226 111),Z7437,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5200 u22 22) u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u93 Z1591 93),Z6626,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u111 Z2438 111),Z3509⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5392 u26 26) u90 90),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6835,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u116 Z2648 116),Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4284 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,Z5818,Z982,Z982⟩,⟨Z2038,Z7176,Z2038,Z2038⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z329 71),(R Z4698 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z6322,Z1235,Z1235⟩,⟨(R u100 Z2270 100),(R Z7527 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3353⟩,⟨⟨(R u76 Z525 76),(R Z5278 u22 22),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1689 65),Z6725,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3613⟩,⟨⟨(R u71 Z742 71),(R (R Z5408 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1866 100),Z6886,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z2741 u54 54) u61 61),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z5868,Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z7244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,Z6414,Z1370,Z1370⟩,⟨Z2295,(R Z7596 u28 28),Z2295,Z2295⟩,Z3412⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5324 u26 26) u90 90) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1734 u36 36),Z6752,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z2521 57),Z3670⟩,⟨⟨Z811,Z5472,Z811,Z811⟩,⟨Z1920,Z6911,Z1920,Z1920⟩,(R u126 Z2803 126),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4178 u84 84) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z5742,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1959,(R Z6997 u28 28),Z1959,Z1959⟩,Z2863⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4564,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1143 7),Z6046,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z7342,Z2187,Z2187⟩,(R Z3120 u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z5174 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1485 93),(R Z6542 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2391 126),(R Z7748 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3471⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z5380 u26 26) u90 90),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R Z1787 u36 36),Z6802,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2626,Z3735⟩⟩,⟨⟨⟨Z35,(R Z4251 u22 22),Z35,Z35⟩,⟨Z943,Z5791,Z943,Z943⟩,⟨(R u7 Z1996 7),Z7107,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z316 7),Z4627,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z6190,Z1182,Z1182⟩,⟨(R u111 Z2233 111),(R Z7447 u28 28),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3318⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5204 u22 22) u26 26) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1597,Z6654,Z1597,Z1597⟩,(R u111 Z2443 111),Z3517⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5396 u26 26) u90 90),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6843 u28 28),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z2656,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4291 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1044 u22 22) u29 29),Z5838,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R Z2055 u36 36),Z7202,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z333 71),(R Z4727 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6358,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u100 Z2276 100),Z7579,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3372⟩,⟨⟨Z545,(R Z5296 u22 22),Z545,Z545⟩,⟨(R u65 Z1698 65),Z6732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u111 Z2482 111),Z3635⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R (R Z5412 u26 26) u90 90) u120 120),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1893,Z6890,Z1893,Z1893⟩,Z2746,Z3829⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4325,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1112,Z5962,Z1112,Z1112⟩,⟨(R u121 Z2117 121),(R Z7256 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z365 71),(R Z5138 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,Z6430,Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7688 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3418⟩,⟨⟨(R u76 Z588 76),(R (R Z5364 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u100 Z1741 100),Z6759,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2541 121),Z3677⟩,⟨⟨(R u1 Z823 1),(R Z5478 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z6920,Z1924,Z1924⟩,(R u126 Z2816 126),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5500 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6961 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2827⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4355,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1123 u94 94),Z5982,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),(R Z7322 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z370 71),(R Z5148 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,Z6466,Z1384,Z1384⟩,⟨(R u111 Z2334 111),(R Z7693 u28 28),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3427⟩,⟨⟨(R u76 Z593 76),(R (R Z5369 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u100 Z1750 100),Z6768,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2550 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4192 u22 22) u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),Z5757,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1971,Z7040,Z1971,Z1971⟩,Z2869⟩,⟨⟨(R u78 Z288 78),Z4587,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1158 71),Z6082,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z7391,Z2198,Z2198⟩,Z3211⟩,⟨⟨(R u65 Z431 65),(R Z5189 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6570,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u111 Z2430 111),(R Z7755 u28 28),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3495⟩,⟨⟨(R u78 Z679 78),(R (R Z5385 u26 26) u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u100 Z1792 100),Z6814,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u116 Z2640 116),Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4273 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z5801,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),Z7123,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z321 71),Z4659,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 Z1202 32),Z6218,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2243,Z7496,Z2243,Z2243⟩,Z3326⟩,⟨⟨Z512,(R Z5214 u22 22),Z512,Z512⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6713,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,(R u111 Z2450 111),Z3525⟩,⟨⟨(R u7 Z716 7),(R (R Z5401 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1857 100),Z6864,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u116 (R u100 Z2695 100) 116),Z3805⟩⟩,⟨⟨⟨Z88,(R (R Z4299 u26 26) u90 90),Z88,Z88⟩,⟨Z1053,(R Z5854 u120 120),Z1053,Z1053⟩,⟨Z2071,Z7227,Z2071,Z2071⟩,Z3018⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z6378,Z1341,Z1341⟩,⟨(R u100 Z2282 100),Z7587,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3380⟩,⟨⟨(R u76 Z577 76),(R (R Z5317 u26 26) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1706,Z6741,Z1706,Z1706⟩,(R Z2506 u128 128),Z3645⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z5417 u26 26) u90 90),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1902,Z6895,Z1902,Z1902⟩,Z2761,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5712,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z6981,Z1951,Z1951⟩,Z2838⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4367,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),Z5998,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,Z7328,Z2151,Z2151⟩,Z3071⟩,⟨⟨(R u1 Z392 1),(R Z5155 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z6506,Z1390,Z1390⟩,⟨(R u126 Z2377 126),(R Z7734 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3443⟩,⟨⟨(R u76 Z597 76),(R (R Z5373 u26 26) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u100 Z1754 100),Z6775,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4219 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z919,(R Z5771 u120 120),Z919,Z919⟩,⟨Z1976,Z7052,Z1976,Z1976⟩,(R Z2875 u120 120)⟩,⟨⟨Z292,Z4607,Z292,Z292⟩,⟨(R u71 Z1167 71),Z6126,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u47 47),(R Z7413 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R (R Z5197 u22 22) u26 26) u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u32 Z1558 32),Z6606,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2434 111),(R Z7765 u28 28),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3503⟩,⟨⟨(R u78 Z687 78),(R (R Z5389 u26 26) u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1805,Z6832,Z1805,Z1805⟩,(R u116 Z2645 116),Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4279 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R Z5814 u120 120),Z971,Z971⟩,⟨(R u71 Z2022 71),Z7158,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z326 71),Z4671,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6310 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2264 u12 12) u36 36),Z7518,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3341⟩,⟨⟨(R Z518 u12 12),(R Z5268 u22 22),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1668 1),Z6720,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2454,Z3572⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5405 u26 26) u90 90) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6880,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,Z2719,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4303 u26 26) u90 90) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5860 u120 120),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2086 57),Z7240,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),Z6402,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z7591 u28 28),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3386⟩,⟨⟨(R u76 Z581 76),(R (R Z5321 u26 26) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1720,Z6748,Z1720,Z1720⟩,(R u57 Z2515 57),Z3661⟩,⟨⟨(R u78 (R u76 Z797 76) 78),Z5464,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1909,Z6904,Z1909,Z1909⟩,(R Z2769 u125 125),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4170 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,(R Z5722 u120 120),Z880,Z880⟩,⟨Z1955,(R Z6994 u28 28),Z1955,Z1955⟩,Z2850⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4543 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z6014,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z7337,Z2183,Z2183⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z405 1),(R Z5161 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u76 Z1430 76),Z6530,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2386 126),(R Z7742 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3449⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R (R Z5377 u26 26) u90 90),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1758,Z6782,Z1758,Z1758⟩,(R u116 Z2602 116),Z3727⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4239 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z5782,Z940,Z940⟩,⟨(R u7 Z1987 7),Z7057,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z306 7),Z4616,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z6154,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 Z2228 111),Z7440,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5201 u22 22) u26 26) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u93 Z1592 93),Z6634,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u111 Z2439 111),Z3510⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5393 u26 26) u90 90),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u100 Z1848 100),Z6838,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u116 Z2649 116),Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4286 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5820 u120 120),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2044,Z7177,Z2044,Z2044⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z330 71),(R Z4711 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),Z6334,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2272 76),Z7557,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3355⟩,⟨⟨(R u76 Z526 76),(R (R Z5282 u22 22) u120 120),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1692 65),Z6726,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3619⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5409 u26 26) u90 90) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6887,Z1871,Z1871⟩,(R (R Z2743 u54 54) u61 61),Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4308 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5870 u120 120),Z1105,Z1105⟩,⟨(R u57 Z2102 57),Z7247,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z5085 u26 26) u84 84) u90 90) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,Z6418,Z1372,Z1372⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7623,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3413⟩,⟨⟨(R u76 Z585 76),(R (R Z5325 u26 26) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1735 u36 36),Z6753,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2522 57),Z3671⟩,⟨⟨(R u1 Z814 1),Z5473,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1921,Z6912,Z1921,Z1921⟩,(R u126 Z2806 126),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4186 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5743,Z897,Z897⟩,⟨Z1960,Z7003,Z1960,Z1960⟩,Z2864⟩,⟨⟨(R Z269 u14 14),Z4567,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1145 7),Z6050,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z7345,Z2188,Z2188⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z424 65),(R Z5176 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1487 93),(R Z6546 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7749 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3472⟩,⟨⟨(R u78 Z632 78),(R (R Z5381 u26 26) u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1788 u36 36),Z6807,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2632,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4254 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R Z5793 u120 120),Z954,Z954⟩,⟨(R u71 Z2007 71),Z7113,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z317 7),Z4635,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u32 Z1187 32),(R Z6194 u28 28),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u111 Z2234 111),(R Z7449 u28 28),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3319⟩,⟨⟨(R u78 Z484 78),(R (R (R (R Z5205 u22 22) u26 26) u90 90) u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1604 u96 96),Z6670,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u111 Z2444 111),Z3519⟩,⟨⟨Z705,(R (R Z5397 u26 26) u90 90),Z705,Z705⟩,⟨(R u100 Z1853 100),(R Z6844 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2658,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4294 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u22 22),Z5842,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u100 Z2057 100),Z7204,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z334,(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z6362 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7581,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3373⟩,⟨⟨(R u76 Z573 76),(R (R Z5300 u22 22) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1700 65),Z6735,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u111 Z2485 111),Z3637⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5413 u26 26) u90 90),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1894,(R Z6891 u28 28),Z1894,Z1894⟩,Z2748,Z3830⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4327,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1114,Z5966,Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z7297 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z366 71),(R Z5140 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1377,Z6434,Z1377,Z1377⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z7689 u28 28),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3420⟩,⟨⟨(R u76 Z589 76),(R (R Z5365 u26 26) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1743,Z6760,Z1743,Z1743⟩,(R u121 Z2542 121),Z3689⟩,⟨⟨(R u65 Z840 65),Z5480,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,Z6921,Z1925,Z1925⟩,(R u126 Z2818 126),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5502,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6966,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2830⟩,⟨⟨Z194,(R Z4358 u120 120),Z194,Z194⟩,⟨(R Z1124 u94 94),Z5986,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z7324,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z386,(R Z5150 u84 84),Z386,Z386⟩,⟨Z1387,(R Z6494 u28 28),Z1387,Z1387⟩,⟨(R u111 Z2336 111),(R Z7696 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3428⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5370 u26 26) u90 90) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u100 Z1751 100),Z6771,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2551 121),Z3708⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4195 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5758 u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1972,Z7041,Z1972,Z1972⟩,(R Z2872 u120 120)⟩,⟨⟨Z289,Z4590,Z289,Z289⟩,⟨(R u71 Z1161 71),Z6098,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,Z7398,Z2204,Z2204⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z436,(R (R Z5191 u84 84) u120 120),Z436,Z436⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6574,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u111 Z2431 111),(R Z7758 u28 28),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3498⟩,⟨⟨(R u78 Z680 78),(R (R Z5386 u26 26) u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u100 Z1793 100),Z6818,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u116 Z2642 116),Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4274 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R Z5808 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7124,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z322 71),(R Z4662 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u22 22),Z6294,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2245,Z7497,Z2245,Z2245⟩,Z3328⟩,⟨⟨(R Z514 u12 12),(R Z5258 u22 22),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1659,Z6714,Z1659,Z1659⟩,(R u111 Z2451 111),Z3546⟩,⟨⟨(R u7 Z719 7),(R (R Z5402 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6868,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u116 (R u100 Z2700 100) 116),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4300 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1054 93),Z5856,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u100 Z2074 100),Z7233,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z6382,Z1358,Z1358⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7588 u28 28),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3382⟩,⟨⟨(R u76 Z578 76),(R (R Z5318 u26 26) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1712,Z6742,Z1712,Z1712⟩,Z2507,Z3647⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z5454,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1903,Z6896,Z1903,Z1903⟩,Z2764,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,Z5713,Z859,Z859⟩,⟨Z1952,(R Z6982 u28 28),Z1952,Z1952⟩,Z2843⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4523,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z6002,Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),Z7331,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z395 1),(R Z5156 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1391,Z6510,Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z7737 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3445⟩,⟨⟨(R u76 Z598 76),(R (R Z5374 u26 26) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1755,Z6778,Z1755,Z1755⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3716⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4223 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,Z5773,Z926,Z926⟩,⟨Z1977,Z7054,Z1977,Z1977⟩,(R Z2876 u120 120)⟩,⟨⟨(R u78 Z293 78),(R Z4610 u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1169 71),(R Z6130 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 Z2220 111),Z7418,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u111 Z3254 111)⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z5198 u22 22) u26 26) u90 90),(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨(R u32 Z1560 32),Z6610,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2435 111),Z7823,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3505⟩,⟨⟨(R u78 Z689 78),(R (R Z5390 u26 26) u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1817,Z6833,Z1817,Z1817⟩,(R u116 Z2646 116),Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4280 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,(R Z5815 u120 120),Z973,Z973⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7162,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z327 71),Z4679,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6314,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z7523 u28 28),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3351⟩,⟨⟨Z519,(R Z5270 u22 22),Z519,Z519⟩,⟨(R u1 Z1672 1),Z6723,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2472,Z3574⟩,⟨⟨(R u71 Z739 71),(R (R Z5406 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6884,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z2735,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4304 u26 26) u90 90) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5861 u120 120),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2089 57),Z7241,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1366 u28 28),Z6406,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2287 76),(R Z7592 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3388⟩,⟨⟨(R u76 Z582 76),(R (R Z5322 u26 26) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1729,Z6750,Z1729,Z1729⟩,(R u57 Z2516 57),Z3663⟩,⟨⟨(R u78 Z799 78),Z5466,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1914,Z6905,Z1914,Z1914⟩,(R Z2770 u125 125),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4172 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z5738,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1956,(R Z6995 u28 28),Z1956,Z1956⟩,Z2851⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4551,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z6026,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,Z7338,Z2185,Z2185⟩,(R u116 Z3106 116)⟩,⟨⟨(R u65 Z415 65),(R Z5163 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6534 u28 28),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2388 126),(R Z7743 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3469⟩,⟨⟨(R Z625 u29 29),(R (R Z5378 u26 26) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1763,Z6795,Z1763,Z1763⟩,Z2611,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4246 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,Z5785,Z941,Z941⟩,⟨(R u7 Z1990 7),Z7063,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4619,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z6174,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2230,(R Z7444 u28 28),Z2230,Z2230⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R (R (R Z5202 u22 22) u26 26) u90 90),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R u93 Z1594 93),Z6638,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u111 Z2440 111),Z3512⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z5394 u26 26) u90 90) u120 120),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6839 u28 28),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2651,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4287 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5825 u120 120),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z2052 u36 36),Z7191,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z331 71),Z4719,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),Z6350,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u100 Z2273 100),(R Z7568 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3357⟩,⟨⟨(R u76 Z529 76),(R (R Z5289 u22 22) u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1694 65),Z6730,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2480 u46 46) u64 64),Z3620⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5410 u26 26) u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1873,Z6888,Z1873,Z1873⟩,(R (R Z2744 u54 54) u61 61),Z3827⟩⟩,⟨⟨⟨Z141,(R (R Z4310 u26 26) u90 90),Z141,Z141⟩,⟨Z1108,Z5954,Z1108,Z1108⟩,⟨(R u121 Z2112 121),(R Z7248 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,Z6422,Z1373,Z1373⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z7647 u28 28),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3415⟩,⟨⟨(R u76 Z586 76),(R (R Z5326 u26 26) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u100 Z1739 100),Z6756,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2535 121),Z3672⟩,⟨⟨(R u1 Z817 1),Z5474,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1922,Z6916,Z1922,Z1922⟩,(R u126 Z2807 126),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4189 u22 22) u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z5744 u120 120),Z909,Z909⟩,⟨Z1963,Z7022,Z1963,Z1963⟩,Z2865⟩,⟨⟨(R Z270 u22 22),Z4575,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1146 7),Z6058,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z7347,Z2189,Z2189⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z427 65),(R Z5183 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1490 93),(R Z6550 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7750 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3475⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z5382 u26 26) u90 90),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R Z1789 u36 36),(R Z6808 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2634 u52 52),Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4269 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,Z5795,Z958,Z958⟩,⟨(R u71 Z2010 71),Z7117,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z318 71),(R Z4639 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1189,Z6198,Z1189,Z1189⟩,⟨Z2235,Z7490,Z2235,Z2235⟩,Z3321⟩,⟨⟨Z493,(R (R (R Z5206 u22 22) u26 26) u90 90),Z493,Z493⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6674,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R u111 Z2446 111),Z3521⟩,⟨⟨(R u7 Z707 7),(R (R Z5398 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6847 u28 28),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2659,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4295 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1047 u22 22) u29 29),Z5846,(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u100 Z2061 100),Z7215,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5064 u22 22) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z6366,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2278 76),Z7582,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3375⟩,⟨⟨(R u76 Z574 76),(R Z5302 u22 22),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1701 65),Z6736,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u111 Z2487 111),Z3641⟩,⟨⟨Z758,(R (R Z5414 u26 26) u90 90),Z758,Z758⟩,⟨Z1895,Z6892,Z1895,Z1895⟩,Z2751,Z3831⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4334,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1115,Z5970,Z1115,Z1115⟩,⟨(R u121 Z2121 121),Z7301,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z367 71),(R Z5143 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1378,Z6446,Z1378,Z1378⟩,⟨(R u111 Z2323 111),(R Z7690 u28 28),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3422⟩,⟨⟨(R u76 Z590 76),(R (R Z5366 u26 26) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1744,Z6763,Z1744,Z1744⟩,(R u121 Z2544 121),Z3690⟩,⟨⟨(R u65 Z843 65),Z5489,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z6926,Z1928,Z1928⟩,(R Z2821 u120 120),Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29892 ok29892)
