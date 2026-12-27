import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s39895 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 6125039693076896153626) (lf 90117)) (node (lf 127005875298467) (lf 1117018061242564708) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 8486457142587358347328) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071985919098699946) (lf 7453160220494521352200) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 352267) (lf 125351036682247) (lf 8781397866791225835556) (lf 352267)) (node (lf 846773498580123812) (lf 125351037157404) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48933972369477) (lf 1053958868151566420) (lf 48933972369477) (lf 48933972369477)) (node (lf 206716307161176) (lf 891813890416492552) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517546408279781031942) (lf 1116992772206690358) (lf 891813893100847152) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 1026915279752052780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 1103466580496564236) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 8560009903114404757516) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 136348770959432) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 1053942375477149750) (lf 12819325111) (lf 12819325111)) (node (lf 61029942616135) (lf 1103500667370799146) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 7969741118750436147220) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138823) (lf 3408249) (lf 6272640667264605274138) (lf 1138823)) (node (lf 1333122667527847972) (lf 1053936877918584860) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729259986953) (lf 1053947873035288640) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 6051252706886319079432) (lf 16040943791) (lf 16040943791))) (node (node (lf 385041) (lf 819749699509993516) (lf 972878685588357156) (lf 385041)) (node (lf 11879702699) (lf 1053968763756265500) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834291348) (lf 136347495694422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007229) (lf 8560172030501967134728) (lf 2007229) (lf 2007229))) (node (node (lf 12416458901) (lf 102261024309259) (lf 1044939579503476798) (lf 12416458901)) (node (lf 136902151184567) (lf 8634112148975479734316) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967070879) (lf 1103489670777962516) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 8560036924712169029644) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293663) (lf 1117009263874179083) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 9150449853951027707962) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805324288199) (lf 1103509465208782916) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 909828289731313684) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 9328361479) (lf 6125057710773940551712) (lf 1409392645)) (node (lf 129205167038635) (lf 102260353220636) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768067) (lf 6443155528) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 828752500516749320) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 1035922481355735084) (lf 8560081975002093977638) (lf 3288604689)) (node (lf 3288702993) (lf 837764094462738476) (lf 3288702993) (lf 3288702993)) (node (lf 53332287348809) (lf 9150639022727563657306) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 5903624713299868942348) (lf 3285391) (lf 3285391))) (node (node (lf 32437673631771) (lf 954868683447631936) (lf 7305793463174249873470) (lf 32437673631771)) (node (lf 105015911276699) (lf 8043645207327418089526) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772459235) (lf 1103472078994309146) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 7969903243938975268876) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 136348770959446) (lf 15235063971) (lf 15235063971)) (node (lf 6644359235) (lf 981886979388653626) (lf 6644359235) (lf 6644359235)) (node (lf 8121032807) (lf 6493884492663606050824) (lf 8121032807) (lf 8121032807)) (node (lf 3178841) (lf 828747003898052630) (lf 3178841) (lf 3178841)))) (node (node (node (lf 73735) (lf 105562444922908) (lf 882806692772347936) (lf 73735)) (node (lf 59926672416781) (lf 5771952156) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 1117018059967332424) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 8781397851398063046664) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 100064618528822) (lf 8781532975879558823974) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 94563771940908) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 720650715424620552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 6051225687487578062860) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 1116998270033264704) (lf 8781695132953935151192) (lf 15944730714125)) (node (lf 35738356211743) (lf 954863183003811894) (lf 35738356211743) (lf 35738356211743)) (node (lf 59930162274341) (lf 1103490771363348516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 6272613642368306118676) (lf 3440955) (lf 3440955))) (node (node (lf 125905692565637) (lf 126452897726560) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953868501719538221060) (lf 9150611983537613340730) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930564976683) (lf 7305577260705321746440) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 7231844337501482516506) (lf 155655)) (node (lf 1035927981531652230) (lf 1117019159478976523) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821732469624815622) (lf 105559559422016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 8781325793804024987656) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 126452897726492) (lf 7231889378995314442276) (lf 1400971)) (node (lf 846773498580074636) (lf 119853210615836) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544200349672429731908) (lf 9150611997831264501844) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1121531563521933528) (lf 1044936277747367944) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 100615985488019) (lf 864793392365174842) (lf 1071957878195994672) (lf 100615985488019)) (node (lf 105015777091735) (lf 981879283209945132) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321693) (lf 1103489670241091596) (lf 6510321693) (lf 6510321693)) (node (lf 3244315) (lf 828752500785184780) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 981901273039798283) (lf 10805829787) (lf 10805829787)) (node (lf 12819292319) (lf 9150611981338590085174) (lf 12819292319) (lf 12819292319)) (node (lf 56631493189671) (lf 134703329247300) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342661) (lf 828755799856988180) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3506553) (lf 6494019610548032061466) (lf 1204363)) (node (lf 58827831877675) (lf 100060390408220) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745161) (lf 9150611986836148224064) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958065) (lf 828750301493461000) (lf 1958065) (lf 1958065))) (node (node (lf 81605370723245044590002182) (lf 94567060275244) (lf 7969885242734605287460) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 7084369473998944649260) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 1053968763756265558) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577847487) (lf 8191246156226359771144) (lf 16577847487) (lf 16577847487))) (node (node (lf 14564139157) (lf 1035930177937129530) (lf 1071964475802632260) (lf 14564139157)) (node (lf 1531963) (lf 837769591081353270) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517664) (lf 1103509461987557396) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309863) (lf 828759097855049740) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 9060483158) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115288670369) (lf 102261024423994) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 1103512763877933126) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 7969876226739257507860) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 136348502523915) (lf 8560027928508030550048) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 1053944574500093980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663117) (lf 136347495612488) (lf 1663117) (lf 1663117)) (node (lf 2007251) (lf 7969732104954111623176) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 1053936877918584843) (lf 909828290939273254) (lf 5570207763)) (node (lf 12953460911) (lf 8486340038001930223660) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 1053968763756265568) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 6493920523659648335884) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 981890277923356683) (lf 7969885260326791331908) (lf 85232590957989897410068490)) (node (lf 855787295844221082) (lf 8633941017687197483062) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007363) (lf 1103509462390210586) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 6124994653782087483412) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 1026940568519524363) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 1053944574500323386) (lf 15235326147) (lf 15235326147)) (node (lf 7047258185) (lf 7305541231908302716936) (lf 7047258185) (lf 7047258185)) (node (lf 3440987) (lf 828750302432985110) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122439) (lf 116557292929052) (lf 7305793446681575456800) (lf 1122439)) (node (lf 11068532857727317475340) (lf 126450682888220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 116554675699796) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 7305676339897124077576) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946329093) (lf 981884780365135883) (lf 8560199068592405823526) (lf 1946329093)) (node (lf 3422855189) (lf 1035922479140896812) (lf 3422855189) (lf 3422855189)) (node (lf 122610379350219) (lf 1103475376321282056) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521677) (lf 9328836680) (lf 51129505521677) (lf 51129505521677)) (node (lf 11732417495893935505438) (lf 9150539923744552026166) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13134568224772871192612) (lf 1103509463061299236) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162431) (lf 7231844334202947633172) (lf 3162431) (lf 3162431))) (node (node (lf 125355399856260) (lf 128649974775819) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295802051) (lf 954868679756546112) (lf 14295802051) (lf 14295802051)) (node (lf 109412288176133265261609002) (lf 8559955857719852957704) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424613) (lf 7231916392896497319958) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 8560009910810986151962) (lf 286739)) (node (lf 7046750245) (lf 837764092583575580) (lf 7046750245) (lf 7046750245)) (node (lf 126457193447558) (lf 1116998268757917760) (lf 126457193447558) (lf 126457193447558)) (node (lf 1648378493627121710) (lf 6272586614173472079880) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 80999653353768227677749252) (lf 128649974218763) (lf 7231916400593078714404) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1117012562409111580) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 119853210615894) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007723) (lf 7453340364479616499720) (lf 1007723) (lf 1007723))) (node (node (lf 12416376981) (lf 954865381221548043) (lf 7969876242132420296752) (lf 12416376981)) (node (lf 105015642742935) (lf 9150566939844758159404) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810645) (lf 1103464382010146836) (lf 1810645) (lf 1810645)) (node (lf 3375389) (lf 8781388846397831544844) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 1026937272333533268) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 864793387868880954) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 134705074077790) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 7231916391796985692180) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3375485) (lf 8560081968405024210970) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 100062001020956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101532535098123517960) (lf 116554004594760) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 974947) (lf 7453205256490795139080) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 94563771711499) (lf 828755801064947750) (lf 1433735)) (node (lf 16040452263) (lf 8043600165833586163756) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 1035947767908532314) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510730430) (lf 8781559980984648679432) (lf 16510730430) (lf 16510730430))) (node (node (lf 14564139145) (lf 1053944574500093963) (lf 1071965575314260038) (lf 14564139145)) (node (lf 11585104751532957843482) (lf 837769592691966006) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913040483) (lf 1103486372377247766) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 8191147079233580695564) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 125351037157387) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 1116994970222919738) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076843046387410583718) (lf 1103512766159634536) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 8560181044298291658772) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 94567328481308) (lf 7010510433512864399392) (lf 13221568645)) (node (lf 1417261) (lf 105558888153116) (lf 1417261) (lf 1417261)) (node (lf 1613965) (lf 1053962166686400584) (lf 1613965) (lf 1613965)) (node (lf 2023603) (lf 828753600028393480) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 837769590141796363) (lf 1071957877524906022) (lf 10403094675)) (node (lf 450611) (lf 7822284272944942678060) (lf 450611) (lf 450611)) (node (lf 12691900403601495457864) (lf 9150639028225121796196) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3178761) (lf 7305577262904345001996) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 1026926277485690944) (lf 8781623064364780814404) (lf 120409073868947)) (node (lf 12953559227) (lf 981884780365283382) (lf 12953559227) (lf 12953559227)) (node (lf 8634112179769926238370) (lf 1103509462792863776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506485) (lf 6493947549655459119124) (lf 3506485) (lf 3506485))) (node (node (lf 303139) (lf 1053962166686400523) (lf 303139) (lf 303139)) (node (lf 14161633475) (lf 8634058113476532584506) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 8781280757807751200776) (lf 16712016103) (lf 16712016103)) (node (lf 3211615) (lf 6125057705276382412822) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122313) (lf 5771591691) (lf 8560262115688654241824) (lf 1122313)) (node (lf 97318390292621) (lf 981901273039798300) (lf 97318390292621) (lf 97318390292621)) (node (lf 102157552558725185994768402) (lf 1117009263874195540) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 7231916385199915925512) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 100062001020939) (lf 828759099868315690) (lf 14295408787)) (node (lf 20669825044) (lf 8043735273822407524396) (lf 20669825044) (lf 20669825044)) (node (lf 122610245066907) (lf 1103490769484300296) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 7969687071156861091852) (lf 3178773) (lf 3178773))) (node (node (lf 10478164982626875768844) (lf 9328918600) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691405471) (lf 1035927976699150390) (lf 106115691405471) (lf 106115691405471)) (node (lf 125909316706469) (lf 1103489671985922086) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326271) (lf 7969732111551181389844) (lf 3326271) (lf 3326271))) (node (node (lf 3154436131) (lf 136348770959456) (lf 3154436131) (lf 3154436131)) (node (lf 14295801989) (lf 1026926274868215872) (lf 14295801989) (lf 14295801989)) (node (lf 131407411962059) (lf 6051207670890045292552) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359079) (lf 882806692101259286) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 828752501724708890) (lf 1138821)) (node (lf 3288637449) (lf 981879282806915100) (lf 3288637449) (lf 3288637449)) (node (lf 57729259987013) (lf 8634058116775067467840) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 7231817306008113594376) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997285959254020) (lf 136347495137291) (lf 855785095276511268) (lf 9887652997285959254020)) (node (lf 7449468971) (lf 136347495694364) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 1117012562409111638) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007709) (lf 7305793433487435923464) (lf 1007709) (lf 1007709))) (node (node (lf 12416376969) (lf 102263910219834) (lf 8560181059691454447664) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 1116987273641721900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001999) (lf 1103473178103300116) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490077) (lf 7231871351402665394188) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 1053958870097805396) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421873) (lf 864793389479493690) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643271) (lf 1103509464806129726) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408201) (lf 8560081965106489327636) (lf 3408201) (lf 3408201)))) (node (node (node (lf 872488965) (lf 3473789) (lf 8560145018799807512602) (lf 872488965)) (node (lf 102816082665643) (lf 1116992771199516700) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385788735498) (lf 1035944469373550664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007699) (lf 8781370829800298774536) (lf 1007699) (lf 1007699))) (node (node (lf 2214731789) (lf 94564442800135) (lf 7010555472807673069606) (lf 2214731789)) (node (lf 3288719405) (lf 8633895976193365557292) (lf 3288719405) (lf 3288719405)) (node (lf 1777753) (lf 8634103167064992415834) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8560289124092278980616) (lf 3195139) (lf 3195139))) (node (node (lf 972878684649324680) (lf 105562176553024) (lf 1044953873154637912) (lf 972878684649324680)) (node (lf 105016045559963) (lf 9150422830154240180278) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913024035) (lf 1103503964563554326) (lf 6913024035) (lf 6913024035)) (node (lf 3326251) (lf 7305793435686459179020) (lf 3326251) (lf 3326251))) (node (node (lf 3422871587) (lf 126453166162006) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 8412670162993851039802) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 5903588682303826657288) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 8560289130689348747284) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 102263641554972) (lf 8560036935707285307424) (lf 11074183301)) (node (lf 59926403964965) (lf 1035933474257109020) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 128649974775880) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 7453232278088559411208) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013723795) (lf 100064886849590) (lf 7305793449980110340134) (lf 12013723795)) (node (lf 3959873587) (lf 8486367059599694495788) (lf 3959873587) (lf 3959873587)) (node (lf 51133398212635) (lf 1103463281693196296) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326217) (lf 8559955859918876213260) (lf 3326217) (lf 3326217))) (node (node (lf 981886983751221386) (lf 1053947874981527616) (lf 8560262136579375169606) (lf 981886983751221386)) (node (lf 1564735) (lf 1053942375476953142) (lf 1564735) (lf 1564735)) (node (lf 59930162520101) (lf 1103478676735262756) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424567) (lf 7305604288900155785236) (lf 3424567) (lf 3424567))) (node (node (lf 827429) (lf 1117012563684425818) (lf 827429) (lf 827429)) (node (lf 46734143692867) (lf 1053944574500405306) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030211084387) (lf 6124985639985762959368) (lf 61030211084387) (lf 61030211084387)) (node (lf 3408225) (lf 8560027923010472411158) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9195012228) (lf 6442680327) (lf 7010510435711887654948) (lf 9195012228)) (node (lf 103915728511141) (lf 1053958868151468060) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 8634058127770183745620) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 8560081958509419560968) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447049751) (lf 1035927978913873974) (lf 8560172049193664806954) (lf 47832447049751)) (node (lf 34638307581975) (lf 8634031084182186917932) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 1103503963624030216) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162391) (lf 7010483400919983849484) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 126452897726536) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 8412697182392592056374) (lf 12953575599) (lf 12953575599)) (node (lf 1099004218327990436) (lf 1103509463195516966) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440961) (lf 7010510426915794632724) (lf 3440961) (lf 3440961))) (node (node (lf 6912663591) (lf 1053967666190827620) (lf 6912663591) (lf 6912663591)) (node (lf 1630279) (lf 954868679890862144) (lf 1630279) (lf 1630279)) (node (lf 130857656139978) (lf 828744803935240200) (lf 130857656139978) (lf 130857656139978)) (node (lf 3539303) (lf 7453367393773962166294) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 6272613645666841002010) (lf 155653)) (node (lf 819750800901554310) (lf 1053968763756265483) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630687948871) (lf 8634031095177303195712) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742821) (lf 7969669054559328321544) (lf 7315742821) (lf 7315742821))) (node (node (lf 614411) (lf 125353386082332) (lf 6494019616045590200356) (lf 614411)) (node (lf 792728653582860428) (lf 126450683002908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132995624981) (lf 1117009263874277460) (lf 51132995624981) (lf 51132995624981)) (node (lf 206716307046488) (lf 909828288926007304) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10671546515) (lf 1116992771199516683) (lf 909828291610361904) (lf 10671546515)) (node (lf 105015777091763) (lf 1035922479141011500) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869909) (lf 1103469879031496716) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 6125057699778824273932) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 116557292945492) (lf 4228112407) (lf 4228112407)) (node (lf 12819325103) (lf 1116992771199860790) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616103) (lf 1103509463463952426) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 8560036929110215540756) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 3424633) (lf 6494001596149522546714) (lf 1204359)) (node (lf 1333122666856742920) (lf 1116987273641295900) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 57730333745221) (lf 1116998268757999680) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 6125039683181291503624) (lf 16040911023) (lf 16040911023))) (node (node (lf 647185) (lf 837764092583575563) (lf 1044936279626416164) (lf 647185)) (node (lf 11879702695) (lf 1117019159478976540) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 1035953265466703958) (lf 52232775721031) (lf 52232775721031)) (node (lf 1810621) (lf 8781532959386884407304) (lf 1810621) (lf 1810621))) (node (node (lf 14563942549) (lf 102263910301754) (lf 891820490707484740) (lf 14563942549)) (node (lf 16711622839) (lf 9150620983040286703660) (lf 16711622839) (lf 16711622839)) (node (lf 14967062686) (lf 1103490770289606676) (lf 14967062686) (lf 14967062686)) (node (lf 3277089) (lf 8781397853597086302220) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293661) (lf 1117009265149542484) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 954865381221662778) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288167) (lf 1103512763743715396) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244363) (lf 1044936278552674324) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 9059926027) (lf 6272631663363885400096) (lf 4630618117)) (node (lf 102816082649251) (lf 981886979388424220) (lf 102816082649251) (lf 102816082649251)) (node (lf 1053962173196812426) (lf 125351037157448) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13651140118577370775602) (lf 7010501413119470108680) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 855785095410728998) (lf 1204243)) (node (lf 4362477585) (lf 8043618180232095678508) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769431) (lf 1035953265466703968) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 6051198665889813790732) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 105562176667712) (lf 8560172060188781084734) (lf 50031738724379)) (node (lf 105015911211163) (lf 864791190456238134) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 134702523695130) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 8560262104693537964044) (lf 3506477) (lf 3506477))) (node (node (lf 11476983971) (lf 119853210615819) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 102261024538682) (lf 13356277955) (lf 13356277955)) (node (lf 7047274569) (lf 828739306377019400) (lf 7047274569) (lf 7047274569)) (node (lf 3342681) (lf 7010456384819777716246) (lf 3342681) (lf 3342681)))) (node (node (node (lf 188423) (lf 9060286492) (lf 891813892027105312) (lf 188423)) (node (lf 59926403915789) (lf 119852807815196) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 1053968763756265544) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 6494019600652427411464) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 100061329932299) (lf 7969885243834116915238) (lf 1220629)) (node (lf 12550824099) (lf 981879282807144492) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 1103472077786349576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 6125012663782550487052) (lf 3293453) (lf 3293453))) (node (node (lf 51129237069837) (lf 116557292929096) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576148527) (lf 8412670160794827784246) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134568226422340206660) (lf 1103492970386636836) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3473723) (lf 6493974571253223391252) (lf 3473723) (lf 3473723))) (node (node (lf 94569074278532) (lf 126450683084811) (lf 94569074278532) (lf 94569074278532)) (node (lf 11953940559313576148996) (lf 8634112156672061128762) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076801099) (lf 7453151213295266594824) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539297) (lf 7969741119849947774998) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548871) (lf 3309935) (lf 7305631313796454940698) (lf 548871)) (node (lf 8486322024707295297670) (lf 1117019160754192486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 1026926274868330560) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076833871) (lf 5903651732698609958920) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1663115) (lf 126450682527755) (lf 7453250307880231714852) (lf 1663115)) (node (lf 1433647) (lf 1026940568519524380) (lf 1433647) (lf 1433647)) (node (lf 12544200349672429731860) (lf 8634112170965712289876) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1121531563521933496) (lf 1071957875511640072) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 819742003734659206) (lf 102263641669690) (lf 8560145030894435418160) (lf 819742003734659206)) (node (lf 135802505339063) (lf 8412697176895033917484) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820701) (lf 1103490769752735756) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 7010501415318493364236) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 981901276328181844) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 8634112154473037873206) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 65428391780423) (lf 134703463465030) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162439) (lf 7453250299084138692628) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3539321) (lf 828755800259641370) (lf 1335435)) (node (lf 58827026554915) (lf 954863182198259740) (lf 58827026554915) (lf 58827026554915)) (node (lf 12101532535098123534404) (lf 8634112159970596012096) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1908913) (lf 7010483398720960593928) (lf 1908913) (lf 1908913))) (node (node (lf 1302667) (lf 94567328710700) (lf 8560181053094384680996) (lf 1302667)) (node (lf 12819226795) (lf 819749695013699628) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 1117019159478976598) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577716415) (lf 8560181037701221892104) (lf 16577716415) (lf 16577716415))) (node (node (lf 12416458889) (lf 1035930175722176523) (lf 972886383511928902) (lf 12416458889)) (node (lf 34638576050203) (lf 7822257256844736544822) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457348640) (lf 1103472078725873686) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408169) (lf 7010555458514021908492) (lf 3408169) (lf 3408169))) (node (node (lf 12953329823) (lf 6443155467) (lf 12953329823) (lf 12953329823)) (node (lf 869299194305118384) (lf 1026922976333332538) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266394310) (lf 1103509465611436106) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277139) (lf 8560172037099036901396) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9463472261) (lf 94560953008135) (lf 6272640670563140157472) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1116994970222805020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624713357) (lf 119853210615880) (lf 13624713357) (lf 13624713357)) (node (lf 2007219) (lf 8560027915313891016712) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1053936880133685292) (lf 972878685722574886) (lf 1812127763)) (node (lf 12953460909) (lf 8633913990591875072044) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 1117019159478976608) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 828743704692031500) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776339) (lf 105559559241739) (lf 8560181070686570725444) (lf 102815008776339)) (node (lf 855787295844155546) (lf 9150449851752004452406) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504007331) (lf 1103472079396962336) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 8559964871516177481748) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 1026940571136852058) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 1116994970223034426) (lf 13624729795) (lf 13624729795)) (node (lf 8121032777) (lf 7453115184498247565320) (lf 8121032777) (lf 8121032777)) (node (lf 3473755) (lf 7010483406417541988374) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1237127) (lf 116553869918219) (lf 8560172043696106668064) (lf 1237127)) (node (lf 11068532859376786243596) (lf 128649974579228) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 1026937269984608340) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7453250292487068925960) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704491029) (lf 981884783653765174) (lf 8781559997477323096102) (lf 5704491029)) (node (lf 20669939748) (lf 1053936877918814252) (lf 20669939748) (lf 20669939748)) (node (lf 122610379350171) (lf 134702523547656) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 7010456379322219577356) (lf 3260687) (lf 3260687))) (node (node (lf 10478164982626875818004) (lf 119855827861576) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11732412989545260630046) (lf 981884780365398070) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13134568226422339960868) (lf 1103512761596231716) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3211583) (lf 7305631310497920057364) (lf 3211583) (lf 3211583))) (node (node (lf 1026915284114751620) (lf 128652189450336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543875) (lf 105558888218688) (lf 15369543875) (lf 15369543875)) (node (lf 109412288176133265261412394) (lf 8781316786604770230280) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457381) (lf 7305703369191469744150) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 6125057707475405668378) (lf 548883)) (node (lf 3288653833) (lf 94562832187420) (lf 3288653833) (lf 3288653833)) (node (lf 15436669062) (lf 981890278326222912) (lf 15436669062) (lf 15436669062)) (node (lf 1648378493358686254) (lf 6493947543058389352456) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 9887580933094851559428) (lf 128652189450268) (lf 7305703376888051138596) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 125351037239324) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 1026940568519524438) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 7969849198544423469064) (lf 1007707) (lf 1007707))) (node (node (lf 10805764233) (lf 954865384912748602) (lf 8560172052492199690288) (lf 10805764233)) (node (lf 7010591510958326464662) (lf 1026915279752134700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1103466581033435156) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 6272640659568023879692) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 1026937269984591883) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 7822284280641524072506) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214755541699262988326) (lf 134705745166440) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293511) (lf 7305703368091958116372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 3391869) (lf 909828290133966874) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1026920777309929500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 981901273039798344) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7969714090555602108424) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 94567328825388) (lf 8560054953404329705510) (lf 1433759)) (node (lf 16040583343) (lf 819749696624312364) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 1053962166686449754) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510599358) (lf 8191327221019652587528) (lf 16510599358) (lf 16510599358))) (node (node (lf 828750302433935496) (lf 1053944576715079738) (lf 972888582535184458) (lf 828750302433935496)) (node (lf 11585104749883086422042) (lf 8412553067204515938358) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181475939) (lf 1103489670912180246) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 8560081960708442816524) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 125353654517846) (lf 2885984291) (lf 2885984291)) (node (lf 869298094524989600) (lf 954865381355978810) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076870068535266164902) (lf 5460866824533992112136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 8560199058696801173524) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 100064618266652) (lf 7231871362397781671968) (lf 10000375941)) (node (lf 26941055131685) (lf 981890277923356700) (lf 26941055131685) (lf 26941055131685)) (node (lf 1810573) (lf 1117012562409111624) (lf 1810573) (lf 1810573)) (node (lf 1859795) (lf 7010510420318724866056) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 837769595577647158) (lf 7305766428382346068006) (lf 12013707411)) (node (lf 483379) (lf 864785692227010604) (lf 483379) (lf 483379)) (node (lf 16711885013) (lf 9150639029324633423974) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 7453151215494289850380) (lf 3211529) (lf 3211529))) (node (node (lf 837756402512576650) (lf 1035933476472012864) (lf 8560289157077627813956) (lf 837756402512576650)) (node (lf 12685107373) (lf 100062001168438) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 1103473179177041956) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 828747003763834900) (lf 3522869) (lf 3522869))) (node (node (lf 6778298403) (lf 1053962168901124186) (lf 6778298403) (lf 6778298403)) (node (lf 15235375299) (lf 9150566947541339553850) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 5534689829625983565832) (lf 16712016101) (lf 16712016101)) (node (lf 3318163) (lf 6272631657866327261206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899020805) (lf 119855827861532) (lf 6272640672762163413028) (lf 4899020805)) (node (lf 103915460059301) (lf 116554675683356) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 981901273442500692) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 7305703361494888349704) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 100064887046198) (lf 909828291207708714) (lf 14295408773)) (node (lf 1499191) (lf 954857685445673004) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1103492968507588616) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 6125039685380314759180) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 125353386082376) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 1053942375477067830) (lf 12953575611) (lf 12953575611)) (node (lf 128108474179749) (lf 1103490771497566246) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 6272640663966070390804) (lf 3350935) (lf 3350935))) (node (node (lf 3691307043) (lf 1035953267681312868) (lf 3691307043) (lf 3691307043)) (node (lf 15369543813) (lf 1035933474257174592) (lf 15369543813) (lf 15369543813)) (node (lf 131407411962027) (lf 6124994647185017716744) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408231) (lf 1044936278686892054) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 7010501423015074758682) (lf 1204357)) (node (lf 7046832165) (lf 94564442800156) (lf 7046832165) (lf 7046832165)) (node (lf 40136939708425) (lf 9150566950839874437184) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958119) (lf 7305604282303086018568) (lf 1958119) (lf 1958119))) (node (node (lf 11610988677) (lf 136348770959388) (lf 882806693040783396) (lf 11610988677)) (node (lf 4228243495) (lf 1035953265466703900) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 125351037239382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 893021) (lf 7453367386077380771848) (lf 893021) (lf 893021))) (node (node (lf 14563860617) (lf 981886979388424203) (lf 8560262124484747264048) (lf 14563860617)) (node (lf 9076653869361651826838) (lf 8486529189186280128556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001951) (lf 1103475377126588436) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 7305658327697637818380) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 1053958868151468043) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421857) (lf 8412580091001303466042) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608643239) (lf 1103490773510832196) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457353) (lf 8781442893991406600212) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 7305793443383040573466) (lf 1409359877)) (node (lf 129204361732267) (lf 864793387331960860) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698504387) (lf 1053958868151468104) (lf 14698504387) (lf 14698504387)) (node (lf 1007667) (lf 6125057697579801018376) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 94564442800139) (lf 7231916401692590342182) (lf 3288473613)) (node (lf 35737416622125) (lf 9150404810258172526636) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287348821) (lf 9150612001129799385178) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 8781695088973470040072) (lf 3219847) (lf 3219847))) (node (node (lf 972878685320429704) (lf 105557948629003) (lf 1071975470918910040) (lf 972878685320429704)) (node (lf 103916399648939) (lf 864791188845625398) (lf 103916399648939) (lf 103916399648939)) (node (lf 7181459523) (lf 1103509462121775126) (lf 7181459523) (lf 7181459523)) (node (lf 3375405) (lf 8560172032700990390284) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 128652189450326) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 8486457139288823463994) (lf 5570601027) (lf 5570601027)) (node (lf 57731273498697) (lf 6051162634893771505672) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408215) (lf 8781695095570539806740) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 102258473926667) (lf 7231916398394055458848) (lf 13221666949)) (node (lf 59926403964941) (lf 1053947873035026460) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 136347495694408) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 7969741112153366380552) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 954863185621057590) (lf 7453367402570055188518) (lf 14161207443)) (node (lf 3691405347) (lf 8633941012189639344172) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 1103464381204840456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 8781316788803793485836) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 1053947873035026443) (lf 8560289158177139441734) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 1116992771199664182) (lf 35738356244535) (lf 35738356244535)) (node (lf 55531981545509) (lf 134702523777060) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522871) (lf 7453178241490100633620) (lf 3522871) (lf 3522871))) (node (node (lf 6778363941) (lf 125353386082400) (lf 6778363941) (lf 6778363941)) (node (lf 55530236715075) (lf 1116994970223116346) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030211084363) (lf 6493920521460625080328) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 6494001593950499291158) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 9060483100) (lf 7305658340891777351716) (lf 1138699)) (node (lf 97318390243469) (lf 1117009263874179100) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 9150566961834990714964) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8781442887394336833544) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 1035927976698888203) (lf 7969903260431649685546) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 9150539918246993887276) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253801626) (lf 1103509461182251016) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211543) (lf 7231844329804901122060) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 126453166161992) (lf 6375612447) (lf 6375612447)) (node (lf 12953575583) (lf 9150566945342316298294) (lf 12953575583) (lf 12953575583)) (node (lf 1099005867796758692) (lf 1103512761730449446) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3506497) (lf 7231871355800711905300) (lf 3506497) (lf 3506497))) (node (node (lf 30239724199971) (lf 1053967666459263076) (lf 30239724199971) (lf 30239724199971)) (node (lf 47833655337027) (lf 8043735284817523802176) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857656139946) (lf 7010438362724686807048) (lf 130857656139946) (lf 130857656139946)) (node (lf 3359083) (lf 8560172038198548529174) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 828750302701420570) (lf 286725)) (node (lf 1035923583015338118) (lf 1053968765970890854) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 9150539929242110165056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742765) (lf 8191029983444245594120) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155211) (lf 125351036682251) (lf 828755800930730020) (lf 1155211)) (node (lf 846773498580123788) (lf 128649974693916) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 46734814781461) (lf 8486529211176512684116) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 972878683709308936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159251) (lf 1116992772475125814) (lf 972878686393663536) (lf 12282159251)) (node (lf 101717107957927) (lf 1053936877918928940) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 1103472078054785036) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 6272631652368769122316) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 116554004594699) (lf 6375596055) (lf 6375596055)) (node (lf 12819325087) (lf 8486529194683838267446) (lf 12819325087) (lf 12819325087)) (node (lf 57731273252903) (lf 1103489672657010736) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 8781397857995132813332) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 3449251) (lf 828753601236353050) (lf 1335431)) (node (lf 1333122667527831560) (lf 837769590141796380) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 48933166948361) (lf 8486529200181396406336) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958121) (lf 6272613635771236352008) (lf 1958121) (lf 1958121))) (node (node (lf 647199) (lf 837764098019508268) (lf 1071957877390688292) (lf 647199)) (node (lf 12819243183) (lf 1117021358502264860) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 1053967664244621398) (lf 52232775720983) (lf 52232775720983)) (node (lf 16376365244) (lf 7453376393276635529224) (lf 16376365244) (lf 16376365244))) (node (node (lf 12416360585) (lf 1026922976333217803) (lf 972885284000301124) (lf 12416360585)) (node (lf 16711688377) (lf 9150638997438796218412) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 1103500665894404116) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 828755799320117260) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293649) (lf 119855827861590) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557171361) (lf 102260353335354) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608413863) (lf 1103500669249847366) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260747) (lf 1071957876316946452) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483200005) (lf 9060401163) (lf 6493992592248802672672) (lf 2483200005)) (node (lf 129205167055019) (lf 102261024309276) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663173) (lf 126450683002952) (lf 1663173) (lf 1663173)) (node (lf 2023669) (lf 7305649318299359805448) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1035922481624170540) (lf 882806693175001126) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 837764095133827116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882121) (lf 1053967664244621408) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 105558888153099) (lf 8560181067388035842110) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 8412580088802280210486) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 1103489671180615706) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 8560289126291302236172) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 119856096346202) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 1026922976333447226) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 7010393326728413020168) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 7231817313704694988822) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 4832067595) (lf 972878685319921696) (lf 319495)) (node (lf 11068262641749675245580) (lf 6443040796) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 1117019159478976584) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 828755799051681800) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946329107) (lf 100064886964278) (lf 8560181054193896308774) (lf 1946329107)) (node (lf 12550824083) (lf 94564443029548) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 1103473177297993736) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 6272586616372495335436) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 116557561364552) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148511) (lf 8486457137089800208438) (lf 34638576148511) (lf 34638576148511)) (node (lf 13134568226422340206628) (lf 1103500666968145956) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3506491) (lf 828750302298767380) (lf 3506491) (lf 3506491))) (node (node (lf 125355869642914) (lf 126453166162016) (lf 125355869642914) (lf 125355869642914)) (node (lf 97926681115941660810297348) (lf 9150620990736868098106) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61030076604459) (lf 7969660047360073564168) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 8560036930209727168534) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3342703) (lf 7453205266386399789082) (lf 155659)) (node (lf 3288653861) (lf 1117021359777448042) (lf 3288653861) (lf 3288653861)) (node (lf 98531217821735768159698950) (lf 1035933474257289280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 6051225685288554807304) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 126453166161948) (lf 828759099465662500) (lf 1155085)) (node (lf 3288719403) (lf 1035947767908483100) (lf 3288719403) (lf 3288719403)) (node (lf 12544200348022960848916) (lf 9150621005030519259220) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1121531563521802424) (lf 7231979435594699227144) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805764245) (lf 102259413696523) (lf 7305793455477668479024) (lf 10805764245)) (node (lf 101717107859607) (lf 8486484153190006341676) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 1103500665357533196) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 7453223273088327909388) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 116557293027412) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 9150620988537844842550) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 134703731900490) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 8560054943508725055508) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7453250302382673575962) (lf 1597579)) (node (lf 58827831894059) (lf 100061329932316) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527523827993837576) (lf 9150620994035402981440) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15973810352) (lf 7231844327605877866504) (lf 15973810352) (lf 15973810352))) (node (node (lf 1433739) (lf 954857684640038923) (lf 8560262117887677497380) (lf 1433739)) (node (lf 16040452267) (lf 7822239236948668891180) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 1117021358502264918) (lf 47834326425623) (lf 47834326425623)) (node (lf 16040845503) (lf 8781541966586139164680) (lf 16040845503) (lf 16040845503))) (node (node (lf 14563942537) (lf 1035930178205564986) (lf 999907981276201030) (lf 14563942537)) (node (lf 11585104751532957909034) (lf 837769592020877366) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401323098144) (lf 1103478675795738646) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3457321) (lf 7231916387398939181068) (lf 3457321) (lf 3457321))) (node (node (lf 12886220958) (lf 9328918614) (lf 12886220958) (lf 12886220958)) (node (lf 869299194305118368) (lf 1035930175722291258) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870068535266394278) (lf 1103503968992739416) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 7453376399873705295892) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 94567060045852) (lf 6494001599448057430048) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 105557948629020) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14832722061) (lf 1026940568519524424) (lf 14832722061) (lf 14832722061)) (node (lf 2023651) (lf 6272640657369000624136) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 1116987273641295883) (lf 999900283486847014) (lf 5570224147)) (node (lf 105564995961004) (lf 9150422824656682041388) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769417) (lf 1117021358502264928) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 7010429357724455305228) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 1026926277217255488) (lf 8560199085085080240196) (lf 120407194820755)) (node (lf 846779546229620890) (lf 954863182198407222) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15772442819) (lf 134702523744288) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 6125012668180596998164) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 1035947770123173978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 981886979791339578) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 8190984947447971807240) (lf 15638257893) (lf 15638257893)) (node (lf 3490139) (lf 7231844335302459260950) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 116557561364508) (lf 7969885240535582031904) (lf 1368199)) (node (lf 97318390292645) (lf 136347495497756) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 1035944469373567060) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 828759097586614280) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704425477) (lf 100062001020935) (lf 8560262118987189125158) (lf 5704425477)) (node (lf 20669939732) (lf 1116987273641525292) (lf 20669939732) (lf 20669939732)) (node (lf 121510733373595) (lf 855758704245981192) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 7231817308207136849932) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875817996) (lf 119856096297032) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691405495) (lf 100062001283126) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108474425541) (lf 134702523793446) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277119) (lf 7969714097152671875092) (lf 3277119) (lf 3277119))) (node (node (lf 125355869642884) (lf 136348502524000) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377182403) (lf 981890277923422272) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288167125515646877738) (lf 5682272789415183171592) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 7969786155846221561878) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 6272631660065350516762) (lf 77978150488493595035746308)) (node (lf 7046832167) (lf 954857684640038940) (lf 7046832167) (lf 7046832167)) (node (lf 126457193447558) (lf 8412697187890150195264) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943847) (lf 828747002958528520) (lf 16040943847) (lf 16040943847))) (node (node (lf 9887652990688889487364) (lf 136347495137287) (lf 7969786163542802956324) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 126450683084828) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1035947767908483158) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 8560145008904202862600) (lf 1007675) (lf 1007675))) (node (node (lf 12416458903) (lf 102263641784378) (lf 8781532981377116962864) (lf 12416458903)) (node (lf 9076653869361651925158) (lf 1035922479141093420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 1103469879568367636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 6494001588452941152268) (lf 3440925) (lf 3440925))) (node (node (lf 14966579355) (lf 1035944471588290644) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 864793388808405050) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118569510) (lf 1103489673596534846) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342663) (lf 7453277320681902964756) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 1044936278955327514) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 1035927976698888220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175256455500754599946) (lf 116554675683400) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 8191075019440519381000) (lf 974899) (lf 974899))) (node (node (lf 95668115947654) (lf 981879282806915083) (lf 8781415882289246978086) (lf 95668115947654)) (node (lf 8781505959783715651750) (lf 8412535047308448284716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 1117012562409160794) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15973728446) (lf 8560262102494514708488) (lf 15973728446) (lf 15973728446))) (node (node (lf 972865490509791368) (lf 1116994970222805003) (lf 1044946176573243466) (lf 972865490509791368)) (node (lf 105016045559987) (lf 8486340043499488362550) (lf 105016045559987) (lf 105016045559987)) (node (lf 7181492323) (lf 1103490770423824406) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 1044936278015803404) (lf 3260715) (lf 3260715))) (node (node (lf 3422855203) (lf 126452897726550) (lf 3422855203) (lf 3422855203)) (node (lf 1597507) (lf 8043735281518988918842) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 5534653800828964536328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 8781559987581718446100) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 100059182235659) (lf 7305658338692754096160) (lf 11074117765)) (node (lf 26941055131661) (lf 105559559241756) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832672909) (lf 125351037239368) (lf 14832672909) (lf 14832672909)) (node (lf 1859763) (lf 7231871349203642138632) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 864791188308672523) (lf 8560145025396877279270) (lf 14161191059)) (node (lf 417827) (lf 8043645201829859950636) (lf 417827) (lf 417827)) (node (lf 16644776148) (lf 134704670924888) (lf 16644776148) (lf 16644776148)) (node (lf 3227913) (lf 7969660049559096819724) (lf 3227913) (lf 3227913))) (node (node (lf 981871590588432522) (lf 1035933474257109003) (lf 8781695121958818873412) (lf 981871590588432522)) (node (lf 12953559213) (lf 1026920777310076982) (lf 12953559213) (lf 12953559213)) (node (lf 57731139264581) (lf 747687706351681572) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359031) (lf 7010456383720266088468) (lf 3359031) (lf 3359031))) (node (node (lf 368677) (lf 1117012563415990362) (lf 368677) (lf 368677)) (node (lf 8338874188302428700867) (lf 1026922976333529146) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080093924) (lf 5682263782215928414216) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342687) (lf 6493992586751244533782) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4899086345) (lf 119852807454731) (lf 6494001601647080685604) (lf 4899086345)) (node (lf 95119232770189) (lf 1026937269984591900) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 8412697198885266473044) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 7453277314084833198088) (lf 2023655) (lf 2023655))) (node (node (lf 116558232961156) (lf 1026920777309929483) (lf 972878685991010346) (lf 116558232961156)) (node (lf 34638307680279) (lf 8412670155297269645356) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410684874907) (lf 1103500665089097736) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 6272613637970259607564) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 125351037042699) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372703) (lf 1116992771199778870) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099005867797004484) (lf 1103500667102363686) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375425) (lf 6494001592850987663380) (lf 3375425) (lf 3375425))) (node (node (lf 3691372583) (lf 1035953265466703883) (lf 3691372583) (lf 3691372583)) (node (lf 125908377182341) (lf 1053947873035092032) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411765419) (lf 6272568599774962565128) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424615) (lf 7305766419586253045782) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 7453223280784909303834) (lf 1335429)) (node (lf 7046733833) (lf 1026915279751708700) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745223) (lf 1026926274868412480) (lf 57730333745223) (lf 57730333745223)) (node (lf 1958063) (lf 7453178234893030866952) (lf 1958063) (lf 1958063))) (node (node (lf 94567463469188) (lf 819749699241558060) (lf 891813892295540772) (lf 94567463469188)) (node (lf 7449468967) (lf 1053967664244621340) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 126450683084886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 208915397443676) (lf 7969876220142187741192) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 14564139159) (lf 981886982677020730) (lf 891817192172601406) (lf 14564139159)) (node (lf 9076653868811560468630) (lf 8634103141776224976940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 134702523645972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 7453232280287582666764) (lf 3178785) (lf 3178785))) (node (node (lf 8191210140627843104918) (lf 1053958870366240852) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389105) (lf 8486367067296275890234) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777095) (lf 1103492972534120516) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490121) (lf 882806691967041556) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 8560172040397571784730) (lf 2483101701)) (node (lf 102815948431523) (lf 102259413696540) (lf 102815948431523) (lf 102815948431523)) (node (lf 15772246211) (lf 1117009263874179144) (lf 15772246211) (lf 15772246211)) (node (lf 811091) (lf 6272631650169745866760) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 94567328907308) (lf 7305703377987562766374) (lf 2214731785)) (node (lf 4362477615) (lf 837764093523214380) (lf 4362477615) (lf 4362477615)) (node (lf 48934106603593) (lf 8634112174264247173210) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 5534689831825006821388) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320413320) (lf 105562444988480) (lf 1044957171689521246) (lf 972878685320413320)) (node (lf 103916399583387) (lf 7822284278442500816950) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181459491) (lf 1103512760656707606) (lf 7181459491) (lf 7181459491)) (node (lf 3391789) (lf 7969885229540465754124) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 136348502523990) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 8634031091878768312378) (lf 5033746499) (lf 5033746499)) (node (lf 7047274597) (lf 6124949611188743929864) (lf 7047274597) (lf 7047274597)) (node (lf 3424599) (lf 5903651740395191353366) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 102263909990428) (lf 7305703374689027883040) (lf 13221798021)) (node (lf 26941055082509) (lf 1116998268757737500) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1035953265466703944) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 8191102041038283653128) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 954863182198259723) (lf 7969876236634862157862) (lf 12013756563)) (node (lf 12550856883) (lf 9150449846254446313516) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 675614719150833672) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 5682272791614206427148) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 1116998269764829248) (lf 8560262138778398425162) (lf 18143888236565)) (node (lf 35738356244527) (lf 954863182332723254) (lf 35738356244527) (lf 35738356244527)) (node (lf 59930430971973) (lf 1103486373316771876) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359035) (lf 7969687075554907602964) (lf 3359035) (lf 3359035))) (node (node (lf 6778298373) (lf 125351037239307) (lf 6778298373) (lf 6778298373)) (node (lf 55531042054213) (lf 8486529196882861523002) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930565173323) (lf 828743704423596040) (lf 59930565173323) (lf 59930565173323)) (node (lf 3473761) (lf 828753600967917590) (lf 3473761) (lf 3473761)))) (node (node (node (lf 106507) (lf 6442680331) (lf 7969741127546529169444) (lf 106507)) (node (lf 103915728511117) (lf 119852807929884) (lf 103915728511117) (lf 103915728511117)) (node (lf 981901281160872082) (lf 1026937269984690260) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1693419988264484952) (lf 855785093397463048) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256777031044682629126) (lf 1053942377423388726) (lf 8560262121186212380714) (lf 10256777031044682629126)) (node (lf 11437512784544503578662) (lf 981879282807259180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 1103512759717183496) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227927) (lf 7305631306099873546252) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 128651921014856) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 1026920777310273590) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 1103489672254357546) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 7305658332095684329492) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120685952352403462) (lf 1117018059967332359) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 954868680561950784) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857655943338) (lf 7231799291609604079624) (lf 130857655943338) (lf 130857655943338)) (node (lf 3391851) (lf 8560181045397803286550) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 7010483408616565243930) (lf 548869)) (node (lf 1035927981061849222) (lf 1117019160485757030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 981890277923536960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 8559964864919107715080) (lf 7315693613) (lf 7315693613))) (node (node (lf 1269899) (lf 125353654517788) (lf 7010528450110397169700) (lf 1269899)) (node (lf 846771849111306380) (lf 136347495612444) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 8634103163766457532500) (lf 48933972254741) (lf 48933972254741)) (node (lf 136904835801273) (lf 999900281473581064) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282224791) (lf 864793387331960843) (lf 1044936280431722544) (lf 12282224791)) (node (lf 105015777091751) (lf 1116987273641639980) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 134702523580428) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 6493992581253686394892) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 116557561380948) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 8634103147273783115830) (lf 12819292335) (lf 12819292335)) (node (lf 61029808365639) (lf 1103490772168654896) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260741) (lf 6494019607249497178132) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597575) (lf 3473785) (lf 7231871359099246788634) (lf 1597575)) (node (lf 1400875) (lf 864791188308672540) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 8634103152771341254720) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927409) (lf 6493974564656153624584) (lf 16040927409) (lf 16040927409))) (node (node (lf 647215) (lf 864785690750451723) (lf 8560145024297365651492) (lf 647215)) (node (lf 16040468655) (lf 6863008545114027376684) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 1117018059967332438) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577847519) (lf 7969885227341442498568) (lf 16577847519) (lf 16577847519))) (node (node (lf 14563844233) (lf 1026922978950807610) (lf 1044942878038360132) (lf 14563844233)) (node (lf 136352328261814) (lf 7084387493895012302902) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457348696) (lf 1103503964429336596) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260711) (lf 7453250294686092181516) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 119856096297046) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115557105825) (lf 981886979388538938) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941383) (lf 1103509465343000646) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293515) (lf 7305793440084505690132) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 9060483083) (lf 828752502127362080) (lf 4630683653)) (node (lf 129205167022243) (lf 1026922976333217820) (lf 129205167022243) (lf 129205167022243)) (node (lf 1810635) (lf 128649974693960) (lf 1810635) (lf 1810635)) (node (lf 2007267) (lf 7453223270889304653832) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1053936879865249836) (lf 891813892429758502) (lf 1812111379)) (node (lf 11879702701) (lf 8412553061706957799468) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 1117018059967332448) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 6272559594774731063308) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 105562445103168) (lf 8560262132181328658494) (lf 85232590831888008332066826)) (node (lf 855787295844221098) (lf 8486367065097252634678) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15772475619) (lf 1103500666297057306) (lf 15772475619) (lf 15772475619)) (node (lf 3309873) (lf 5682272796012252938260) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 1026940570868416602) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 1035930175722405946) (lf 14161584323) (lf 14161584323)) (node (lf 8121032805) (lf 7231754255613330292744) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 7305604289999667413014) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 9328721948) (lf 1044936279357980704) (lf 581639)) (node (lf 11068532859376786292772) (lf 125351037042716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 1117021358502264904) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7010528434717234380808) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704425491) (lf 981884783385329718) (lf 7969903258232626429990) (lf 5704425491)) (node (lf 837769598262853778) (lf 1026915279751938092) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825607806998102042) (lf 747672313188892680) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 6493947545257412608012) (lf 3211535) (lf 3211535))) (node (node (lf 51129505521685) (lf 9060401224) (lf 51129505521685) (lf 51129505521685)) (node (lf 96111964126363120197550110) (lf 8634031089679745056822) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134550210374361710628) (lf 1103503965503078436) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522875) (lf 7010483405318030360596) (lf 3522875) (lf 3522875))) (node (node (lf 1026915284114751620) (lf 128651921014880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940565910645915652) (lf 9150639005135377612858) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 109412288176133265261609034) (lf 8191020976244990836744) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391845) (lf 828755799991205910) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 7969714100451206758426) (lf 548875)) (node (lf 2617548809) (lf 819749693805658140) (lf 2617548809) (lf 2617548809)) (node (lf 13356253318) (lf 1053947873035206720) (lf 13356253318) (lf 13356253318)) (node (lf 13503516619794991923246) (lf 6125012661583527231496) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 24740957921293) (lf 128651921014812) (lf 7010555471708161441828) (lf 24740957921293)) (node (lf 3288719399) (lf 1053962166686400540) (lf 3288719399) (lf 3288719399)) (node (lf 12544200349672429617172) (lf 9150639019429028773972) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9187586568371679461560) (lf 7305766411889671651336) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10134659209) (lf 102263910105146) (lf 7453367408067613327408) (lf 10134659209)) (node (lf 135802102669479) (lf 8634058105779951190060) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810651) (lf 1103509461450686476) (lf 1810651) (lf 1810651)) (node (lf 3326235) (lf 8560027917512914272268) (lf 3326235) (lf 3326235))) (node (node (lf 14966595743) (lf 116557561462868) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 9150639002936354357302) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798918) (lf 134704671424600) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 828759098391920660) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3219847) (lf 7231916395095520575514) (lf 1335443)) (node (lf 58827831861283) (lf 981884780365135900) (lf 58827831861283) (lf 58827831861283)) (node (lf 12101532535098123534344) (lf 9150639008433912496192) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1007735) (lf 7305631303900850290696) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 954857688331354156) (lf 8781695104366632828964) (lf 1302663)) (node (lf 12819226791) (lf 819749695953223724) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 1026940568519573594) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510730462) (lf 8560199052099731406856) (lf 16510730462) (lf 16510730462))) (node (node (lf 14564139169) (lf 1053944576446644282) (lf 1044943977549987910) (lf 14564139169)) (node (lf 11585104751532957909018) (lf 8043618185729653817398) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859683) (lf 134702523662358) (lf 1859683) (lf 1859683)) (node (lf 3522857) (lf 7305703363693911605260) (lf 3522857) (lf 3522857))) (node (node (lf 1335331) (lf 125353386082390) (lf 1335331) (lf 1335331)) (node (lf 869299194305052832) (lf 1053944574500208698) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8781695141208057757862) (lf 1103509466550960216) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 7969885233938512265236) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 94560953008139) (lf 828753601639006240) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 954868679756480540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810629) (lf 1035947767908483144) (lf 1810629) (lf 1810629)) (node (lf 2023635) (lf 6494001586253917896712) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 1044936279760633894) (lf 10134659219)) (node (lf 1466419) (lf 864785691287486508) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438565960) (lf 9150621013826612281444) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 1026926274868150283) (lf 8560262135479863541828) (lf 120409073901723)) (node (lf 855786745484361882) (lf 100061330079798) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772442787) (lf 1103500666699710496) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 6272586620770541846548) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 1035947767908483083) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 8412697184591615311930) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 8559919828922833928200) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539291) (lf 8560009908611962896406) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 9060401180) (lf 8560181050895361425440) (lf 1630343)) (node (lf 103915728511147) (lf 116554004594716) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107586627) (lf 1053958868151484500) (lf 6107586627) (lf 6107586627)) (node (lf 2040055) (lf 7010555456314998652936) (lf 2040055) (lf 2040055))) (node (node (lf 10182981046450943836164) (lf 100064618610742) (lf 8781623047872106397734) (lf 10182981046450943836164)) (node (lf 169328146415636) (lf 954857684774584364) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245066955) (lf 1103489669972656136) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 7305604284502109274124) (lf 3326223) (lf 3326223))) (node (node (lf 10478164980977407000588) (lf 9060483144) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405487) (lf 1026920777310191670) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108474425509) (lf 101166210834470) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309887) (lf 6125057704176870785044) (lf 3309887) (lf 3309887))) (node (node (lf 1368103) (lf 136347495694347) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 105559559307328) (lf 15369674949) (lf 15369674949)) (node (lf 109412288176132714901618730) (lf 5903633718300100444168) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539301) (lf 8560081966206000955414) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 6493992588950267789338) (lf 1106053)) (node (lf 7046750217) (lf 94563771711516) (lf 7046750217) (lf 7046750217)) (node (lf 48933166964805) (lf 8486484164185122619456) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958123) (lf 7010456377123196321800) (lf 1958123) (lf 1958123))) (node (node (lf 9887652997286160605194) (lf 136348502523932) (lf 8560081973902582349860) (lf 9887652997286160605194)) (node (lf 4228243499) (lf 128649974775836) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1053962166686400598) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 8781505937789120135176) (lf 1007725) (lf 1007725))) (node (node (lf 14563942551) (lf 102260353220619) (lf 7969885249331675054128) (lf 14563942551)) (node (lf 9076653869361651925142) (lf 1053936877919010860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 1103472078591655956) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473693) (lf 828753600296828940) (lf 3473693) (lf 3473693))) (node (node (lf 12819095703) (lf 1035944469373550603) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421881) (lf 8043645209526441345082) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214782563297027211302) (lf 1103500668712976446) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375433) (lf 7969786154746709934100) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1089541) (lf 3441021) (lf 1071957876719599642) (lf 1089541)) (node (lf 96218878664867) (lf 1053942375476805660) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175328513094792527882) (lf 1026937269984591944) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1007715) (lf 8560009900915381501960) (lf 1007715) (lf 1007715))) (node (node (lf 1140957193) (lf 981879286095626284) (lf 828759099599880230) (lf 1140957193)) (node (lf 1450033) (lf 8486322023603420708908) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 8486529214475047567450) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 8781623031379431981064) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320429716) (lf 1116994971498381370) (lf 999917876880851032) (lf 972878685320429716)) (node (lf 105016045559979) (lf 8633913996089433210934) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913024067) (lf 1103500666028621846) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 8560145011103226118156) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 126450683002891) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 954865382027067450) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 5682227753418909384712) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 8560262109091584475156) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 100064886702108) (lf 7969741125347505913888) (lf 13221601413)) (node (lf 24741897609229) (lf 1026926274868150300) (lf 24741897609229) (lf 24741897609229)) (node (lf 120959836651660) (lf 126450683084872) (lf 120959836651660) (lf 120959836651660)) (node (lf 1728691) (lf 7305658325498614562824) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 100064618414134) (lf 8781505954281794551846) (lf 10403111059)) (node (lf 417811) (lf 8412580083304722071596) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 1103458883646619656) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 8191020978444014092300) (lf 3260681) (lf 3260681))) (node (node (lf 981886983952621706) (lf 1035933476740448320) (lf 8191327255104513048646) (lf 981886983952621706)) (node (lf 105565801365676) (lf 1035927976699035702) (lf 105565801365676) (lf 105565801365676)) (node (lf 59930162520133) (lf 1103475378200330276) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408183) (lf 7231817312605183361044) (lf 3408183) (lf 3408183))) (node (node (lf 6778363941) (lf 1117012562409111563) (lf 6778363941) (lf 6778363941)) (node (lf 1613893) (lf 1035930175722487866) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 5903624711100845686792) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 828752501456273430) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205138888510980100) (lf 119856096296988) (lf 828753601907441700) (lf 9740205138888510980100)) (node (lf 103915460059277) (lf 1035944469373550620) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916691) (lf 8486484175180238897236) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 7969786148149640167432) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 1026920779927552054) (lf 1044936280029069354) (lf 1237015)) (node (lf 30239992635415) (lf 8486457131592242069548) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867210) (lf 972852294557827080) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277077) (lf 828750301761896460) (lf 3277077) (lf 3277077))) (node (node (lf 2214846487) (lf 125353654517832) (lf 2214846487) (lf 2214846487)) (node (lf 12953575607) (lf 981884780768084022) (lf 12953575607) (lf 12953575607)) (node (lf 1099005867797004452) (lf 972868787232243750) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408193) (lf 828753600833699860) (lf 3408193) (lf 3408193))) (node (node (lf 6912598055) (lf 1035953267949748324) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276495052932) (lf 1116998268757803072) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 129207851638955) (lf 6493929528659879837704) (lf 129207851638955) (lf 129207851638955)) (node (lf 3457383) (lf 7305793441184017317910) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 8560027925209495666714) (lf 1597573)) (node (lf 7046832137) (lf 1035922479140667420) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964745) (lf 1035933474257371200) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943847) (lf 8559982879317617229832) (lf 16040943847) (lf 16040943847))) (node (node (lf 253969) (lf 819749693805658123) (lf 909828290805055524) (lf 253969)) (node (lf 7449600047) (lf 1117018059967332380) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 128649974775894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 8191237149027105013768) (lf 2007261) (lf 2007261))) (node (node (lf 10805747849) (lf 102261024309255) (lf 972881985465417790) (lf 10805747849)) (node (lf 12953526455) (lf 9150611975841031946284) (lf 12953526455) (lf 12953526455)) (node (lf 12913148743045081579550) (lf 1103486372243030036) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211553) (lf 7969741114352389636108) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 1117009264881107028) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 8633941019886220738618) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777063) (lf 1103500669115629636) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 891813891221798932) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 8560262112390119358490) (lf 4630585349)) (node (lf 129204227498147) (lf 954865381221548060) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772377291) (lf 119852807929928) (lf 15772377291) (lf 15772377291)) (node (lf 811059) (lf 6493992579054663139336) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 1026915279751708683) (lf 7969786164642314584102) (lf 3288473609)) (node (lf 4362477613) (lf 7822257251347178405932) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882133) (lf 9150621008329054142554) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 5682263784414951669772) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 954868679756480523) (lf 1071984267011932264) (lf 1269787)) (node (lf 105015911276715) (lf 864791189785149494) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 1103469879971020826) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 8560181039900245147660) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 136347495612427) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 9150539925943575281722) (lf 5570617411) (lf 5570617411)) (node (lf 66527500755017) (lf 6272523563778688778248) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 6051225692985136201750) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 105557411463179) (lf 8560081971703559094304) (lf 1105927)) (node (lf 59926672416805) (lf 116553870278684) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 1053967664244621384) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 8560036922513145774088) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 954863185889493046) (lf 8560172046994641551398) (lf 14161240211)) (node (lf 12282388643) (lf 954857684640268332) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961290) (lf 1103469878763061256) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 7231799293808627335180) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 1116998268757737483) (lf 8560289168072744091736) (lf 18143888236557)) (node (lf 35738356211759) (lf 8043735279319965663286) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731139018789) (lf 1103489671851704356) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 6125039689778361270292) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 125353654517856) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734143692805) (lf 8634103149472806371386) (lf 46734143692805) (lf 46734143692805)) (node (lf 59930565173291) (lf 7231790284410349322248) (lf 59930565173291) (lf 59930565173291)) (node (lf 3490145) (lf 7231871356900223533078) (lf 3490145) (lf 3490145)))) (node (node (node (lf 221195) (lf 9328918556) (lf 8560036937906308562980) (lf 221195)) (node (lf 103915460010125) (lf 6443155484) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1035944469373648980) (lf 1744981) (lf 1744981)) (node (lf 206716307161192) (lf 882806691161735176) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256777044239291965446) (lf 1053942377691824182) (lf 882806693846089776) (lf 10256777044239291965446)) (node (lf 11437512784544503578646) (lf 94564443144236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 1103463281961631756) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 7969714092754625363980) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 136348502523976) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 1035927976699232310) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273482311) (lf 1103490771766001706) (lf 57731273482311) (lf 57731273482311)) (node (lf 3547567) (lf 7453232284685629177876) (lf 3547567) (lf 3547567))) (node (node (lf 127005338427555) (lf 1117018059967332363) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630151028807) (lf 8412670166292385923136) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207784521898) (lf 7305586267904576503816) (lf 129207784521898) (lf 129207784521898)) (node (lf 3441003) (lf 8560262110191096102934) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p39895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e035810a813b021404e457b8cba15ea2bcc65d0af1128632f84a0893b197c24e44998cbe126224fc65f093d1a2e32d868a8d1b196c346517d810e45f20aac08702a9054e043815282b3021c0ac441380de104a8e9c67123a54b061e5919ea2df01b48b752bf856602d295ec25103c54aee03f80c702ba051295cc54d00694ade13492b58e9e1d064078740a4f30d5414046fd8e66207437e817f00ca0be493c42c5871e0b1220ac06f08291cd630b86b48e171cd4385476f8fa61dba3d4c7730f511c164168704a567031407d52b1810e065405a529583b246128c4c10501c11bae044918889b3137426c918a80f3012c03c40a98dd602a2920c0b924814a2e032928aa47f48fc04a46f790121bda374c06101520184374881d0dfa4a5407d52af871e069a956c2f90d814aae3c586d0a55301b42d2841288730ef421c52a78f1a1e8641787a0a453022415080b48f1f02a491480fc8dcb02a437286e9105a2074368878f00ee001c20252a580da0a8c05a52a380720252950c58d0c251bb605486ed253f1f4c4058612a53b18148c546ef8dde02a294dc06101f94a662e681e88873179421c529786b6069a94ac2f304054a4e37280a8a5230cac2f284db17a1204e41a88130c854a3e16583aea51b018401f842700ed1db6404876ca517032c0be808106560be40a29279251348ac38446bb802a02a435d86b88e6f1f4c39b47a581121e923c2c81d0f094a1e0f281e9250b06f414247958ee61e5291fd23f01514a0e02a928184ea49fe0de81e28dcf1b9c054527d85960a12913c1bb244d49ee36a86dea4f3032c07d4231865608c293bc50108d61454270521580da485293ac081046149ce15f83948ebf20d43af473590121cd2207c06f0786103a371c7370fa61b8a938c27b0599490e042827b248549be4118778a4db0a8c101526b8cfe49a634e8821106a20ca933c74f0e5b203c3965265821a0eb2365c6cb0f6948561519214a4c746d429447c7906a1f1a8f8c6670cfe0bf410a83908ebb47c43ae4823904a208a930c6ed01511ebe41a87aea4bf0b4c17646cf87221b3c3ae525d85a60baa92dc53124b316e48c246f38de620bc369525785a60cbc3ae883f103e19fa925c2d3249549560cd80b4a4a706dc2c681fca4a31c8436ac81d0da9493e0ae81a6a49b018c05492290201492e17591e3065d492641f875ca48f0bac922d1ff0cfd1b7641786dca317190c34e918b1021486e2b2864324361f92921c05501391cc64178730a48305d40af80a9012648fe372882d0db548f6042804b013948ee50f81db153548e637480a8a46f20743c747298e521f4c3c95235877a12bc206523381961b02918c04f232148be04580b4a45b48a405446c18d8202a2915c81d0df948a637e881d0dd11b0636086ea8e8f02a437682c50d8b1b143a346f9905a1be290cc0a924321b42913c2af244b01b418382028dff202438546c18d821bfc07d522382fa03ea383c82f0e0d1e960de824e8f1720b43c546bb905e1b9a005c1470e0e1c2c35d86c10dce1e94054800b0869488638e81a882af021c0ab47278dfe2024393521f8df220b4368521d905e1bca90dc83f102107b604481ec8887022c22147fd906a1ff20f6c2ab049907960f2801d03d9486641686e4a42f16dc31652158376080a909c01f0066078a908c051232120c6418869c82b7021c0ad475b8c361ac2366c6cd0eb5483e10882fca3c7478c3ae520d838a071c32c520b8cde482626992078cb60c9434646cb8d9620a2902c65f0d49480e33185bf0cf948060a1816aa3ff20843a5c8350e951b2641186c90ef20e428fec2b7072147ee3348401096547e633991f78cb60c8c34651e98d3a14ac8f48832a3eb19cc32d83210d19474e32d91d2a3e7070401a46cf8d9e1dd28f8c6cf0eea0e4a8f7c7750eab20fc3aa51ed8a4e47ae3d791e9906a1f628f3c1a3072547962618b008e9b1d341c986c90ef1478e41f8748a3c30bb48d0c69d23421d328efc50f0d49477616891db83f20bf240ac8150c85476638a87b1904a1ec23e2c7c5107e1c428ebc66f0d61475641f87c4a3a7174434451d189c2473e32187c9104a20528e6c4b323971eb43dcc83f0f7147261a4834b05c6092a8e3d1c10cb1471638a91c3904a1d32164c2c90169470601780310aa146fe0e582ad049546f61558248a3770aa412551b98cfa46de29391b5904620943ed45758cba15d28d9c4bd2363119c24451af837a09cc12451ad86e60d228d5c08b0796110a8d4c35306991da64168768a34f0d5435251a58f22168640486fe8b3316642d08658a3471a743f491a1904a20da0e0c1bf038219628cfc06f081d467606a847ca337063c291468f8ce21a3a8cccb0706a62f2a8cbc0af0359465632d866f0d19464e05981ac882301bc1e18410a32301a403c518f8d3a0e4441988350eed463634e87c5231720fc4185189855a09328c3c1c30491461633f8565230720843f3c8350fcd4606133869d0e82203c41c517f8a0213828bec0df02a945ee2e584cd0d0545e63338680a2ef11d423b8034a2eb1a048b9c63505d545c634a82d906b60cb28b7c1c30552082a8b6c5010d26145423584dea2d745ac26184c517dd45ae5f584cd181145a68b48b4f099a2db28b4c4c3098a2d4a8b3cc11184613045fb516583f208828b1c4010855) (ReplayFast.packedGroup 6 0x280c46186170d5e1ac4289835906621d9438c87cd268e138c4aa89cf234e10fc32385f8a6cf4d44495888b0bd61a6c03f80810cba4d3446191a712aa0b4c9a3833326c74924388534d8bd61a6c4db807f010602043028a030a82185c2fc86af269a1ac29a8c5eb136e4d444fa865d0d4a0d4c46186051406150430b85fb066e1ac29a8c5eb0c06181c50188c30c2e0d4c12086a50c8e17ea9a7c2410bf54d362898359087e0cc44e787650f9a138a2f5d34f269a280c34889b70106020434e88310e361d9c3fd85eb0c121ac49b5935112a94d369b3936312aa4dbc49593750d4a197c32d8997141213249a687150e36208c9bbc69d0c5e1a029bac07d01024d441a9871711861d040ea8268a6e715042bb536f8d2a01fc040936ea6e31a549b7c83105a64924199536da4d219f29b5c07f01020d64198837312554da61208346a6cf222c9b18955268e1c6c28789cf0d261a729b1c9b726c624ac9b2c37326bd4d8e34a89b700fe020496d833126c30d649afc6170d614d761698332a6b706f41255359810602049a1535790461ffa9aad2690d014d4e0cf83aea68f01fc03e934a936f26dc3378a09098619dc47d934712aa45e4410871326a34d349a7c50911154d3603f807d11164d2e0d1816ca68f26dc3378a09098619dc330864500fe4d1c4e79349a4ee4d143e4534791f626dc9a3892b06a21a9427f850d1116265c233868110421ebc075848aa68f01fc04082d906661d849a2c8230d014d0e29985eca68311a4272533f810a02d299ec01b03c54cee0ba80cb09b6002a99cc50f09f94cde2c887ab8fee1eaa979c1a725e6024299ac32b06d54cce02c81e8a663063c05a532f8082018c05c932b104a4cb637c86da9fdf3fbc2108feaa6570594048436785220e3c1b353298cba07a2993c5470bf14c9605d804310714c8e01f841b080e4c869558076a21b444488b84252219444620d841f22214c7e0c880d702a54c76278917ca637060c17c80faa63333cc35252b98a9e4ae298bc4d70a454c5631486ae879f0f3c1e68658a6274b4419643a7874e1a92988c6ff0dc2024a987c51503514c36035819701694c2e1d186a4a61315042ba53078c2e17f2982c501102d4c0e0cd838aa60309f4352437186e202d297fc2a524a94bf60cd92bea5f70edc20252f9819e042a97bc19700d64afa97ac1a901264bce36e871ea5e30f241fb52ef8a8217fa976c6f50dbd48fe36a86f5245648fc03b52eb85a60cb2974c2f307154b9e288849aa5cb1c740d392e385d61d2c970c77707214b7e07e85a10d7d4b7613f86a4a5b7492441852d985e60c9a96bc65b0d494b5607e86f90de14b4e2578100a4431f8491052d18ece190a967c48701dd4b3607e9289028d4b2e0cd8522a5474a8c1c552c98dee1afa963c02503c54b1628886a4a5671b1c3a452a385661aba94dc57307ed4a4e3df8810a4af114c3525253819605d436f86db0dc248ac382872301f605140d382f306520e341c5524b87860fda91fc0ef097a03f291ac69d0efa0e4a1e4c3c9078e19628bfd21f2445459e3aa8748907f20cc3ef8526907b1b4c36e80928ed71cc43b543138626194418d47298e52101a374c06d0dd120ee23186128017020c005483980fa48fa41bc66724ad08c604082308873020c21c483580ce494a417c45b246920b68b59166904b05dc959407980d201e240ec06f0169206e0bb929a902b01f4951480f8d2a492a406c05903c501de03080768bdf1a442f745eb8d2217aa2f6c6910bd917a634885e88bcf1a442f344e78d26139a271c69309c5137e34984de828b01fc0a2409580fa025204cc07d013108ce0408232828f01fc0a3414980fe0522204c0670811101e0338406812301f40484437810610da202c06708091036033840c8817019c20541fd80ca07f2080c063020103f603180fc81ff018c07f40fb80c603ea21ac0830869024e03e8092812f01f404b4235810208d2196c6950659139634984e489c31a4c270480b8d2645fa199c69506650cc634a8330865f1a541974809904a20523fac8250fe91ef641287bc8eb320943ac47e9904a1fa2402c83510351cf641a873c8e2720d438946bd903a1af237ac81d0de91f8641692928d6f20b435b479f905a20123bfc82d0f3d1df63bf877c8ecf1dfc3b347538efe1d4a3a2c77f0e891cbe3bf872e8e371dfc38d47df8fc21f7a3e6c7e10f991efe3f087be8f6b1f843da479d8fc21e7238cc7e10e31200640788008fef203c3fb479b901e1e6a3f5c80f0fd51b1e41f86c68ff720fc3fd47f1907e1fc23b9c77310191f563b987d48f871dcc3e147898ee61e223e9c7d3101511c640484708e47202439146b9905e1ae23c1c82f0f051a7641e869c906720ec34e481b90661a7240cc8390d39205e41b869c8c87206c32148119032190a3d5c8170c851b1e408864288e31eac23840158d8e0052361c6c300291afe35f80148d7b1af400a46b98d72005235bc6b700294b0e195817f052e0d9a911c0cb00c6488a95dc175257549b6036926ca4ef1a4c93b51bf811246fa8ddc089237546f604491bc8d1f196c34751af811246ba2bbc65d0aed080e0368202841701b4105420780da081a102c06d040908260368208849f0224127424981120922125c08904950936044824ca30f02248c346898cb61a2224dc65f0935)) (q (ReplayFast.packedGroup 6 0x511c00c802b1a020ea40958fd31c223b9c80b9329210d3846056802b0406022404390212052084c708545b841e0834731545984ae094c7955087874a1a927e9c39f075202b4015820304a2021400c81e3210e51647e9832b03aa410aa2cc69511e6508c28481d5289f468492e4fd384a2006401581e3011207547e954338cba1a92680d4471a0134fe7e98d3f10ad423e410874b24b9390e77381e3202d340668080850112021c1d194331c86513c773c085010e095c1298ee69c870e5c1d190870286390c8478ef4a8670e5c1d1908704a2006401581e3202e050c69f8e43211f0cac7aa508784a2006401581e3015a080c042808910ae075480b8fd30656410e7858255211d390e12880190056078c1d18397015a080ca138125289a390c4754f618a6615927a7c2291deb02247a78ef502be05847b04ef59e9e02140448ec702ba3bd269fc08501123c140af90429a03022c00c80890056021c35286490c8e509499484fd0bfe421c6808d3f13a5421e00c802b265202244498d3f83aa08a46ab4d01810a021c0a18d011a26059469f5079a866224a721c08903aa405c7e9832b20f2390c109908e9fa7421c7e982f920e5515e234848aa89b022c043850d2899512ea238937120a512c44d814313b2515c27f850d13e2268c16c80eb05da1d443da93ad1381515e49b94472896226c0a189d9120a0b64045808709fa270423989a30a1603ac17687510f6a4eb44f854558916514e17694518ea61edaa27cee504ba40a280bc0850112021c770901504aa405aa26c47309f9512ea25927d03aa203aa25d27d120a02b401580872896080c0ea8fbea8970944a20c0190056078a93ec8cf202749f4a204fbfa0260be47df544985f237b41078fbe9e8f510c17c8f471f7a059476e5447815600a408554458a261382a21c085010e40047a681651dc54b6e34a92db066551061aa80850032022401591a7287f4ca4143543d90021d8a801c8190fd6158a7a7c0850112021c772900302ca3d3aa1dc2872873006401581e8a86f17ac2f45435a85219fa93ec6a3010a022493e54338286274aa18c695100950b60458089260d503e34a940e9eab02140438ef99df23d52a0cc66728593be6a0c8f6702c23be2a17c75f0ead3d567aa9006a85b0bfca15c68128531b3441554278052006407a5423811602243028607284623faa12c0290032197c07a527b807201dc93d8814a8474bbc47b54218d96122a9a8d351102d507e9c98488a83b078c2bd541b8cfa20843f388050c6e159280ccf0902be40627aacf5502ca3baaa0cc15d02be3b3277fc1611dfd505e15481c30409487e946921f01f550561519404a82718c431e84b2a8231d2c402826305e1503e302822910625036924832ca81707240e58658a81345b426185150f8e1f64294540781020a34930540583760812a01c06503621adaa00c3a905994ffe22e83bd0b1a10329fec58d08154fee065878ea7f3020c22d87e0a7ef02ec0608db8a7eb064c1a18152a7e7063405a53f1854209b49f7c1bd04914fb61ee914ea7d7460c33f53e98a6615a29f3d3d3016a021c1a653e5a4d245e2990d32108094f8e14782931f094f8626d84348dc7095404886e324e94f7e2f28436a7bb05f40658144a7b70a941c553d9854a0b329ebc7df10654f5685f90ef017e11743c752cf808e4b3a9e9c08927a30aac05a53cf8bf646aa9e6c4451da54f2e15782028de7109424386f300ed4f2606280cb1d7d1bce37980ee8f1f018c3c753c7818a0584944c17d028a4a2407e53c580ba15cc0f453c380ba00d29e0c5490cf219629dfc28d0366094c11953bd88c2160420353bb8322035c085522d82ee48b407f53b983260d0c155838aa76f0d0c8de53b58a0e149c3ec87db0f5e208c247848b083218cc33e53b3a3861de29d8c36d05ba0d1a9d7c5310ac94eb623384bb09154eae33985d30d154ea60688152a74f1c4c3ec53a588e612629d1c52f0bf14e861e58414a73f1c6c0b7539d8fd21ffa9cdc6890c9a15da9ccc7b7272f0b449cac75305d54e4e3da8832a7231404294538f8a1a11cc24d538d8c064d629c5c473093d4e2623983ef093d4e1e40c88010bd91cee3fd873aa70b0fbc2bc53838ec2470c92f5381848246a29bfc51309f14df625f936b09154dee2a085f8a6f3143c21f84f6a6eb1f64293536f8a8a00d29b5c7b526cf20a434053518f62122a9a6c6050bd94d1e4108680a68315142a18034a41f14249a349e388e613da198c33113c5282616380b494070d4c35249f58a064d024dbc61d0169265e937839292ab1d043b1492b81d605ba47dc74504d1230e19c86a4911712fc34045eb90022062198c5eb0d360cc44cb87650f9a222c03e871900fe05b40cf934712aa1d843ac91c3140627d43518697136e0d641b98377125623ec9a682d911860b2c1d98325141220dc1758667241d265e44585eb0d36265c4aa93470e321dec38891d5034626dc4e7c359072526de19885eb0d3626dc03f80830d66144c4e74997866217ac34d89b700fe020c9b586b30a26265c38891d5139f138c28789ce932f1a6c03f807d02de03ac288899694070cc42f5869b136e01fc04186031406143c2888617139e222c4cb86b126821f3c38d8767268e4dac4aa43318bd61a6c4db807f01060204445935112564d9c4fa86030c0e) (q (ReplayFast.packedGroup 6 0x41ce3e2816ca06f0d4435250338c3640ae33a86aea053198c33e502387ba405e29985629fcf18cc31a94549f8319dc1bb86b29f7f06349e94f658c7a12142b44f53887e115a773c541047617ea493c5350bcd246630381d7057e09aa479d1291d16106c89848e59ca2431420d90c68e5f1fbc397822091a742c486485e521a12296809808e84b7205c8e182ea811f023c12d893711a6246445248b38a2614aa445c4cd0a124d5212dc08f114a234c4598019005623cc337868b0ba224b42e9892703ce075c0fc9076811f096c16c808f11ca222ca2689d913e2233c0458019011200ac7738a0d25de17f45008629113607ac0a181db202d3b9ea2689d90a02233c3028229289a276496d8143113522be33585352315222e04788e513e2096c45989a31eca141c46782d9011602244c084c711163b9c9778a0d04523d4c3d688af249214d41968a0b06b21d6e33a875a9ea70064015848907ae5072457c22905b21a543d987ad100249243638f53065a19844574ee79302268c467802d003200ac50083f703ce0f747734f538c1208a43028f530bd13d96045808708ca11a499c89d89117233c056808b011200ac31285fd141a08a410180891116173450581f92161222e4c089a3119e00b400c8089005628041fb888a9e4b09747924f538a6a186c5054ee783ae426a721c6710d15239633788e493f70ef435d48e59166239434580ab1377148c4d9c6250d5d23ce05688eb8056080a472c8b3289a19bc34588df8a1e022c042802d0032174c1fb845691430b9c32c425b8d2a2284a1188f304b623aca2688df0a0e20cc3da88e5275a03ac42b488b83ce0f740eb908884b7096c42b45dda7ae14a212dc14311e6140445094230d2a23948c69276811f023c479944711661774047888b289a21fc4e280ad010a022401580870a0a050c16c869520563ba47e0825b0d3a1d9c19782f904064092445c5dd011e21fc4d9898f0c0a142c34a88051042199c44589ac93671774047887f0d2a022c044898f13d6142c97789df134f181c428c69d0ea621424c5c81106c71ed424442638f6a2042047c5dd011e215c1b1826290a3076c92e4363a89a21dc280869506c6201441086670d021334433436381160224302860711264bbc44342639166215c3338695010a0224436850709921a04410874b100a497413182591e49023e2ee86950a122144047942311be20c4a2691d511d6050c93b88e4811f214428485dd0d2a22cca23808f0c0e2014410836322f2130c4c34363a88e22cc2ee88510a121a540478607100a208434e876705b251341b1832f028645e426189a686c70d64a2694471166177442883630156022c04485230d6619342ff43638a121a5404786071062475416c866706c651344c589d320f249dc4dd498b8d2a181c41887fb05b202ac1148533281e17a41ac860906cb148c35a43638d2a181c418808b010e2674114853325b61b1c0a184652672262a047c6670a121a54045808500f6022404389fb106620143ef88210d02130c04789bb25de26ca047c2d90a1208a4a07902b1fce3c94879836506c6023c0af93fb08b614aa4fdc08b010a022430289fb25de267428883ef08ad21462ee88b310a127eea1689fa923b185431648518a12132442887b508fe1a540428029003203ac07a848b0c661a047659411104122de30488af86b21ac2428c695105220cc8bc94228bbb22cc450891d115e214428582d90cce1a542ee88bc8bbf3d947a9815f1d951776045808909921a044108805116e204c29785ff119617742ef90f2916f022c043846508d24ce445b491d916602b4015944d116e080c42888a1011602240438143205640cc81281f9118a186c81b85e50bfa232a459d447064a512c48e8e432026228416c80ad003200ac0438203205221444599073072e0e940f18ee701c60494a1382ed289a1d2445b924902860cbc7df944920460864707507385b222f43339205115e132483948b385b2199c4598511115d22ce4289073097e22ca839c0eb20870bb43a9882b0d0140a6056802b0406404c450839d074650044288ee7284a4b14a13501f8c121ac280dc08500320224015901583d20a1a773cef51eaa0cac7734fd3810a02241424eeb8aca3b8e3f5874e9c87247480988a49a030b44176491d864a512c68088d31233390c333808b0112217449185091232208440286930d222474499944d25de244c49384c90b8e075ca0d4919a2f2130c48c4e4381160224302860712664bbc4934e1188ba1bb269fc7d324c13406a238d010056094400c81e303aa02b4015820304a2006404490731a7e38448414d3f810e022480a80ad0056080c1ce94011a7d384610991911c7934066809447064a512c056802b040609440458085003202241148e11073a500472192ef0bfa079c31386151dc60cac77585c10b8e27da775cf3704ae429a771c251005600640f380ad040602140438ee311ee171c0eb901e9dc73b7412b8fbf20353b7676e8ee305f23baa721c8ff1126390c7738511284d3d1e9cf869c9dcf02140438f471ea938461148d01015a00ac1018251011600640448e111fa63b9c80b81e7101a4bbc47f8893288607e450285cd0c3618b27e9c229285a390e28790789c230944042801900560e7c708832b28b2078c8214e1184a200640158e429a03) (ReplayFast.packedGroup 6 0x3d8c7648f9b1ea200e414e9240918f02bc036806b00be008c7ba8f491efe3b1405f93e308b200e4463825106aa20e40a981ad02fa05dc80048c780da3e147bf80b1004a09242fe8f7304aa17944634f95815e01b4035805f06a60d440d68f871ebe3dd47a48f7f1d8a02f40bb93e30106116401c8839248209547a6833d1ee53e1e7c382131f353e1e7c382131f293e1e2c6829d08c202c401283bd000a175c2f2824b04263e1a7c4c0b100de01b401290f51f3e34747bb841b08423e747d18445089e18947d086a51f4a11641de829d0b1a00142eb85e51f12093c1a9824aa1eb537c09180b1015e01bc036802529c653946c790cb2256106c31291252276111422786a508c20a742c69133077a06b400283510bae179412790f4a9cb0684a6354e3a9c610a420f912ea9c744ac2109138a9bf01ac034813b034201bc26a849729be5386a708427083644baa70d1230842449aa6fc06d0c56536c20d90c529bb084c87f529b804e005c94d431b834a0c6aa6dc06f00da431c10b94710c5644baa6cc023002e03d2a6bc49709a9535607794d388fe1352a58c57328cd402e03e803901261b7c36d922b0fc207d407d4efd82ca52c2777ceef2016058477e4eef82ca057477754d18c8218d425954cf8a1e52f2a66c43f0bf1532e13e82cca9930be414d922ca98f133426089bca98b11cc29154c383421352a3ac67528e9530624884d4a97f0ef421a53fb82fa4feaa5ec0af004605521aec46909121eb48ea924909c2057495d81a706ba0cb2a51c06d00d2396c0358e030cee1a9c33a86ab2926528c74954bb904252e63a582eaa96f076492e54b5a966375c6d9815f1ba952cea598db902c2382aa59c16502ba36daa58c09325db4bb407754af853a0a3c74586271cd912d623384b523f552b62838528a8ef01bc03485c308023aaa477c9e111de51daa55c2d103aa181412d4f6786b6068c0758f66a9530b4430288aea94f119c8fd43b386aa0b2c1d95481a902258aa52c5d12905528e17c88f8a94319cc190868aa93f19bc345549d864a4652971c2d125c54c8e1db9322a913076471d548580de01b40348e57136741ec10c90bc83430684a4289b329120c8ca46949b293a02bc29184731306258c260898ca93b009433786890ba6196c05880af004e148c8e9862523be475c1c583350672196499c843f0aa1526ea4d896f097a26a2a4dc4bb098e259aa4cd2b305d552360d0948ca92f08341078e76a92b3b8c175548d8cde1a240368069002e00942e981e9291a396c83e94918c56086485f548d802e009433786890ba607a4a48820f291952460348e4904265242a49c06f00d23adc2c68ea6a91b01b40348e5b002e0094315948ca923005c012862b0ba607a484a548f932a07e446d548d9cee0834a318e48a9171e0c1f05489864a5212477c8ef03f22782a43c6250d1126ce33781a113661a22a42c1a12329520e4da81f911c152060758862a8ff083473c547d86b2475aa3dce23042a389aa3cc217043e4132a39c37306a20ebaa34cf991bb6085c7ba5465a8a2497a8e5c06d00d60e0416e831c928747b424444b5a396122218dc06d00d23944a3490b6834b084c107908c834319bc25c84d303421a2c18d89b28343134c33784b900de01b43438325064604a409784b528e601b403481a112f227844ca89b511f2141c233866d0a4e1f643ed87af0f7a122425984190836397a0d0c06f00da01aca328967135221144c188e11286170c283866b05a241647f290e51f06149c0d281a1018a0ffc3ed878f0eb20d7c17e5465a8ee25bc4b1850728ca149aa3bc06f00da170c20090e4a8cb119c3ec87db0e961ebc3de848923f60f5c46b82d105d6073c0ec857b12e512d6a3a84b503f2235c47788e128ca236aa3ac06f00da51ce30d85b2896b27844ca88f912a6141c16885270fb21f6c3f1874b0f7a1df4175820d072226d4233866d05f212d2a36c06f00da51ae29f85b0863751ac337868b0ba2174ca338027002e0fdc0349473063625e44ca89f307ba39fc107909a8637009c00b83f703f251b418d547380de01a4740820f213951b62c69472863701b4035946d0636235aa39c06f00da01ac03488f308021ab418d88e0a8e301bc0348e8128df084c880546d80da01ac4b3896312de25e44b9866908ce141c0fc853111ae0e0418c890b059e1a544099374a8d719bc345806d00d2394431585d3216e519ca34c21920ed519e00b802503d14a4e334929323f55196283846723f6149c3dc87d6a8c7174c0f4546180da01ac1bb8312a87f1a84a1f436782f20d9aa2fc6530cae0732a2ec2dd28b30d4c1a45455876e105c202544b803e009c016803322ee1272300c5470c0151262d29404a84b417c1099058a84719dc35846e3852602ec91c415b89e2056a008d20d0405001621b860f0fa61e9a001c32b04aa00140a2800300221b8a002c70d0dfe1cdc3708231000a0242a0ec4db02910dae0c3829f06d51b8e14686e2820305f40658100a8370f4c32c53b1852a07f29cfc0db02154b360be80cb02ba4b3269fc0670b1a020c2f281b71a7e08cc39c87730c1d34fe1608d3f0c1d4b6e1fa80590af147464cb8682a31b1ec43bc5129903243ce40085e6a1131fec3a4508786a24ec22aac7490ea61b1c41585550cf9420e282869305b2050c8e8507989c2)))) (q (q (ReplayFast.packedGroup 6 0x15ae30381db05e23b8c2b553b59f12367a406c27910194cce26284bd133d472e15b82132909455e1a981529d433aac20b8ea0a2a3005c04e514780de01a467a8cf1082e33ba899c66f0d1144469228d009f13009c00b8f858cbe19741fb4f518cee472a258d4130b1d10c62819456819b03347a8843122662782218c4311ea212c47c48f8500da01a48888e510c561734736820d28ce3902888c4b1025210c27c4cf85034201a4a6b81291f0f3a2420c8e7e9f0b06840378f850252535ca704f85804e005c7c284970b9a0fda7c2c41b00da04a4759d0c50c565372258cf51019a10c4258841f1f2a44cc4f0914728e912c606681a113da01a4258947513c216fc7c28eb4896344447a880cd034227b403580690b6e3e147598e031f1244cc4f089a90962528c33e85b700de01b441087e71f0e186c2da5133880226a27c4c5111f114446a6c84309f2b108420d806d229e4374315821322213d4606681a113da01bc03680691ea244cc4c684cb29863a9c8719149084e3e548ac5133a2a210c48998f5100de01b409494e1218e18aca375151886244cc037806902523a02899cf51015e01bc7c291570a22531424c4f51819a06844f684312266263426584d5034227b403780691d4e451c7a89158a28f01b40128fa4a26703340d089ed07ae0fbc4ed85c51f0a10ac3cc879b0e96209c33e90f58c6a0bb27c2c0cd03423e144f64fbb90421d2c6804f85898a26a2218c0cd08623eec034806f1f0a37827ddc06f1f6206844f68f518b7e51d44f04431819a01b421884211ea23e0ca3a89e10b1a3e4e7c98fba9ea33d442184f8f84263e3a1dfc07d010636cc2258de285f7163414e9239246e103400983c1077e493417d82f70cfa379e363881e886301a40358dd31bba03342188dd7025e379425389a8886301a4035819f086204d2423c6750b6910c60348de7019a02bc0d088471352148c26a840108e614344f08431093d3e1e1eb852f0ada151c4ed89e70c06158a218c06b00d2374c0bb806d1bb2017c30d844508a237ac6f18db3053a02e470840cd815e01bc036806b00d2017c06681a129ca10c46f08ddd1ba6379c6f2812f1bae05dc26a85230a22135c239849f088a11441f78de31b66020c22c83bd1f0e10d405c862b0c4a1ea46ed93e30ddd3ed603580691ba605dc0368dd900de378402f862b0c4a376c6f593e3018211842c6800d081a003c009878e801b1e4491b85a12472003407e4f8780d201b46ec806f1bc237a4a3a8f7f8b0a3ed45034431a9ca0334037806908623a040948ea688630684a6384309d771d3c39682229d473aec20c8ea288630684066843100da01a487a8e511c823dfc74486251d1616347c385cd28cd43d606681a100da01a40948e5b21ea16dc20c85851d3a51d450393b51f6a0fbc4ca50f5886203340348e4900da396c0d08017004a3ad431281e9292617347c350018a66180c2b24f7f80d2033474281a10832535c73f4431819a068421894c700d23dfc74281231c513dfe09481211c6510c6066806d00d210c47bf86291f3610741089000a0af14fc2bb500180da01a472d81291ca13dfe03680690c5a3dfc72882111d113dfe0d081291efd3ed62df85c513e53dfe0348f7f1f421a9467d841d19e93e8601180170a2203d27bfc3a31efe25727cdd47f1cbd3dfe0368069099a3ad41088e5a886303343158431025201b40348e51041a39b2218c0cd0c5606842188f7f099a131c4cf4f7f80da01a472d820d1ced10c60358069033e04ec2db81a10a223dfc7c483d712ba133434184311f331e74414495d912e068c4ae4f89815e01a424c84730a463acc20b8e9e9eff144432f86a50c4a02c40138017004a40dc1aa8397013a09247bf849908ae194c23985fb08853dfe0d083ef0eb617522f1c07f248103362f180cd02523e22066cf7f0b6e3e6420f80cd0d0620843a58f9b039e0bc27cdc06d1f353e763d08724819b3e6420f841b1efe178c7c481a100da00947ce8a07019a3e847d2cf9b0ae64cca7d0c62522a13e7603680250b9a4ccc7cdcf9b041e52427cdd07d042618ac84a40cd88c218240d08849083e106c03684010b1a161c2c590dd0c56111485f90e7052601b485f80bf00d63f8c6bb805f0242415c0bb922d27aa0b4406692b305d93e660d094c71efe01bc03690e31f2b18ac10991169eff51d42f18f891efe3e54094842900de01b410b90e29f2b0684a63806f025245627bfc5e31f12106c210841f1efe04a48a74f7f883e10842f18f8902523dfc09090709eff107c0d08f890bc604a421084511e8602dc222915d08b2020c03690ed22be01ac7bf805f1f0e10042c694c922c21ab48a34f87940e1a0c41487df111214242934f7f82523ffa2f1c1a100da3dfc7c3841b0842107c7c18fab088a3ecc22c83bd28ea3e547dd829d0b1a001450385db0bc64ed4341899510420fbc3f3856313e53e560368f831f2718a41098f989f231d2c1784f879efe01bc0368f7d0b67085c7d845af8b6619342d74f7f9ea23dfa7c2c62b1f2601b41098f7c9eff01b40378f7d1ec718ac1098f929ea3106c4638f49804e005c32f865d07ee3482463c62b0c4a01b44638f7b04263e42463c62b088a114422786a51f2a231c7a88ed31f6a01f42308f489ea33e5404184591e933e1c057805f00460d540a981ad0426) (q (ReplayFast.packedGroup 6 0x38bc7228041008e37242288e989c8b1b74034806f00d637fc062806d1cae017c4d28dc908a23a642248e451d4a39a41dc8f489c8b005c04e806d00de01a472b8f6304e239141068e72934b05944d24f63802e4a027a4c081036e1ae2759c041134b02e4049491580de01a448a812f1d4d2456a4d806900de038c05780231d6624540aa8e1a922b01a403780e31d663d246e48cf1002e02744378453134a050c50189149e9301a4037806b1bfe0314a5e8e1b02fa4b546f54eb389724e3c4c14deb808205840774de181de377e37a87089a7f02bc01189bb8672054a424c16525e91e5e00b802525ba078a371c041085f02e477e43bf819a01a4037806b1bfe03140368e571d0233c402f83bf1d4e04bc71781770dc626ec2db86870c4a18ac21784d51d5a39cc3cc87970f36144414e80c10e961ee441386a50d06212469f82f30d82118c10694d105d534fe036806f00d2395c0358dff12020be4747839712b926ee034806f1d0226ec69f4dd78aea374e329849e9a7f01bc0348eab00da395c2e59477042a281c73986290b5d26ee03780691d5601ac6ff83bf1d4e01b472b81a10d0a144c10a93151ce523be0f482111c891b8e066806900de3a0407186e313b623bc2e48eaa91df01bc034806b1bfe0efc7538e810b6e1a1c21789ed0f361994413867c8dc701bc034806b1bfe0efc75380af0dc6135428883ef093e193c3298473137615d2371c6870d0a0c8ca3688ee885b19f47cc842c877f129417dc4c1098a06844f640cd80de01a406682fb077e1b8c69f8de100d2374c0948dde9ba7374c0348419025237a26e9c06b00d204bc0948dd31bae12bc7da4d3f8dc60efc066806f00da01ac034805f19d63a047288df91cfe117c7c38185095e0edc312862b295e23cc736858d081a1e546f58dc308a611243528e8322a234fc13b8e649bd701f414780bb0ddd37860948de09bcb0a3c14a8e629bc70bcc07f46e385f601bc03686e31bc6431c0948f7c9bc7378c21386e305f6536c03781291ec63ec26f1c06f077e1b8c89182fb02523e9a6edc53f0ae927564138682918f0a3c92046e388360efc037806d0dc6203675994e08dc70bec1df841b084204a47a488c71f550efe40682fb02520efa2d9c06b00d205ec0c28dee877f01a42d98f8907ae033403583bf095e374c21088c71e950efe06685b31f120f5c1df8421118e1b8a417c0b126164c0416646e3877e117c036806b1f063d2c2228451030a3ecc76c83bd0dc64ffc7c946e3816e020c0368f830162017c012878d246e1e8436e9239086e205414a85d704a2092c7c643bf80d2117c057806d00d6017c0118dd31bb20efc2228451030a378c6d983bd0dc637a42c2882f0f1a1e8421a84d709b605546ea46e380d201b46ec805f0c4a18ac6f58ddb27fe48dc37149c790561a0a2d9c2fb019a144c406806f025211147d685b3089e124427b84d307de0f5c25c8de5138e27542e286831f3210aa6f2c06f09b652f47ac45b382521354034806f1bc201b47be86870b652036406806900de536c7404cf78ea60bc2406c80d00d233dca6c8ddc99ef033422f845100da01ac2108cf71fe6433c79a8185095e02dc6f28213220d379603690cf00d63fcc222913500be18a489f829d001a4ffa67bc80d253618ac18d480d80d20bec037806d092e37747cf8f7708423e8c3158f8e85f70bec4068cf7089e01bc0348de51d0210948914de5883e105c73f4cf7901a0bec03780691d0a44ac227841b2249211633286808d971b2c244480d85f601ac034844f0a22211467b880d026a0c948cb4cf780de01a46f28faf08363ea2422cfa105f52036a4d933313050bee40680cd05f633dc4224eb78cfe47fc1764cf780de01b467b8eb7229633dc20d93b5118e4f8c109806d004a3e9486e53e380de01b40128fa52219452e67b806d229610849ead11b042643b28a5ccf700de01b475bd1171c67084c8714cf780de10a420f8e33135233dc2928fb1024241ba719c41f00de01b403584a51fd6084c7f04cf780de01b44d491470a4a3df40909054908b0bec406806d108a432c1099104908b01bc036841f28e2431a17dc0cd00de01b403482fb1d02394474284a3083a3a240358069135204ec26689bd232e47d4a5242fba2962034066806d00d20bec090884509464f544d491470a4a388a422c06f00d601a4a0942fb80de01b403580691cee3a9c7018e5b08be061425782fb042a3ad217dc84500d201b472d8cf700d6380c0378ea700be16dc31281211d6e524c71989b50182474c17d89bca2c310742118e98a2970334037806d00d601a46f08ddd1ba637646f284af083a37a48a3c9a9099a26f419194a4901b01bc034880d228e37846f2841d0c5637a28a3c80d228e108420f862b1f6d451e0378faf085218ac7d8480d819a451c8a5806f00da01ac012880d0c5618a42d793e30842107c8768fff22c212bc2c689b4a7c701bc03693e3085242a410790e2a7c701bc03690ab041e43928a5c06f00d601a48a581210c5618a49f18ea7282737fc71784a50a4a26a29f1c06d00de16bc035806927aa380c72d9493095e26d29eac069094610744d485251c6d452e03780691d023a1420e862b1d1145269ea91490852452a9eac425084e45628a3c06f0d4a3e248a3862b229e36942128d9aa29f106c210841f229d) (ReplayFast.packedGroup 6 0x3e2411586fb0dba269410782db0c561a946e482791e1d0b6e79994b11e0d08ae2228f8900be084c21080c5015e210c412881b2636068417983fb07fa13540fd84910456148c27e86a505b60e7c79542db8c564c2c6858f3684573d143158f3083eb0efc210841b019a0c6c04a8177017a00ec25c80c500da017c0fa882f088a26ec4798f2121d205944d28efd08b20ef436f86db0dc248ac35e87050efe1f843918843104a0b6c21b8435035208ac280835c91e711147c48177017a00ec062806d0d0e189431586a51a7e23cc78a94d31df923ce03689bb017a00ec4d788f29a7f118422c90ea937701f40418f1c935f02c40368027002e00941488293051a435c79190b51dfa0cdc23f824f26f60fda479c0bd007601b402f86e70dba2694a5882191e0520be036805f21be3c64312862b00fa269487090bb0db6118414987e083eb05dc05e803b018a01b402f84510892437c6b890db0d0e189441786a50106116487090bb122a0a4c81386e702ba23ca0f9c16500fa02f401d805f002e00940f986fb0dba4af404841f382ee02f401d80c5104a206c0fa81f307f60ff435d48f3a43a535246dc98308022652406c47d0cb10e960b2815d1de10c6e1df831b083e106c9da80cd012a038c057806b00d23e5409a844f0d4a0e940d6431b819a0c6c1df84a7012a038c406486986b21aca406c06d00d2005c012949b1352260c2668511137a128419191d307de07a4a419489135d0e862248dc686370334071806b00d20c6c09a439f872e342a18dc06919ea01b472d8095019a465c1cf83a51d261a9417c831f0a22236c075885283e3193c32b831c812b07c418d80950e021f4c1df80691f0e01b4728806f0c4a52bc47984612541025603481f1137601b4728806b1bf20334062931b1cfa33ac05783a11b86025422386a5073606b21d0c4530d4a0e6c8cb4095877e01a40f88e8308b2020c066831b1cfe011c1db8f8700d637e4062806d1ca233ac02f808d012a115c35194af0c5621a47368e15017605f4373431b819a01a403581f11bf203140368e5119d60efc2288dc3008211142278e8308b20ef404a86fb26360c6c73e817d1c2a34fc352409580fa01b40348e510162017c01287a10dba1ae47a48437036239942eb8e41049609441368095017639b218dc1f100d2017c066806d1ca201ac6fc8ceb08a2370c1df84451d0611641de81fb1c52031498d80fd1cfa129c2578e851d0e52348cd84d508e64ce469f91de83f7010403e80c502ee269405c86df0db648ac35e87e103f603ea0f8c3bf00de10840f880b7063653842288f34863707c405f80b7077e106c31590ff08a23ca20f8c3bf083601bc036880d03e218aca58831a83e30efc21081f1088a44d20f8c3bf0842033403690cf0426441c10790a300d63fcc062803b00be020c22c83bd03e21bec98d91210742419c41281771f1e07d491c43a1815e0e840d641f180d63fcc03690cf0162017c35c8f4903e607c487b86c104da05dc0c182cd20ce0e848904843830a12bc07e43bf9086536c1df484390860efc0378f1b1e723e4c719911708524464037806d217a083ca5890929c673e4c79c8843077e01bc0368f631c6610a47ccc21321c93d8e78d94b11ec53e4e09788429f1b09740484f3f830a03ea79cc8431e720efa719c06f00da38ca79ccf1b00de01b4097910d1c6601bc036842504264362797c2791c893c6e1d4919690870efc03788431e364174037806d20aa085c315906e9e370efc421806f00da084c82a4d3588aa1a923dfc66509661efc9b34d0b816202bc19c838a93770334071806b00d204ca48ac0af0046005c8ab809c908702bc037806b0046210c0bb817502f23f1c7fa89bb108605dc035806f02ea3f1c035806f1a6a21a6a6786a490870efc06680bd007602bc0378023122a3c6c7c68d0b0d4a1444287844f02aa3bbc42188691e72109c1ec8f930dbe269479f862b04263cba7c9c03b00de01ac02f82131f1e3ff43158fea9f1f48ac062882503e61af279cc0b1015e01bc0358f391fee40ec4d280c524a61b7c8a0922b2635342e037806b0cba3e2469a8d9b1a1603140b28efd07ba220a7c6c06f08a2114c352865f0cb6366c21284d51b493c6e1df806f019a01b46b98f8d24ae3c6a7c6c06b00de01b47f080c51ae602f401d8165134a3bf436f86e108fe48ac91f87231036438c0d484d5034214548ef8872922b0efc06680bd007602c4057806f00da01ac02f8017004a3e3448a8f930c563e3c7f08f1b217a05944d291cb034e1b7c1c6838f2456078c869882506a64ba27c7c62b00de01aca6d8213041e3d8c7978feb1f1e519c12883550ba64b649974f93877e01bc0368f99084e3e4c8724f999f1a24541df80cd017a00ec037806d00d6017c7cc8fe11e3643940628165134a3bf40d486df0a0e48ac40d8825043a0b441758f9fa8a246ca7ccc3bf1f2701bca6d8213041e085c7c7911904f242aa7c7c6a30d4201bc7228dc921253e361df86a30d4202c4a6d87971ec64c2ca654f63a39601bc7b14915877e033405e803b0e3e1b7403786a10d462454995825129b6372472291cb1ec7521474cc20f2125391600b92c69b9302c498582cc922b01bc0368f1b0426085c797862b1e7d0efe034806f00d637fc0668e81077e24547178177018a03f437d806900de))) (q (ReplayFast.packedGroup 6 0x38ac1fd86ad100e4a8471c46f180de01b4034862b0c5238dc2d78f7e87430a3c14e8e270c5238e21aec3a107ae04bc25c806f00da01a402f83ef06ba18ac31485af0de2029c6708e311c6e38e422c83bd0b0a0a744ca89e1000a141c2ed8797a7ae14b2378c06d00de16bc0348e231cbe39840b2858111110d76020807d09720314036806900be1bc47118e4f1cb205dc05c89a508b20ef44248efd0dbe1b6c370850724561af4382877f0fc21c8c42182d5086a0a341ae46f1811a01a402f80a71c4e38c49fb828f08b20ef416d818529850fee034805f00463d249fa8e2485b7017c0538041011a01f4062806900461b0416d82f90dba3d2471580931c4a4fd4a5940a7808201f406281770172029c4d243a1825e0e7e06280af00da01a402f84511b9636e46de808308b20ef40bb839f1b8203041478d7105b612bc3d08dcd262e10d21cfc44f00d201b42288dbd025e36e47c4806f0c564c2c6e786290b0a16bc4f08953034622221cbc4450015029e36f86dd24560b6c07e80a707f607ea0fac4f302a9002e0f9831b012a04bc06680c5077e01b4034805f03ea20bc005839f074205dc22483971caa39c46e3828f0182059475986dd05b50e5e2248177018a01a402f83b7008e10643cb851303420e5c05380a308c20b6c36e89a51b9e18946e84397889205dc062806d00d2017c40d8dbd1b82335c14780c111b61b04378839705e6342ca59481b82ee01b4034805f02ca02e40fd86f11cbe393c1498db68f2f011c1db806d00d2017c3cb84af07fa37340fd8e5c8f2f05dc062806d00d203f437d86dd134a36f46e08dcd051e117c6b843a1873e01a47168047083201a466f8e3711b60e5c31284491c72118469f94bd1a1613cc40d439f818a01a402f83a1076e106443780a7014a028c23083fd073e03f4380876f1b0a37243cb8e370c4a38e26e4c0691cf2189473d479780da01a43cb8e5f1b6f18947304d8580d23a543128e968f2f02bc0348023071e0be41b381a7065205940ae8153089236da1d0c0c500da01a402f8e551c5a39c4746828f02ee03041c7839f034e05941d0400b877e0c6c0f9882f03ea025409780cd018a01b4034805f00161e5c22c83bd10de39547168e711d1a0a3c0bb80c1255921be062806d00d2017c023886f1c46389c715828f03064c6c17c86c10df64fdc35c8f49036238949418e2090df011c062806d00d2017c0bb886f1cde393c98d82f905361bec36086b91e9202e40d88e631b824a0c71f486f82ee106402380c501c602bc036806900be03044378e5f1ca61a1c1c782911ae20e7c25781a71cba059426a85231b7a114c9c5486f818205dc02f828f1f1e48e23cbc06d00d2017c7188e591d3639d474881770832030414782f91d5e1b0423086251d61002e1df831b03e620bc0fa8095025e033406280b100da01a402f8025001638c472c8e9b1cea05dc1db804701820a3c16d87070dba1ae47a481b11cd6391c3cb93b704923874194815d27b91e5e12882752656372a005c095077e0c6c0f9882f03ea04bc06680c5016202bc034805f08b20ef443786a10d460e5c6c289150016011c6e4838b05e61e5c6fc86fb104a488c7054df980da01a402f87a10d7210dc2eb8df91c6606dc0d98e3a9c6701b40348e4d036238f26fcc0b1004a09dc1254dc9802e0d4c04e400b88b20314057806d00d239547168e711c3205dc060828f02ba002c99d84d70a463a7a6c2c6a308ad35c60bb80c10f1d26ee0f1857890df0efc04a831b03e604bc06680691376115c2878511297a52cc6b881a1095e21ba6b8c4d5063534fe03494b300da017c7118e271c6e382c9fb828f0d0e05f437849bb88a61a944d7c65f11e7196c26a482f91e620bc041806908a6112498c48f3905e020c03e806919ae372c46dc4470d4920be03f807d010202bc0348023105e36dc6df833d02a520be03f808300d224542248e1c90370c2c35742db8df60b6c37346f1818a1f8437894d4873f1c8438e922b0fc20b6e1fe80fc83eb07cc18d8095077e07d4066427d82ca02e4979422ba34a10320fac12f00de01b4034862b045618a42d78ea303ea1a8c8ef94bd08a652cc44485810b1a397a0fac0690c5608ac314806d00de16bc09781f50d4a09f426981a111b612bc075886e84fb01a4115930b1b9202bc034802304a209f41a9832702a60bcca59932f112e172c6e7422b99f6106467741f580d238b420c862b1c6d07ce0f983bf0842106c18d8095025e01b40fa905920a652c4820862b043241320fac1f3077e108420d831b012a04bc0fa822b0c5641aa115c421025e3e24227862b041e412435282791b9107d60f9831b012a0efc0fa812f0426108482f820f296241120fac1f3077e106c18d8095025e084c82d41f3877e108420d80cd0076031402f80bd02ee07cc2278453088e20bc10982db1e5a443c0b28459201507ce05e83bf0842106c066803b06360254058802503ea084c0f98451089208ac31586291b4245348aa86a508b20ef42c6829d000a09f42eb85e5049643e2115c44908a205dc06680c5077e017c8898d85221e1894352808308b20ef488a8915053a40bc36086e70fc2057417c82f70d7206c497241f380be084c210841b04560b6c79681f3041e424216dc177017a031431586291e7645540b28461201508ae10984210076) (q (ReplayFast.packedGroup 6 0x1934352835504e615e47918a3b0eb619dc7818eb1190a2ee45b18c89186e16fc41b4f03977a321c6478c3b16ce171441b4ea398d6130461b4e87898231ba6d6cf2f1e563c7477e931f1b5a3cac78e931f1a4e3cc47878de789aa464409a4a3b97fe300c7818b9283f7348c7978f2b088a3c740458efd1dfe04fc287843b044e07ec322864d0d4a0d5413782731e1e15e47918f1b09aa28ec79686610d6a1d6c33b86251d0e3cb434b8ea3148e2a7c5408a9d15360b4c34084670a6a379a751cf2d0c063a8c53585c527d93a1e9b88a491d0e292a51dca3b01d63e047cb820d1ee107ee7978f2b1e3a022c77e931f03f636b632e86a506aa09cc78785790af619542e98dac83f73cbc7958f1d01163bf498f84f51a4e3c3c7988f1b03f61a84a05824f016200d406e8dad863a3c620fdcf2f0d4a467c26a8d9f1a4a34346d28d751b5a34dc6a78067076e117c0fd4a3b94ae28ec7818a5a9e77135409a4f318cb61a94a058f3104de093c2e88f39855a18b2693c2cb1a4d3cde0d1852d274e05aa68ac0eb03463452798d40b049e1544058865901ba00d2797c1c30552093a796c0eb03463db2693c3551a4d3cae00e801b049e02cc0a94f1989aa3c62791c66f0d653c7606880f49e37131c26484bb18913c661938136906f0d6c41b4f0f831206b2693c289037a07a2691c50f06a60d0c74b4d219a4e347c6908d191a4633640c380430536117c05b88389dff143c77f4f07a87a17ba781c60326e13abe11c814f016926364ed89e710f6263430186911d5d3bfe13b808b1dfa3a5e74b86a49dfb0aac9fa81931de3008c05a4eb18d22180c7584edf89163ace32082ec9d6314cc9c34eaf81d63d1a751cbe7154a3d9c5c74e99a4d21a0a74bc6450d653a4e1938d8e9d0f1a449aa4e7f89864d523cbc1a30f2d39ee2829078800b117400240038522000a73ac199021520de34a883687f703041fd40a78172029a46fd44d11bd39aea3c94249c8f0a5c99a4db78caa36da4d9c6651365254e04289529bd7031c6f54e45a29e452271cc181283938d630190229c67143c7a94e2b88c24ff270ec2a527e5384606592889b6b01049954231852e08c221cc459087120d614c8834838b07146da41f5832a07d24d2c0411349382e30193e89c13141c9d64e05831e06b2412c0631049205605b88149c070d448d6415b832a056a700c195263917ce2f991be9bfb0aa48c3473b9bfa01f404088bb13ba1cec4f4480380fa0204448884f100622126fec8bb03b627726fcc07f01024d726fac2ad016937c632883469bdf076c1344ded81c60bc247dc1bb0405200e9ac81db11f6200a39dc2690e764d626e8c2dd062937361bb94229b970d64a114dc98b7a075c30393ae9b8f0a8c10446e5805e006c0f440018dca000400793209b6f0d241a78353237d36d618282069b0b0ea40d64d3f8376081a699c6550b6110261db84089a174be409e4ce1836e4ec24f0c05901e926ce25f8467096d0e961d28eff201d26a633c853f0b55260e61b80eb14cd056e06f815a92a701a495f48c7837a079a437c47309f121260ca93a8905f1414900481b8a9600d2403c59d08291bc60e191ba8b6726cc1098e98885f153421e85f8877f07540ec8a1c874306ec105439f84820a021cbc2a304090d7602b809c85f70bec4c684c313050bee26484bf13510336168918a812b14c42dc867f10421f9c40986970ac5002e036806b077e025400580cd05f6107c2108fe31ffe18ac1098fec85f701ac034806d1c0637cc20e8e07228e128c17d40cd80d601a40058095077e0d740668397025e37ba1cbc41b074201ac097844f1f9903361ae800b077e03341cb803b083610841cf842f0d4a01ac036805f0a1e52f422784471fbe3fec76f8fc51ff218ac03e8459118e3fa2217c4530743106c1cf86a4872f0334005806b00d20e5c6da8165008201f40368df306ba0efc058805f004a269436d87050efe0e84227850f088e37f4a5e8e01076e10646f68459086e381c0638175248205142eb862b1bca0ca412743a180d201ac66d86a4872f002c1ae806900d6336c92b435d801602541df80cd00da01ac034805f025e0e841eb841b008e10646f98def06ba381c31586251bee3824060828f08c216341cb8915089237b470081751c210e5e034806b00da37cc3158df7051e37bc060835d0d46017c6da845702ca49041cb8ded0b6652f42798e0487430254097806b00d2002c1df80cd016201b402f8025074237cc6f7835d1bfa11442228db51c0201040b28459077a269436d87050efe10d421b84d70bae52f46f680c702ea49040a282950652093c6fa43fb82ca3e321d0c421074201ac210806f00da0fec7f2820f04263f647978fee87f701ac036862b29620fec10782191fb50fee036806b1fa2084c7ea43a180d601b47ef8ffb0c56084c7f4439f80d63e24699439780d201ac0368df300be18ac6fb828f0dce1b747c680911be20944722435d816201ac0348025010201f403f8df51b6a37b413b833d04910c6e288849e85b7140c234848883e71ebc3ec852c814f0104424400b8636033404a83bf03e6002c1cb812f06ba009c00b83f709a60e7c00b802707ee11fc062806d00d20104053842f1c45029e020808d018a01a402f80a71c6211641de83a10de2389c9fb82db030a05f40c18e351c16) (ReplayFast.packedGroup 6 0x45261689148a2f7068c91a51579fd23f628aac4c91fb145462dc90289fb33f9c7ec514f86b21ad28a5d1ff0cf945260e782eaa28f14fc2e68576a25311ec0a884f8a24707649d744ed86e63a5c35984ed222f19447015115811a0a22889c5b90cfd443e3a887530f6a1a7431c848ca21b0e0487fc6770d6543d6759848ca1d74e4c24750e988ce4d427f6cfed198d405616e93c09e3b022c95f405f888e017a6f8cdf10d653456301880491070b741bf834680bf220c1a9805f1a2a064c78e4d1586a634541a3488386a6017c4418f1d869a34563258a029107220c0aa80310885220e28788830cba280a4b7c00b12dd2566504895903be0a024f3c017004a40524edc6910a66180c4ccd1a30ac9264616894ba92b3282401a809b0509220e1a9850f011610cc7cb8e970706280c1b986490c8a13e43578609016a005c78e919712b225344c8888313b5253634885330c0644a2441c8831a2a25324acd197111e26644ac8d1513cd43869b18df8a1b7476470450d98a22111424c847508e6110a86bd25f05da0b4459950d3a3fe1a0a83cd079153942ee0789188a16b14a48da867ca0f3309c7a38ca4a0bb0f1482e505f86aa4b5a82ec4d30931416e26684c5193d414e1ad8de6a077144432f8a02a05f002c4bf4939801624e2813c00b12f939fe3328e7ea0471f1c9ba500f81c60bb2013c0270885402e2618c6a9fff180c9a14fed8976329a0cec3d30885017e02f819d1fd93eee34885350cc6204c7dd4ffd8f6a1fb27f6cffd0d6a0aac7f64ffd855a3fb27fcc44307a60f142ba4ff7839606f42bb4ff5863e0c527f7c35505960c7c1d54fed849e00cc2214feb951e03ac7ec4fe9899212fc64f4fe385a24acc6804fdf862e3f6e0c880d702a93f663408edf90421d2c3d78ede9fab19042454fcda8a2122a7e3d4bb0d053f163a68d009f77208433f4fb5900a205c41091c321ea19fa7d9c53101993ea62e7853f1f513ebe0d181709bb7173c6ed4fada72612327d4c6710b553e9e3ff91c305e13e963a482ea9f23130c2668c30977f3e44410487b81d63e920cec05f0116110c013887b033a28241c28bbe9f4b068c7d0cd0127660e520cec353033a197446d419d847a017c221801f03d206727cbc3851d2d067602f8443004e21ec1a98289089a022c11c80b506a606747df8e96833b3e5c1c2819c9f2f0d4c0cb8e9690f7017c2218031003e03d41a181550322062443d4f958c0614cc2e392949f270e54937867e9e33119c78c4f898c0630727b3d1d50fad3d1e0d194089d63007c0f44d0b864e04ca5e2c6450d492efea2c86510d652ece2338f628d97342c09d45b3a6ba478c92e405f8a1e017c27c84650c92193c3298f670d96143c21d8433234e3cbc11390330d4a1acc357841504de09cc1ac86091e8e3ac45e285790aee0f5c2db85d317663e242d992eb0ec61d7c40087770bde14d463f91e714ed16ce5db8bbb17462efc33484cd080216cc2164f898d222e4c6028c0105a64bac3328f8897671a445d98c7118da0b4c97586631f1314d49684bc58d222ee45e28f8919093d1e5de8c6f19161a5416992eb0cd21d847a388090a62321c783c5d30aed1b2e02f8f070d953e3e33488089f1b06f42bc4f079ece143c27c86530c9e19242328433234e089c81986a50d661abc13983590c123c1a795c0eb1c113c1e78385790aee0f5c2db85d31e563e3425d84bf097a316a7c6c4890f661eb43da8801249220a42f792eb0c6214d433e8be49e573cac244848d1e3603ac53f4f2b8f661eb440092490bde4bac29a8bc69e0f3ac47c68bc51e0e3cac3488bd51f12330a783c691148e3e2454d4bc5978a328c97585351e0d3e363488c0b173630947c4c2d325d614d433492d09f0f0f748d94f7f8fbe14b2365c05f1ece143c36584f883e712ec07581a303e638227b8c0b100691b2e329864f0c9211943654f1981d63d8a365c50f234e089c35286b30d5e09cc1ac861b1ee215e42bb85d307ae16dc7bf8f8701d62a5c5528aa11e321b2c8144f879ec612345f387ad05a650327bfcc0f150a327c6238cad22f649bc8f34f719efe3e1c7c48f2b14922a747b88aa09f132f646648f7119893e1e6528a85179203ac34a82d3065a1d843b391c30f621a74177856109193dfe5cf8c0f184e30ac7b8c69505a619a429893129ecf143c27c864914053d8e332937c9ea7131c25d8c469e931d4c1764f47990229e46018c8f18de479c33284c3268a1de2795c1a301d60e4c8c68e089dff3eec8bc4efd8f6e1d4c6804de7932e45e2693c3f31a4307842bc4837a3860bb20fdd1c31a01017e0fd8eff0a1e022c02f931f1e563bf478e88370cba1a941aa8f0f10f71acc3378de6906f3cac78e8433044e04fc0458efd1a421acc33b86751a4e111426a887b131a3ac441b8cc718aa3d162df8cc2906f3ac45ea8cc716fa20dc60e4d2181163bf4791498d952e331462c8c9f01d60f7425e8fa880bf07ec287822708660d4c352865d00be21ee63e8eb11901017e1a181fb011609442228eaf0cba04fc00b805f00d201b4037887b131a3c740758d209e63018c9164f2d8d224e1a78cc4c7099229b2781c4c70992319a6d6c0eb1a45218e00588629a47123ca2882f09477002c4b144f5834605aa0fdceff09ea04fc287843b044e022c2198d231dfa11140fd8dad0c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ea615f918ea6fb4df4276536798fa372457952958cb60b7433986589f1b3e341254ea38ca216c24f3c46b15dd13b619a9241004e0cd474b910d086613b463d8c891906180c280929489db443481984ed0866199c99a860913ce1814751933ba67614042828a72a67731cc2848a709d471a449aa894d1d4631f2364c6c90cfd27e616e834e931b180c9f59016819b11ac6384027866a490419a802701164cec19a9033221a27e474b93a926ce26346698b8f19822c94298866b0d2611a430380cc931b0cd44fc8e97088600c400f80f5206626347f5c6630cca32a24c6c443078a4d9c9d484d51fd226343408feb230e20843498a212727181c40253758ca20d3a9b3d3a919a233148c38a9ca4df181c9375345866a3a5c9b3436387ba405c1b187eca58f119c64c49f9866a27e4920ce97262527e68869033066a10cc74b92c70cde1abc3048f97129a3e5c34889f901d6490430288310d3a1fec3a985e71a0214d45c2524181d62c042339240a58f0cd474b910d206610cc99a86091f2e25344fc80eb258e4d143028b1e9f2f142c9c94e97866a009c045835326ea3a5c7cb838301694d9e1a883730d6a37c430e936708854cd6013808b266a1ad28d1d1a3202d3e362a28f8ca75b1d4c8b953a98a06141c6595397898e0f7424453938a06141c5445387840616c29bec65b14064dd627f805ea6e31fa43bc536f80ba0fda9a3c2d110264d1a9b3c03304954d662648b7ca6af076c4ed4ad78c0a2b5a999c6450c8e16aa989c9bb0885496e57c8c8719162d9c64781db0cd6496a974ced1095e3b5a95ed453091d468623386c6a2af10042df84c523410cd619a850f1ec64d0c30e808b147602d27b1c14f070a13e4691c64f0d65279e57a8afb15ee180c299911326ae179a276cb69155a2d8c5b285b90c0a14cc0ed866323090cd6287910d206644a421d89e701160cd42768d23150a223c5108aa1146e29ac33682d1097a3d8c55285d31e464c841ac81cf24021d243aa91da9ec70b442df81d51f8d348e8868d2301d6142c8ab8b8f18ce3d8c6564fcd897a119c7e64f63897a4c4a276c50f0cba1a949a18609221a40cc894843b011610cc7b192bd09da174c791833909f2194c2228574a5bb141c51844ed8c0a4b7416892e9154614d433584eca5d30b4430286910cce13b429a8a69150612f49aa8507152913b634884eca5bb28e45168a351452198c26585bf0a6a10048d0d1a10d014b663f8881ea57b1a444268a1f141e284c50b85350cd61004168846725b21b1c51187490ba648040e793209ec7143c9a18609221a40cc2198d231ec61814075850b0d221a7440b88190ea61ec44008d010bce18f429a848b16e212fc5c64d2381d6142c32e86a50ba63c8c8998339097213e432985770aea073c1eb8d229ec703ac28592dd1a021d443a987b510564af42338f63091612f457652bd960e4af457052dd81d6142c55d8aab09963f6296cc66b257a16fc8d0c8270fee163a19ad10d2066279c19a91a114422a745508a370c0e076c29892010e9e1fac2b285bb14d5468628793430c124434219903313f2180c29985e70ffe470c4a685071436076c9008a3093f31a4450e8a9b1466181429a866b05a213b62f387ff1002470c404881909060bb219ac9e7086613b419a80eb0a16143c886808b13f2468433d8f2325ae0ce427c846525b24ba430381db05e2443c1ee8bf4a5b33c8c1ac80eb0a1640cc96c92dd03b64ccc15f92e2a6670bc488783dd16b14b76075850b1572340488783dd15d54b6634b860716422ae4968c5311fc719ac7f152598cc649628d0c0eb0a1646843039157171e340488783dd18cd468696e8b2493f3143c9a1861d25b227e466893331e450cd6285850f26861824886903323423c8c96b8335067213e423292d10d22253456b8c2529522d12968d10d206603ac285894d25a24906348924116362ad43a4853526a70b4433586c6a68b333c5c4853521e743cc68051a18a1625348d053438d6a1abc3278645118613e28d0c69101d6142c9638b1f23422e2299dcf23266b0e0c999c38501694cae2e58c34a63b1df43a28753072a4c7413553218af615dc1f9936ea3fb0d648fe531d82ca0bc2805d00b18f94c6e77182f0a633132c2648a649dfb3bf4704531388ce3f3468052f986464eaa97ac4bf09963102979c673254126464c89178a5d32c948dd8adaa5cb1bc46e852dda2aa2c5a7ead1c30f623f5417752d981d6142c7ec84cb18bd4b561649352a5a31a4428586050d3a1c6c40b91c301d60bc4176863f1e5a089c12b82531256463c09f8359069d4b1e34880eb0a163f642648b7d16264686680860523414afe32b834ea57b132c8bc4e358b8a38d2956c5d125430c8c345529b8cde1aba94ac691129a205c30491c30d5e19bc5b4922d15f54a260ed82eaa503076c3359258a4df19ac2dc926aa2af03ac2859156a1e743cc3a75253a3860bba920cd01156913b61a884eca227198c889523f89924d52916c1db24030b4417551e388ce122a8e5c3d1283533de67b869ca37f073c8a351bb86a24b5a8dac4bf0992326a4ddc033003e26ea8d6c6490d4946369cb869ca3171d4c177518986a20b741b6834893770f4c1e289baa30f132478ec0eb1fb1279e1a9805f09fe3a5c7cb8a030c92191432e84f90d5e0d0c78e844913cd) (ReplayFast.packedGroup 6 0x1aca9a2c65d05c6151432c53438a2a408c8b6523380c648ca759ceb309c1403e2328641201d4cd633284c526a9124632784910d114c760ea82eaa637467c2d8500fa01e127a972c1c103c54a5616e838106914a2616e8381068d4a060ea9200a4df2014929c777072949060d1917502e141e6843836d25c93fae12e82f09f6712cc3de87c89007200c317863b20853e9e8c288210c7e52e27a3c63529292efe029809c8e772efc3414027a48205a4013873b1f4e382c288865f086640cc8868a031e8e32b46608f37164a33446698b8f08d619b434986071f653d1e937907921e6494c7a38feb0d024d5441086930c761d2c9448b0ea4df32cc54b8b17198a33245c086930a0a49ba92dc3590d913d1e92990790c0e2b6c5878a211e8e2c1283cd25320f232e2929c5090a022a3a920c0270e76144432f8a03262548ee0ec82f0a40712e49c751f781c6134c9c751758e2a1c6c8e1869d0c760bb28abcee3275d13d628484f49f43068c15f8fa0a1e7130c2668c46a0bb2a743038a208e7705a401384730a1a13e4813814f011602d430e934282d305a4013873b1f4f144422183d120b91cee0b480270cbe11cc28684f90cde1cea796c3231ba1253633984d323ed2466151862c82d305a448c80271c16197c2888a03262610cc819910d1e6e25343488a9f163e331c6148ccf171218140d18535100a205c796877723860e5412992009f2719e42a586589e6f3cdc65a850515313cde280850915213abe1a683490556092a48cc0271232382e32f8511206d246648c8169004e197c2888eaf0c0614cc8198a031c163e4c2808a191e6e2a327c9ca1b152a3cde0ed92589d5f009c0b4851112321a4432f8a03262628745458a930a0245d274bc4cd18852b5e529850114a924660138511123214cc30181690cbe40cc8868a0315ae382e219894d929a182499a4ad78a0a14245848b77250232c248cc169123125660d18f929233009c32f851114062462493c655068d246621989192626249c34888191002205c411903312b22b5c30485e70c6214d44458c5c95af1a743be86b50d5e0d6433091e722d64d524acccc318aa198c2df867e924f181456b8b0b1626068ca048b00923314142849313195d05a6013865f0a1a40dc0b44837a3861fa41778e970ad11cce8c1867c8bd7038c6804169804e11cc28684f908761ccc0b49129011617ac81788368bd724641f784ed0a1a1a4421989270bd6288c55186050a6a4d1441849278a1a0fbc239849f01c613b427c865f15ba30b4302853526861cec88686090c9a2d2c2f3938505a21ffc0e792528bd714341f78473093e038c24c84b909f204fc2198f370bd5230e33b86588bd713b43488b190c0a17ac461491988e6143427c843b2252022c48c883712de142444b491988e614341f7849f01c610cc48c84ed0a122a8c29a869b2686443430490f31471246628683ef08e6127c34d80e309da10cc58c81d51f4e230e6658535252920de0a783531d5e2562401d355102e18d441b4733804e11cc28684f902d20fbc24f80e3093212e432f87330e77230c35947338c9a19849c28681039e2efa276c53f0b9a15d20b4c02709da1ccc39d869b109605a4219850d08e6288c0ed85331232179c40187fe923314349204169804e13b4399873b1096142458c8c2303b64c743bb927303b6059c0b482f10e9e1d0448c484b953e1424663473b804e496c39d4803a3861fa49be473b804e13b43998433163e1814286869110621fec8199343199e1824493473389da480c34d80270e76200c19484331c161ccc410923b22261a0c2e2903314d11cce299850d08e61f9c3a587fd263a3ffc2f381d303b6077414c884b142649d42e28733202e0f5c1ed849f0d7a038c16b82ec9c1714345338a8120664d0c3328a9b0c1222e629a91568e77480c28488b90e76307245cd2030a12009c276869b065210cc98d88b921b11cee2769203004e11cc286843306521a6c45c849907ae4e3c0718e0b03b61cec57293b1898a2bfa45cc4b90e771cec45c81db263a208434191510b8a40cc62b531d8a1a11cc9d848b98a66143423988b915ca171434188210fce1d2c3fe85650ac63ffc2f381d303ba0f5c1ed8299093e49d4071873305da0b5c35e531b804e13b490190d9097214245898c5503aa142498d85bf2066330a98dc69b0d0620ac15f931c9c174c6c70553b18fce1d2c9bece0b1d2e0bc29a2c7fb252b49042f3520389da009c9018027143a1a448bac8172386208c8ba923b8972436250ec6030c0a2872901d23b15ae480c92dc50d0866496a901c69117e2307440b8823099a480c8198c2495af180c56b523b8a1a10cc91d925b0d22205c41184730a1a13e409f929501c6126c25c935522f2198c819910d17094a5634888330e32205c8e1816f09ea0bc41768b130c7e095c796523b8a1a180c3028ae720664d0c58d86090a6a198c8ab8b00a2eb4d548ba8663206648ea92dc94d248318249a14e9787ae038c24f44eda076009a1e9c50d08e60cd602e805f80b2127a013c3352482009c276833518f2321c74b8a790a0a017c57c81db0c0e31e4349844307a20f4c94a93449d2f009c2768c871d2e2be43039033221a496a9a2d18d16cd13b619a937d26264d149be84ed004e0cd499d8433266a182479183590d2225345ff8af50c0a)) (q (ReplayFast.packedGroup 6 0x3b405e81a724a201daacec66f205d566e286959709f15666253907cab2f02bc011903702a55656285848eab2701bc03690c7095e4332ac8c1cf0e75563e34a958d85a61b1aac5c74b0d2a0b4c363880509fe403aa10d4210cf9562616c835b05f9518618f9460aa3b185c9bd550d859618b29b4c35326d1521615b81cf041a52126e9c53f00de01b4a8e49ed9ba615e24cfd34f0482249a17dc2fb133e12ec4f643fb80820fea723c17f1c8d5386301950ca677180ca704f979f2e4cea80bc603202d254e0cd8952873f0d4c1cf4db5817236d29d2c50d274922be34888ae90770a7c41d46c180c61b02006c0630019561e0bb9550a7f701fc9fd5411809e47ca7f5cfeb04c31a5c130941124a53fae40288170eee470c7f583948c4719d431186b0a9f340cc30d875b0b9a53e2ac2c0eb24bd560e41791c5a38a497a4cbc9970cfd56061d5957f854e4cc2abec37b06f202d29fac35127e955ee0d185090a5155e62fd8dfd0b6955de042808b08ad4b1e043808b09f93a767228e9d258e3ad2abac64f0ca20382ab9c54307da15d2001c0bb00053dc60568f70aae31c1c369556f88d21232aa1c6790b615036aa1940caadb15140ef85769fef3fdc12750ada15a3ad410790eca1130a1c14482c7049d099e11482668bd308a4a9b90890bd14d0e2809342aad70fb423a849eaad30fbc27655678c2a17ea842c08701120d32792d0f11e4a42121e2c08b078955960cd8348aac702b4166534d8a6a08a49a6556185420a9c2fd555f8a82451c30a93f10bf55576114832caab701742ba491d8b9a2472aacc0b30599530e32a81bf2985555e1149180aaab08a42d9533d805e4cf21e2c3c5006954e6a9c8ba909962edaa9cc4c92a71554e0fc8c7e8ee30da4308c6110ee61dc2aa8c0c501f9553e1658288a7bb4f745bb554d8556093aaa1d2f5099a550a3a6c74d05d5552e1578204a7ab4f5475a5549895e4feaaa3d3b324b954ce2a0937b0bfe06f4a995545845209a2963c4191d4d033606692c718f5550e5a68b5309922d6aaa0c6792a561962a92c03b00ed00162f28004834b549472081a520ed54fe0ea953d857e0992a9dc1d5044154e62668ba2aa6f075492e553588ce1814a0f55338bfe1864124552b85be54caa92d52b2a4954ce1708034a217442c74a821321a954c670384af1d5554be1588204aa5b432c850820f1d0954ae10c820d1ca154a67449527a20e084c8675457820e04d218ac65706295036a2b8b68a23f447c5fb8c05098e308a88fd40d099613245f75065a23e44141c79064aa4b42dc0d28e6caa470b9c1e4400180ce0002a90c0d301aa1962a8fc0db063954762e786710b615456a8a90b7042e39b2a8dc3230629546616982d11661545e23d84f8a5c70d6c9715515842a087c7285165a4ce45921b8c6a90cb10dbe1b783709fd33fa461d84c518dd544e1ee91a2a9c7076ca71873f04cd54460ed8b22aa1f421485285e5213d543629985e68aab14cc3488554aa1753ec3ad54dd87021d6aa58d4b110613feea6e826a9fe33fc43438ffaaa130e0c30e86b093cf11a44f340cd88d203329dbc383276e0d1a9f2cc9b098a31527a3c2d11e8e4f92a83c43b00693d1e25c849b01c6478240dcf470ac915262a4881a8aab199c2aa550587d2127a4eac9d50ac9540e26184c915dd538e3f491c305e20bac071863f29c6127a7b0c6031ec14d262619348aa03181c3018b24a9ff205ca7ed1c3250153ee30d903329f34bfc31654f7a3aa202aa7ac75b156d53ce3bf86da93ab1fac4ea455585a21b1c4c58555103e0bac2af867ca68f199c9a350238a0e408a8c1c6070c062be27b0c67d23063d82a78c7b9103d53be33885d10d1553b6a28848ca9d752c43a4549985a25262a74c5231e45539e168866d10111e763ce87eca9cb076c15f8266a55b19c495654e387ae15a2a70c5330bd1537e0ec94d4a3471a448d154dd8e8a1fbaa6dc5070a0230caa6bc4c707ba0b6aa6ad2011dc63d82a69c1db292b52547b054d18d261a4465c54cf8a6a2c6aa65c1f90b21472e8e584429ffb12347fe901684b7076c12d54c98b764eba4e7c513139e3c8a1b1c4c706c5531e8ea87e4a98b0f3c20a54c38aea01740f153498cca4d22a5ec6090a264a6aa5dc2ad06c951f6304947ca43b48743c654b1a3aa1382a57c513034152a61838346a94b00bc019847ca7af0dcc9eb54a38a26149aa4dc2b10405524e16891e0a92306f49f1548d8d6e1e041f154898a261acaa3fc6510d614dae333936aa8f3144c819547787ae15ea9b5d36b05b546de8db8680901711a44055471a6ee1d4c175863b0c6a4d52a37c63b05d5519e1f58578a8af2e0c2638b5aa8a70b4433382fca81b50345fe543d857e0e42a06c4cd17d14bd65b084cb16a53e4633b83269e374bd478d8f91281950960f18576a83b4ff41a35413804a073412180b4a5eb507497a9412a83b31a464184c51869506e2809022a827316c25e8ca0a81b31c42608c3ca04749dc28a9022a8130d241a5808927f94ffe043808906954ff617182e500694fde2a281cca7af0d2c1a480890ca24f5a88bd11726f94fd61b983aca7db1a4c3488cc0a7d71a4c3488c18a6ef20ac9bb53e98886115a9f1c2a104954f762358b6ca7af0dcc8e4834b276f0ab435853b58cca199c5b645f3868e17cc32c537d86e6) (q (ReplayFast.packedGroup 6 0x2572934d269222557e630395ccabef1b744d255f5986a03ac53255f383065542af8c65b0cbe57be61e80eb14d957b601384f6a347180c8d155eb8cce265aaf4ca9901d6320a7f6cfed1911492e32e865f2495579e3d084349253011c49455e5a58e148aaf1c6790639578616995df84520ccaa65c66b2995576e30b95daabbb174caedd5b50c5957667d38dc70c59499e933953aabaf063c0c49116a7eb0dcc79191d706a24fd2ac0c3451c0217ca9fad58127e9575628591e0aba7075c80043d187a213bc22155d181c6497c25c90d290934ce442484f6ab9f0d6419655cd83b6206aae5c61f0b5557260a1880eab8f1744a8555c583b2206aae1c51107de1262ae0c61f253555960ca9564ab7f19d430f85acab7b143c27b505583f241527cdcad9185608a45ce4e4bab7a3e6c72555bdab7a084c1079096ab7b41fc10c90c09bff018403180671bfd56ee10d820d1cbd56e683f82131c9542ee23982dd02a242ea1bac37506ee26dca1155b78cbe143435255b5a5364bfc8eb4ac783b22b1a9b5c4c926d556c602d8498a39b46c423391ccaacf09041a583470caa03740fa85fea00b151cab34ef7ab62401477b55b38c2a4c9a6fac0891be956c60b28ef6a23b44742c290c2862b193c18a55af855a093aad6c66b03f25622367d17106b61b3aad5d5ab2146441c10690ceab5756ac10d8211216d56ae846821520ed56a6abe86b2a01314442504efb8a162012776ceed02c2057477d4eed9dda05948044f599eb23b427a6cf4d1d89244e07589129edb467c00f91909ebb3b547ae815f1ed9569e7ab815f1ed13d667b5815f1eb13d367a6815f1ebd3bde77b815d1dd1569620b848714bd40160b09004ab4705940b09010ab4307640ea8ab4809f013c97248eb91d602d2acfc2131e41567601e8076ab37032c07e5597898a19942e5867d23fe4c720e1c1c30b3e08127dcc62b07613ec67dc84af1f61564ea0591bcaae3111427b55278b3619627e1c1791f85548e01c8076865f0b64197548f832a054a772c08100fe3b92a44c0330062548aa41ca3103f22a529e7c53f0b9e15da9c8c1c30552080a9a6c4630a4d4cb6031806506014b4e21f93389f4f0ac4104481b9f4e18c6318881a9f4f3e9c33f528f81d6142c7ec52758a2a4e4292ac05d03d549468b39200a2ab08040f145dd8a1217723d5c7ab0b1d410e2a385ac86eb06ac1ba83b09fc31d4c92e4f9186aa4a3a7bfd133097220142ee8777139d3df60e782889dbb01c4a8a95269a17136c8124a078b1a160c89749f38312021c05a4097877a1164033808302fa1bbc37387a90e621b7421a92750286025a024c3b900921afa4e6d20d040d26f62d28410936b00ec063815d017a051cab88076838b071420a94c500660c3c1034995830a1294aa8496b88be51524b1c06924a90f2e1e591ab279e151c20a495d88b20ef4202424d818e05d40a34249849a09240e585f88de700ec379439b87361a92497c18525a524a61db8417090e0f82480c9a5265a2092444c5410bf5165e2cb8889060123f630b862c895712ac3bb48f98c2e17ea437c50d10dd239e26991948b2b07e42ca48e1a4be2276a288e08911f0d64a444889895a1b1a439c547269d1db62839154878319bc1e0876d097201ac03491971f2204ea3b6c76d10e6068481748738eda21cc33789bc90e719bc3b68677078219d45038327120225bc037887312ba465c831487380da01ac25781f91fb9216689c912b0b0a432a426c35b09511db633083c10eda2134168904301c60bcc0cf867b00d601a4685484d801619dc46b476d92de1db428488628edb19844b786810a373dfc41444ab8ebe12a21e0c3c12b3a19144b780af0a3612ac29186ab0eda194470186610cea19dc34088290fbe20843fe874b0c8a193c00b93390a1e10cc21f91a7013a2134284852910b2201443988fd0c0a2272439c8731a01216634a8691125d213642c8889111e4d34426476d89d6565a255d59d12de146c1e084ab0eda193c057802302a6143c27c48c1828649da3b6c6610d0220a43ef876d0a4d21ce036806b02ba059476e476d8a021424439451b92de130c28c44ab815e008c88b81550a1e1db21e0c96f2b3a0f0428c86610cea19dc261868110421ebc3a584ab0a2a144c326851b11f22734460892924a21a5492e8995268e073c28391b10ab60f5c2bc89f2918319dc33a88f90eda1434444899510a703ac680451b8016198433b84c30d0220842578515030a144c28d885324a2258a429c00b12d51db632290368a371ebc2618e0901d6214c005838d00de01b428d81f91efa438a28dc1f92b251466005896689530b4c19743c1ab3a198433a8677078223844da82d129061704a1a8300878319dc33a851312de567433084c30a36145428c84a911f2273416888452832208440f874b0eaa0c041e0846724a226521e0c38d11ce0a6c3dc800b00d601a425b86c70782101c3c8876d06d24974a9b820f041a23041658df691cf01ac0348cdd041e0baa254c96f2b3a130c33084a90d02207c3aa88e705a207e418048e78cc2130c33b8681103e1ee425b840111ad12a64b785150cee19d4289806f00da01ac23384a91fc2239c928948e91cf01bc035806d1fc219dc0fc88e6a4a31914327959aa0ab0b6417e4f7d80de01a40368e57025204bc7be905501d6) (ReplayFast.packedGroup 6 0x11644fd422d812e087410f8217015a0064044802b010e1cfc49b88bd045a27e43b582cd03c641d4183908c845b025c10b821d0e7e24dc45e80ad0156008400c802b0b6e23ac1938edd20ee0b340f48e5d045922f61b995ca8e7f025c10e821f1179099e30282670e7e470c92e44e188d6138245ec89b13e222f44b081a32a8e0e5245ec509117a283447f860524f923fe45e8a0d0d2a404caab88ce9197068c93748bd8112587450085bd200a282a455c0850112021c8108f1302be058482581211ee50c2605b927a812f025c2db92f306111dae044808705ba46a22f0c62921a10c261848a0b0b8626021ccd4431e9a05740b08ef286130c2404b85b70c3626a204bc3090b6e025c1cc802b24da39722d8c0ad01560e2c3ad4399812e0c242db85b1015a0064044802b010e0b34b1888a507320d340f186550aed16c62d888a506e648922d8ce0f045a19bc04280870b6e1a243458129025e52d4751422d810a02244828a0b064e19ac0fc822d05a248941a98359050e0bf40e79250845f58c41b988a4845b02b4055838b0056082c4828961126e282c1ad911c812f383c04b40bb9dde3d6204bc097045a08bc05d80850112396205dc0190056078c05d88c50b8622aa117c0ad015622941c5422d861202b401585b70406397205dc085011236fc05d8dbb04a6370205dc25504ae38fa04bc3092c3a022c0428089010e16dc7318e610b62241450689610bc21daca2389371cd20d6c70b8e671b8a3a447378dfb045a08a411780bb012d1daeb0e80ad1dea38f22f0c3092c3a28343488961120a02b4044802b010e16dc505820b0bc224dc1a7834b244a195c32a86a3119e4b1c2bb889b0c0a27640e7850523191786734835b0b0a394a2d8c3091cc2398c056802b0b6e17842d8820b12ae3c8c45e89091cd216143b58e52917b02ac0448087069e0d2c32b86a32bc917861848e61015a00ac2db8dd50cde178429f93868bc33c8c2db94472266475c731961d015a006401580870416178442e92251b6e50922f0d61d11fe12e47028ef90d36232c30285e10346248c91288bc8bc3022c0448e310bc23892465c085010e52cc49989eb244a068c4658feb1b7123fe3488cdd19ce33b417c88fe9df3021404394b30f2e02240438923069e0d2c32b82cf0d464784963850513891e5e28487968b6302b42d84dd5861239846ea4e698112021c73496371c3516c629f86710b623bd647d90569bab02b40558021010a021c2db866f2266527c475946b025e04a47518ef51df252cc1958dd49d4722342e188669cc316dc7068e631cc22582731c0850112572c047835505093986482865d0b6e0e34731893706b63982731c021015602b44758089010e0d3c91283270cae194402795aa9cc30e3401080ab015a23ac2db8e6114160c9c88e4e61804202ac05688eb1cbb14fc33a85b09cb30d4c1424e47815a02ac047838a9a6719446994e3d8b5e0224043834f1b6e3a8a184c3091c1f00648c84e0da26604c4a4f492d8112021c47743098112021c72c830911df0e044fc43099cb2398c477892d061258d23b5c089010e39341958e0e861316042c282f3015a021400c80890056021c2db949f040a07a471d8e4d1c1e36f473081b304ae0c247298e470ed608c2184c3090d5a37ccb208e5c925b02b400c80890056021c2db89f7141624b4a508957040a07a40ec925d1c1a38f471d874b065608549704e599cc623bc056802b0416022c04496432c8a3964b1e8e610b024c1c5025643ac8659162c289f70b0a17244bd5643805202ac056802b0416590c0858df2ac8702b4015820b0116396422c80851b7a021c70780891c9a019c055807b019605f4b208e5d0d5a394c14b832b0a46135c0a486ff015202ec3148e4eac83021c707817d011639641de8459095e136c28f87d1abce1f42b1fc08b011217fab1ece4d0bca3982b1dc15f035158e62db92a0ac632294ae5c089010e3ab2731ce630eb54896044808706a60d2a756c3510695398e2db8ead1cc6527c506808b01123994741861b0bca3a2a731c5b70c3602b401592250b5d36fe6df8e3d04ba398a756c6750a8e572a477c5b72c6223bc33a861b1d5958de1958e8e9d5b0224734808b1d4a3ab42d585e50a8e2832477c5b70ce21a2c19180ad0056080c72b801911dd58d62de8a00ac6716dca4f5631815a0064015820511de395a75dcebb05dd58be019803105cd541e239849f01e621240789506ac5b14441f789eca9bf180ca6f4f49a02e26343f786351e9128feb168a450a0e28fab16c5090a162edab15c03108f2523e99c948f09ed58a65fe8509149d1cce3999016ac4f29ec2838a98ac4b1a6cae2c5c72b89588e284850714e95886b1085050a0628fab10ca430a162ed2b0fd61f179a1424521561f8a0a14045224ad795ae14242828c12847b0d4cb0f823d2839587e01a815128115876044808b25dd34861fa8d20ac3715140ef9384ac330b5c07282ecac2f1424402561584e248f2b09c117062d58463f394b9a97218fc2b3560f89e6466a696c62b1a5906e60d881b905d535663158d58ac1b196c32f8f1aac17522c369560983b23222b03c667248a4802b02c1d903aa2c4ab01c63f05d557f60ea865d0cbe57f2b00c6cd0ff157fe0b283be8f831e2c3e055fd83b22bd2afdc65d0cbe076463e52aba556)))) (q (q (ReplayFast.packedGroup 6 0x9b470b8415107236847128db11af2360c6d382f3076e118441a858d0e5120e632e865b10721e7e63285c718b906c66b482171aa5040e32e86a1141248a4042943a81fb18ac20e825108a23654136927b1a09012632e865b05960adc06186e50092040c06780d101fa0c9c09082f3036234ac6a08d4b02fa488c05e85a10dae356420e8d692a46487c68284511abd06c6018801b0cba197c1fb804901fa040c090865d0dca06c43cf821d0c5636820d8c0bd0c5606c23cfc2cb0cb603f419382f30206034406780491a2e08743cf4d178596196c07e832705e6040c09480d1019e01246a38d091a6e45fcace479f884a567436886f90c5634ec9118d48836320ec6a540fd804600a45048103019e34bc0688d430cba1b946ad8049004600a4017869f0c920b1c3cf819b1c3a364427c8d4d017a34e46c48d1701fa1b440d886f91ada488c179926c9a7300c400d8f8481fb01240118029058e00bc08180cf0cba1b946ad80d11a861e7c70e8d4d017a34bc03f803d00c2030c0188d170da21b5c37c86b701fa210c1dc815f1b1636346838415235609c48024d179a12567207ec17d0b421bfc39180fd261e051a3cfc6450c960c5c101820f1ad9040e02480710cba1b94061864b0cb619241658d7302e6040c070818902660c9c179879f1a2e34ac6a5803b01f602f4698c5a10c561b5c20e80768f3f0b1c0178d730c96192408180e103261914165865b009201c40c48133064e0c74102857d05e60654061862b0c5210743cf86d12b3a02f441dc21d1aa11e7e0b986f90f3e03ec69e8d31107634e26b9c02300522822684c62b083933ce0c1820f1b2e0c1c6ba4cef8cb63a4a024c01b232201224bac65d0cb625d4afd84bf03b2331a4bac65d0cb6197c25d84c32c1120e641c85830b0a36a241ccd7b0b0235ca024c0c30596006c40a810519b60bcc163862b083a20e466f817701f6168467d862900c619743728ce30062191c322865b0cbe0fdc677855f18c225d40e885c10092317467992c10b5520e631480230052191499886ae902b196c1938cea8c03041c18e441d859637a430088150c8e191432586a10c5216ac41c8da11b3610742108d9f19de04c403c811b1a8a0c6241cc6012422196c32f84d51a1220e26cac65d0d42197c1438e1726dd3516a0b9415050d342632d865f1e3636942108cf4907333ec6d3841f1b5d205632d83271c4a362c6c48421242233aa300cde90c8e191432d82c7059618a440a83271b12492c208801d0c0120566cc8f6d1bd2205413d8dd51abe087467748159eda37a440a840f19dd20561798de9081e4b046848d9d1072366421482c7004220746f4930d032637ec40a840f2446351241ccd99058e18a46f482511072103c6d14839807202dc0308021103a05cc22e8839053e103c6ca4d999eda37a432386a1058e0b2c1288da119f638949258dd50c520184222801d003200dc02e8d0f1b6236ac2fc881d050e02dc22e824f02e620e41bf829f1b3137a616582511c6201c40308425084e36bc71282f31c760474094812f1bd234a46a880c5104a4cbc2d08d0f04e209ec6c18d69089202040d980491b5538ee71884271b2538c632386450c961a841658e3119f63894314923100f23db42d582871b4e505c20b8daf0262046c18c4e318cb60b2c20c8e31064e362c7b68cea9c63108c20c86470c8a192c3508e3119e236943148131246201e408d85ab0632505c1434e31804201bca8584129c4b196c1938d929c2f00cc00f943e9bf726bc69b48158852196c32f8251102a37ec6ea84d51b3d205637d86dd102937ee4d78d0c9bd3336c2138d3a9bab015c9254dcf8ce2371630a90429b831e3c0068dbf802610126decdbd2146433c1078e889b7b36f410b82111c8136f683b821d1ca136ee6e39391200936e68d48193068d34ce6998db91b8208546de4db9842e087c78a4d339e66567c6e74cedaa2a54a2673c19509d6055a66ece6b28f638da502d4c303c92806098876a915751a44558de904263e0a4d6c0dd02a522ae45582151bb11dae7258a010ed626b47258a010ed638fa500ce4b043608741088e4e935b085471d414581961b7c36d86e124561c143919223252e05124bdd42d0c2e576ca57929a928700640158942804300842e58a01135a16dc484897a9403170401049fb834620ba484c53f0c3619d448485aa93d7199ca4c49ad8042171c01085cb12ed261e4c384bf099226b24c3c9870986263a4d4c467097e122a462c08b0112021c1a5834f0d46195c27e488d81d6575243fc88d140a3d3c46243a5874a3d72436c86d0a1614244c7486d90da141c43f49578a220fbcabb494383c6451a499c5131f8120fe28a883e9213103c2764021804200b48cf48ff805a00a423e48eb8a0e55dc1eb8942917b0a5c36048ab842e087c7ba486186a24212300c2030b590e6604580890c0108b632886550b55025e284917a8043025c1168021045f19ccb1c4021ac6608bc2db8217043e0874899839900410e2e055944d0a45008605680ab0716008447584d3025204bc455886110ba4b8c42b48ab810a021c4558f5528863d341958912873316dc89982172c66008405580ad11d608bc0428089010e04a409788bd235234cc1cc8ea2917b02b400c802b059a078c3b5422f8b6e5284117476b842e087c10e90748e7f) (q (ReplayFast.packedGroup 6 0x65c0c8818b1d9a3afc760829f00fe02f4376400780023b642cf8edb0b4a3b442308db30026003c76b819b031e001a009c0011db202cc10181bb1d863b2c00985d1064d004e6d98ecb04323b241d4839d000f001c760400f9da212bc76d857d02e60bcc07f87030f2a102c2068075001e004c360829f0532224c76640019b6605cc0598cff1a12087410f8ed71d863b2c76488fb280a0c34183830505e60c3c75e8ecd00023b040c494011d7e4f241369223200a3b1c37d832b0e0e38e40a48ed309ae472a684c1990336063c75e80011d81102e257840a800f000476c8db30166001c17988fb0dd33b0c10c81c58c563b22003c0011db236cc05e8ecd19fe001c76182191d923b2c3138edb0b523b442d281c48b5305cc14f84610b5212bc76b81951d7e4f2403f86c08b53003479880810197003c763840d0afa505a003c0011db236cc05e80b303765124a028ed10afa167c76d846126464f1476740019b6602f476681730166032c76d86e9043a3b0c47d94150b520bcc2be8ed10842000476b81951d7e4f24911921f0e06168476787950dae01dc003840708b24f32374cdb3043e3b22065cdb3017a032c75f81950c121ad22d4c0b30b525012000c0bd02e61084257845f00020a7c1488edb0c523b22065cd091b661ba476884611a26032a374cdb30dd2344e0dd8d128dd334246d980cb08ba4b0476940cb819601fc0b980b30dd134266d98299053e0a4c7638ecd1d923424689c21d1d85344617982029a1348541bf93f09a0b065c085489391263b1a4b1c2a3040a3b64010806d2a1508ae15788391d8205dc70792112322258c767801d1dae0edc10284af0afa08ac07f41fd8afa0aa476382a31d920ac476d806305164a7ca03410183fa1c9c0804d03871e49843b782f3061a0d9c9618ebd06523afc36080c302a50c460bb81791d7a0c447664cfd9da64e847684cf9a4623b0a679d2311d8608341088ec919e318ac76c4ceb8b4a1052672c081052e48e266fc1151d950f3e1e7919e99b7084c764428f87924f0a0e1c28b051a0a3c1498ec71d8a070c76d4cd9803a464266bc217043a3b1447d8ec292eb193c3574893a72220ee1838eca907304ac765479f841a084c3cf8ec2904b3b540988eca902b189476c479fa46236ca394c1191d95177e9c184a8883b50f49d9931c82071a44081427b9dee177a138c3531b71040e349869517a1012644980eb13390016002804904e2337c13d812f020509ee0028ceb04e30124138812b026258346a7427180923534b06812d1b1d012600282cb00920bcc40a827105960124179865b064e3474315841d0e523892024c9af00920014081d60d19e9012602486470c8a1a8431586291eda16ac03c8d44809300140248ce5020658346ba4103826235b2024c04904f601ac1658005102a041c081427b8092046c08c960d1b1d0126128804904f61e7c41281311a5e4cbc09381311a3920960988d068f3f09ec02482cb04a25834322864b19de1e7c092831884f709ec02480050c8a192c1658251102a336c6788cd7063205dc9978cd9025233d425380ff0e061e543158629083a38ac67e427b80920014322864b0cb6197c165825104f60c9c18e882519b6335c9978cd9284e04a467a806f0c8e1914315862925fe33ec2d68cfd19f2160c25285251939209632286470c5618a42d69191003e10523cfcd0d1a6e4cbc692427b800a191432582cb04a20c6440a8d071a5e4cbc68e8271809a4642024c62b04f600140248079042233ea024c07919c500f606286c0800b09c4002803d0c5620ea01ec8390092047415b803d1a5a20e4024811d007a001410e8d3a807b001441c8049025200f4315821d1a5100f605e80050596196c41c832705e600f46988824822318ac6c140498f3e01c432d82cb107209c4002832712ea044409a865f00921e4a088c111061a34124bac2710596196c41c832700e2038c09a945700d6040a45ec081117909c641c865b059604540978121064e0bcc3cf8271000a09446798d251a3634444ba81b31a0534161078d189a0736147878173031a344c07f8d1f0df61cc41184cf39072196c1658115025e0c9c179879f04e20014128960d1b0234dc0d980c519e603ec37d87311b0a3c3c0c68d470462365a41cc005043a18ac6c9479f9a12001412883090c56087468740fdac1a36ba002cd0901fa1e7c0028d030c52191c3158d0f0cba50e432282c71a0a20742d5941510713416322818d0d61340e12883088f3f03f41288d05016e342493d479380a603d2394c65d0cbe57c42e3898281fb1e7c13d82711aae001432382c7056e356431480fd083a17ec6b582990f26358423087288f2709ec1388d57010a1a7c32586a10c921e4a3cfc27b04e2355c04280050d3e191c32586a10c920b1c15b80a101463564314841d0bf635ac22887290f2701bc40e8449266238740c48db91ac613dc6b38d5d25223502394cd5f0c5235ac6b48d61076e4ef42c0929f0f25001616382cb000a02f405b8d4b24e2340a0d8c05b01e9001607e862b0c52191c32281b10afa16ac34f865d233e4b04019801f03d2357c002827108ad00166b586a1050e355c14c84491ac60ee400241b18c561074314865d0cb60b1c0d89415040a35a46b58033082a35842c0879e836303f4315841d0c520b1c16581b124e2) (ReplayFast.packedGroup 6 0x48e2007cecb001e3b24151829701020c4405e82f300da00041868ebd00463cc445e93c9010e4ac440e92e880470a8c000821d254a008c76d400f852e020418880bd05e601b4030800f0002087c10c8ecb1db23b0c68181bb029208ac03b81fd1d9e0174101422b80da003c01b803f1d9e080e1e289bd1da611647684149871e1b440a4876906520d9a0fec41b03874aa47684149801e000436887692586054c75f411588c20a4c00381151d8e020406f8ed5083e489c69f8ecd061a3af425381831b810456a0b80df8f3e3b1206dc5410af1032e1e1880680cb05ec9fc4023805a022c0108ed31db211644038ed0801f33fc01880db1da2019475f80dd01be003c230845f08b23b6c76b8ed309e6110c2f886e8801f07f476280cb1dae036c7688001001e001c2d28ec90b320a9c15085231db63b1c2c68ce11f3a0452007c00f1d7a032c76b80651d7e008c014814902ee060c7608ecd26620de4787414983fa3b141168ecd02920a940e14149840605241158eda8407003c75e81fd1d8a080c1168ecd01963b5c031839d0dde1dcc0fc86ad0c263b6a101c00f1d7a0e740618202845b003c75e81fd1d8a0e7406182f90407080c1168edb02921b02116c00f1d7a0e7406186c10457036c76881fd1d8a163430480cb1dae019475f80310102020c1988ec71da613cc22185f7108d080e0fe8ec501963b5c0328ebf01b63b4401882030102020c7638ed3055a13cc2218edb0bee163442383308407003c2d58ebc83fb032c76b85a505523b1c1588edb01020e741518ec9000e003c75e8063055e3b340c186ef0f5204540008522822b019475f80db1da2135c27984391da5032e08a8ec501960abc2d240cb9d9a036c76880c3001e3af40fe892f0e061e5491581151d8a06142578063073a080c9268ce50195080e0038ec9054616920fec1151d8a08ac764800705e6003c75e8185005e081c0fe8202822b1e7c76480db1da2045476d858d0b4a036c768800f1d7a030c15082a51d8e3b3417c8235125d04563cf81151d9105260328ebf006200bc04080831d8e052476941c58bea56ba0a4c5f5049e0544221410188be5522032c10100ca3b22080c1011db60456011802900020842032c5a5000e040476d81151d8a003c75e817d01b63b44061803105660ab47668ec705f20cac032860f0292116426b8ed30c42110a080c1151d8a003c75e85a502023b2400386ed038a36cc17c85a91d9904062d280db1da20454762800f1d7a05f4061800105420a947638ecd036e0cac17c8101106a3b5c3928707262e05220e2c0db0e1a3b4208ac02f038a045400383971d9104560e2822d005e0454307422d81b63b4401180290002118476d821b856202d20e2c02f038a0abc41d8202838b08b476c821b000e071210dc57d1d9a08b476c859b0b3e086c06d8ed11db61c36230860f801e3af403f817d0b57030c1ce86c08437036c7688edb08c2003c75e817d00fe018c1ce80c300620bcc1158ec9000e4e4437392611d8e1c1c3e9832b0292135c2fd8443043508b600780db027e16dc11682b10b4908b6aba822d0b56194c07045a9854a336a2d1d2a51d8916660078ebd004600a400092ff1d9a4a9417c8ec4846b1c9c670422b854600bc688421b9da61794307411585e6081a06dc031233d0196386876f0e6e06dc17c8231057e4b0a007c5a5001e3b6c1538ec905623b14109822a801f169406d80d919fe168c76482a31d8a01943948db3042e3b6400785991da1019611a85a50b463b241518ec500ca035c75f821b00fe0e742d486e70e523b2c6d980bd022908d606b8ebf0b4a168c76482a51d9a0a84763832b05463b140db821b073a030c01887310e0e08d40a485d70bca135c2218ed28b471e7c76287291b6600bc06c80db19fe087c76c8ecb061a081c2d195268ddb083467c421b8b4a035c75f8023005205d40bf8ec11d9a20e470e82af1b66086c76446e98d4e19622d4c46108ba33f22d2c0230052000405a440ba8b21bc41a7439d800200a41458ef0853b1abc32685f882030a74257858d02010876230845d1da23b4c045881c822b04547604211854e02d208cc1191d8a003c0e1c79f1d91046601f83b708c2105c2be84070f2a1b643c885a102323b2405f80768233105c01f80ff1d820a8c3158cdf1db23af49468cd7094e027c6f140ff817a01da007c3f90c1218ac2d7400d904a003407f8ec9001e3b6207fc0011db2008495282111d890036000800d1d92383c9528cf31d89003690892311eda3b4403480011d9e0edc20b80ff1da6022c05a8ecb038620e476080c11d86046475e8177094e00342308edb05620834762400d801a101207fcf6d1da23b3c20b81c310723b04060808308b23b2c08c8ebd02ee129c6e0400180023b1407f8db3043a3b64108c21119f108ae3948db2843b000476280ff1b6648c4761820d0389086e1098ec481ff000476280ff1db2084c0e240ff8002085c7624013a816093a003c0c1017e3b0441c8db28003001c75e87290001001e00980070001004e0598203003a46440004007800e004c2cf85a51db63b4423082f310723b041158ecd0b5203040e2401384023b644b18ec9001f086c67c4007816633641024001816636cc0008ed9000e5014374400780023b646d9806102e615f42cf85a51db63b4423080071d7a))) (q (ReplayFast.packedGroup 6 0xcbe1ad82d922f2379ca0c8821105605ec06295870ebe1df49159171065e0e443908081051a057496680c11ae2145c0d44e9188a233c2735c35b05b20bb43a487530e961d54415877723e139a604282829c77089c71d40f58062007c07a4e67828638860758e209cc7050ca75925e9cc319ec1934e5d944a03ac5954e5981d6393a0b5c50502d61c5438891c323aa3aca727d4650861392e28580eb22ea33f271ec69506b648d271dc2b7050526b64d691c702a538e616981d91b1938ce0d185dc9c6358a4285850714a938aea97831c9c4f180c61d4e2598fa180c6404e2387ba0872710d1c519f930867c48c209c3b068c0758fc4977329240758bbc83f707ec38a429b9772214c523429785360a5c8584e17a8a20bba6fdc13f26fd37be5dc8bd5148e359c5f04de98ca2192c32b80128967199423585150cfa53c42594de381e203cc01a4dd5a7fe47226abc1751aad26d60ba89b49b9f141c9cb49098b9a24226e0c43b2c5536e61a995669b670864add4d819b021d6a6bdc0b31af524ae285892a9b6314249a5400382fe000a6d6c459297d352e3238d4a9b5717446e74da98a2254126d1c5472b7d367605b95229b330b2c93c496b894625aa126c15d0499278e28689e29b2f01f47724d958976408a6c9c0692821364617194129b1b180ca4a43638a0e0d8a6c5c6031ff907ce28581f2812b198c04a4d898c0a534a6c2c60329a9360e3038dee9b0351d4a7d4d7b86f252ea6bcc3552a9d35d61a893d69ae714847b14d6b85be3e4a6b3c50b230d05a62eb81689ac70f0c1e6849e9abb13cc1544d5980b247ca6abc0b92c75354e0be959a9aa313cc2214d4b8c9a1954a624d49855e08226a3c64f2b7916562e185949a8b19ac82a4d438ba652826a0c44f261534f641191509a770c949fa4d398ba20c947214d378c363732698c6630b72181c9b64d2fa4c62112696c2cb250e553a3eec79b0fb934ae3388fa928d6415c15888fa9a5304fc27e42019b924dc493941cd840207322cac66d0802165268fc677252a0b741c08fde9a3714140a194b09a330d6487f4d1786b60cbc0ae8de69a2718a41d74d118a6216ec2c74d098b8607e4872423586aa08d2681ccd722de0d1a67fc0eb2b2933f6075850b02d5337e2b28ee319bd33e6287843b07d6115a679c5210539036606c82e699e30a2414183532b5d33ae288849899c34cf44f0431986322aac1688ce10e9e1d243fb875519d616dc2e985d115ce2ba429881f90cd6532ca3e82fc99d733843a887b501c644cc57084d315ca382456f4ce5848e0732670c3190bd62aaa66fc2d305dd098e1318e088b5b19cc2e8875b0c36527c18385ac8633038c191919515ca2b842698adf1c121edc3a993ab24762b9a18bc31706320abc0a44cdba1620cac8614cd7855e082a417c82f274e49d2398c7310d6526f68f782fc92c7142450a492f8cce49aa45ec3730e624df2449c66b05f921ce3958222908f076440c483f8d2a0b6440948398ab2204a40cc8190d3a1fac3a988389077181c0ed87e70e9620e6b018564906b045432992d2904b141c91f48158986211217cd07721320be47eb48078a6219a432147f18a02130441f47c188e610fc424849e8f3f180ca8947738a82045406d92831c65167e2cf8fa68e7f16e43319246896319a43dc87f109611cc61d683ab2afe1ac2394c15302b2065427b400d88ba003212ac08d04aa3c92393c2af26051c9602d92f08e1b142c6d644cf8c2e3732202c45f0a4a128c20287c1099d1c2e95186b281471e343698405014601da28ec45b0a4a1472379c0c70de51c1e22d93e08dfb020c39f4231836e1bf411846f1815606b2376c8170c6e158a360d0552c02532a310c3552b6d183e068818902a917de30394e28be314a47b384de850f17fc2258286861f076418782f08b5719d433785d48b5310fc98345a58a9e04522d1c5a30b4a389c107904c8b4b08641068e228b47411471082132081010e02180b902be4c440a3415b8686056a2cdc02f0036079a2cccffb0ac9123e34a93548873066c3ad440784820d4c14343c58a224b5a1cec61510e50e5e30c80b486cf0fc418d43118cca3242187cee30acd0c3637895e28437022c036821a860b0d441d642a9832a148a11ac2cb075508b61a8815284570b4c30181db2bc208a46f7816105dd087628580eb28ca123a101c265256a0baa0ffc70b028d07f60e79384838709042ff4119806a153c1238115887e17fa06fd6270a161424641402385664fca007c0c1004500361dc93de800f0c9c3438134800307f406f81fd001a36cc000821f1db100060e1800d1b66001c0fe80011a7e08647614001801a36cc003800105623b6c1548ec7055e3b340fe800f1d8208647618ecb025e0452003c00105623b6c1548ec701020abc766828b03fa07fc08c8ed3088a3b3c1db800682333b6c7638081077a001e2be8461000e00346d9806104323b0c76593c51d9e106c08c84071daa48dc08e923903063af2000c06d03fa001c0068db300c2000467f922f1da6020c1018ed108b20ef410f82191db220547618ecb1db6501491388fb061a0c1418782930afa166c7668ebd0cb2060c91c9237080e107c20d8ed51d9e1a1ca60420380da000405a802d004233ac76c41fd9d9233c4010800d1b66000410b85a28293483410240238526) (q (ReplayFast.packedGroup 6 0x1a545d38ba30d32038c9c78ba5175212e440a88290fbe528c3498695174e11cc3489379175d01be30f902a802f0fa4675400b802e01bc4b781a10a260f0400592091e460dcc51d89671f9e242a181c3b707c10bee0718eb6858718bc31c94208463073c4c840b1a256432c057c58d227501be817806f12de146417d800b102a28ec410850708ce1ebca40848a80df146400b800b00de518446b406f92de2054410874b0016130c680899101c6073c0ec962d12e501b60758efc80d714349c5406999ba059469940258d22463a00bc0af002e0c8c005902f00de07644b988630b9a005c0578323205e002c03788630b6e24e4036806912f2198c1618303004a1b2410c820d1ca50096057800b002e0b0c16e83030ca20c8c81789791d66209c3fb866300de218c2db81d51152073c058806b00d20094a11935f0c12189c6789027049e14d41408591122a0834107945b1c2608c46fb42c3802e01b403582c306b219dc18e42c3815e005c191902f001624e44bc8eb310561df441387f710421d7c331806f10c616dc0ec89730cba01b403580690d920e4c16182bd043252141068df31ca605dc185897f0cb211940058f5112160b4c1968fbb044e23e44be497f85e6002c297859108c23d347a884a91215218e00581d912e6073c49c806d00d601a46d9857720ae19543268979063a1704331925a80df02bc00b8323205e002c4bf8863001601bc03686792a8651b42a38973204e171cb1289da92ff02bc00b8323205e002c037806d0b6e25fc33c85cd12e658944ed897d0c2a3f2a4bfc00b205e218e4bc8eb310421d2c92e8f511215005e0058e6112fe235c49c806d00d23f4400b876b056e374c0ec89731f2628ec4b7887b10c5374e00588d71cc225fc7e889670cda0b44900874928ea44cc4bd897909a6409c51d86910a6a468200bc00b11ae0b4400b8025039e07a49008dd30e9225e43aa866b03f20bf41ac94af1e453f460058017004a259ca3180af0d0e002c037806d00d6174c2e8897312f207640fc907b2b323f427e4c4c31a5d3b1e1688ec6915f1814457409f813e01da730ce61015f24e48cb80af205e25bc005806f00d601a409d84b910c6259c28481a31a5e3f2425790629ffb20847fdc74b1faf0b440ec82ea9f9f52044704fc39f8642727e5c5470b6902be8ca80af00d601a426994d9035a04ca7e2d09d20ee3f0e2c690a48e8b086472d422b8fca1fbc92487450ea608aa45ec35106e64ffc45e4fbdaafa1cc27d6cfad199e17246324fad8b8616f46304de9855637a27d5d08d0d0e42526ebc3ef0a22375a7ced10f05da18ec3208fac9f27174c269939a9f13459c18041bb8a8a06ec2bb4f8586b64154a148eb29ee70b4c3a5925d1026073c2978576897f540c57f84bf15e53d8e9ce94e09ebb41ac81e815d1f553d662f291028007057c0014f559e6a0594833425384a63c227a7ccff01d6385a7a6c07f24653cf614993249e670d4c1a34f31a2ee127a080c07f02010f96243804707c93c5632c8f1388f611e401a40d581aa278277cc49523393bde4f081b10af13bd60ec918b100d08ce0db8295046508fe2a7823f0bf505f677a817d02ee060c8034ef59dea05d40bf8fca9deb3f0c7de4ef386a609041424ef18a1603ac67b4eef96a62dfc2008b6c9db314c40ec8ed89dcb15342a78de29dbb528c9bc4ec9a11e19f24f1c65f258925d61b98351068d225e01389e2912b05ec0c28fce8fbb44fc50390ce8f5746946a9479d9b5a4a9c4ae46438482222229bd501163e181466841fd83b252dc2de9156813329b404c8a9f03fa29ec5438353149614dc7c3879d0f6d14de0fe80de81330d5452e8a6d03fa29ec1a98a4b150e1a8c54c85371546170c04c86690d2a0b4c3dd8a91097a119c94985130802190c3d587670c1225d43ee4537912e226ca7c40998a5e07f453d8a8706a6292c54c88e101ce03b426a8a6d097a225444c82510afa100429a85370a722a9435e8ec90dbe02642098f3c9db70f3c2da4ed98b7a159a76bd5c30ca64e123eec51309f204fc254884d06b243fc51c47bb898211ac28a92928f3b1d4ca5b41fd83fa55a454f835314960b4c0ec82eb11361d3c3a487eb24921d6c6c083590b6e4bac8008227200a2a920fecaa315320d4c5258a870f3a07f41a98a4b24be2a641698695112e226c3518a6d0f76478476b8a87098211cc1a986a30fba180c1eb87c115491eee34d874f112e226c1a986a30f763b5e54f83ef2c36541a3ddc7eb03b253223ceca9906a6292c54386a301c61eec239938f093e12e41eb8a6d1dae1a6c1f78a9f0ac714c42dd91630f3a158a76bc0e3271e29b43518473093e0f5c25c87dd07de2a7a3eeca870b76468c55293790a26149c3ee91628f772a640feca9108d6145453682d30d2a130494991fb0a5e14c43dd8a9f0e9607f492e4ed58c2e1aba4dec9bd07253b4e0a18e672b0a1494a7b87489da351442184ecf8346050c3ae4ecd8c2e4a6a765c84d285e56b267ec19502ad202e3b087650f621c643e6843119fa149440549fba38a27ea3aec35b0eba2132764c27704fe15e422585fe9d8f199c75b4ec5a296497a761ca650a0a312a760d40b05053afe35987df1d7b144cabd4eb38cc6170433f4ea3a142441410690ca9d27076454544ab89560e4a6b8c5352995145e30b84450bf1) (ReplayFast.packedGroup 6 0x3e5c4048e590342269c50948099306393a2afcbab17622af42aac6072b89123e16d8cd51e36155461d8c33174630dc61e8a5f0c0614144048633091d155616d8f1b19aa06844178555189a314c5318c510a16180c6258833102e1f7c41191510abe313a2aac5551cb229b22aacecd0a0611a466a928f0aa920260d088091266346a2aac1a114d6155430183770eb649a45344cd58016404c30b8f4d234e111cabe8cd50bf120260d088171a36208c289915120662d5c63185331011155653585551451365600590132afa08d2417c2db174e2ec4b10953908d22ec45d581a1105e180c5d78617099e3d3459491a7088e4e8c9a3482f88d228f40d080eb26a10b6e16d8ba314be30cc0a18c3d186a4d24618455d8ac215747e3455fa8f2149a16dce131d9a0b6c6298c4b1ace298a16dcf1b0abe0b6c5f78a4d17d6050c6ca42db85b6316caf78a6d1892068c41742db8a060b6c6b395f51fb10b6e23481a114c20b4c332884510421ebc16d88129e9b002ca1686170c8a191c9af86af11f2066c9e8488d849e56bc15586b08abf140c23481a105a622342af4ecd98c231546b38a669cc3181c3018aea9c3b29ac78e8c668abf068453694711d32157ca0f4e1386162ec26fbd2c12af1155e41f82db8aae0b6a6f9c66305a6491c2b08094924f249c47e480985b2199c4044dd388d630c26bbc5d511f934ee005861711fa50b414e85f925fe3356326935e924f002c33b942325fe1aba454c5b71b01200e8a9914d09b640f22f5c00b25a64de421f834325fa17f22d1c241124e070a1a0c3f525b6127a0d0c6910b460d0440185eb17ea30ec0d08f230a2631647a988a914d5068634885a30bd62fd41ac8c59034229ac1a08c3b070238745ac4a3b8a1e280a2f5c1a1100619bc32d85eb12df185c4b7497f834622ce0ec874c91531a6431c80eb1151200e1a086911166319c7f4869111660d0461d880301d629aa4bec617299925e62a3861f299922ce1a08f1b0682135445949738eb60cdc80248b38342185c66a85eb116619344b7c75926bd22ce30b94cd0bd50d062f58473289a0684459896f0682046600592d302a204621a0c5eb08e614341a0950492df17ac1a084730a1a0fc424f496791ae196249cc50d271124568f3957b06b2144c39a490b8a8223e2459c3410bd64e3c26984b90b4606843488bf518ce311c62c881510521f7c535957b0ddb144c44b43418bd6143423981a101c622cc33784d30d1212641eb83410b6e1a64348863b0d2e0bb43a791c30fd61bb42e98c5e8683002c337850d08e6513432f8ee5087e19641a084fc91af002c95c48038d321a4434b880318cd22ce485800b0bd6513407188b31dca143423981a111ae13f419e85fe91af002c0d085eb289a038c4598ee511ad0d061a0935e921756dc2f548d78882378c12388f891671a64348869718ce316462384c3100522a624591eb2af51d66287843f0bfa0cdc35246cb835a1b2a2f5c6930d22314462585a317da1a642f587790fb6235c3ac8359071e1dc645987348eb317ac3bc86931896168c5f688a9072517ae00587710b6e1a4c2f5896d034218ec31788230eb219fc62991d72b8e0d641c08c4f23b62d4246bc6931896168c5f683951153068c53147718d261a4462885eb1896168c5f686990c5e1a5c47e897b056e314c61f84c326ee46dc3be8513229e0e422f5c6930d22185c62845a38d2617ac3488c510b4606843b886510c9a1a9c70188639aba17e23b8c6930bd61a446289365034117ae0d083730ee2185c2f5935e8ee3002c3b885a30a42144c0d083732b960d4434c86910c5e31644318c6721e64b5485a4863801606841b995cb1a751dc600581a106e6572c69d800b0b6e168c29081a106e6572c348877118ce0b2447e4771801616dc2d185210a2606841b995cb06a20b241d7819f11fa1a643488c59188e43cc69745a383420dcc2d181a1222e053c00581a106e61ad4ae589b68b471a44349873518a1068634a8ba90d2a06845c88691175e243c5d288631762130c4548675175a170434a890f0d222ebc0d08b9110c62ec45d284c3115219d45d684cf1652168c34c863b0c5e18dc33e8827103e20a43fb87550fbe07e4a6582fd053e4d340bc87709153002c30b86990c5e4d7c357837b0a260b2447e85b72371218e005869503422e443488baf099e2ca430b890f0cde25ecae391d710c62eb41bc81f9041235dc3438d6e90c712e490345a380161a540d08b910d222ebc2d18bb10cde243cabe935e8b471a543488baf0d262e9c30b85a30bd71934a6645a380161a543488baf03422e445d28617121e4d7c357837b0592168c2db88fc8b471a5434c862f0a262ea426190b487831f64abd41a18d2a0f045d1863b03421d2c17680eb1479068634a8ba90d321f642d184b929461a540d08bb10d223b345d745a38fe61a541e08ba3175206845d8866f0d222ebc31b868d0d120c8c2db8b29174a12ec2d1929b2b821824a658bac8b471f6434c94a28a331ed47048ba48783002c3498695174e11cc0d08bb10cde196c4878ba907821ddc4a684d3147a1a349d2938f03460494090948901e2378c1ca8d59241a0adc2d143c18d261a545d381a117621d2c4a684d3165217ac9c741a183421a54185cba91ace28f20d0c6950d321a5c0d08803174a130c5d441a18d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6848158bf303b216f44ed8bf50c2e4d7c3ac838117da2cec234882e8613098c5f78bf71ace2932131c3c118c608ac25c91330b6e46548e9830904c612ec0d08a61188a0c8c0758531169e0c3c240882e84c7337c0d08c5714ca14c442380eb04c6180c1878ae518b212041a982411fc64a245a9430999be315462e8a671306068c191830b16aa1c543bc82d110f607e40b89273056e02341848ae71d760d4c7be4c638782196c115866f2a123cc4631850f140635cc68d896f1cc1346e2878cdf0342205c3d88d1b1b2a374c1eb95770169318e8208c630c06311c5358c5918a203ac0d18e591c11318e66f81a1102e1fa43d8904318c6219c81581d914d216f49d75043989657d421850418cde185c9af929b070a148a798cc55188607cc533400b80163cc27dec00b1f793c560058f149e27002c78948bd801622f2772c00b1dc935660058d589bc7002c6f1502f80164fd2398c00b0e6115260058548a057002cae3439780160e5a813c00b245d0a3e005828e8423002c10840238016008a11ec00b0479408e0059540a043002c9a0437580160dd2803c00b2b513f8600594f89fb3002cada4fd1801657726fac00b1be93f3e005941c9f97002cabe49f3801627ca1b7c00b06dd3efe005952a936f002c4db4fb180164ff27d2c00b28113d9600593209ea3002c7df4f4d801648a27a5c00b27a53bd600593e69413002c5044ecf80164cfa73fc00b2661388600592fc9c3b002c97f42c980160b2205ac00b016900d6005803499e7002c8bb4c6383421e5a4d3c5b70b72360453443c1845638841e085072c4a316a1e0c3c1189233cc62043c19e36119c4d38c5b14da57bc7048c630f5e144c1e049a78cca39fc30386031c3a3b344d38a129d9b185c9a782410caa193498391a91aba1aba73fc1a126a939668f5927498c70684819910d18ca4b445ad49a79e322b82131c60704c50c2e3d88e0918850b6e28a8d2e84c7076c778422b85b6143c73f8263045630dc18589a70c0e417c56f49a79a7207f461c48df8a6207642b28fe10fdd08ae16d850f18c639fc131830b05b6396469c905f1cc208ac46f89a7169e311c62285bd29bd269e7668ecf14d1237e00594a10642373446f89a69d9b19a42988467034216f416981d9243508ae5328c5918ae2b941158dc898c7310c1858c5513062382131c26314be30dc18582db034208ec61d8603186a0c1e2848ecc84c70b6c287826306160b6c73f8e5919be37048cf830718c6311c6228ed38b7a16be0ec89da860f186c2e8875b0b6216bc183949e98c73b4c23381a10c0629ac63182d301d63bd2769c1a11d9b205c8e194b682a7064c0a9847b1359396611d82da84c7310c0058e7f12ee571c62e830b18aa19a472c8c5f0a6a098a72cc00b1cfe25dc72c95c718ba19a416d830b18aa185c94d84e90bf214bc1314e599886002c1858e7f18aa25dc72c8c5f2b8e317429a866904c7119c0d0898305a6098a72cc2db18aa12ec2338bf114ce142c72c85132af61f643d78983091539fe16d8ecd186e297c11d8c3b0c0630d42848e7e9d9f03ac4704ecd85b608ec66f830b03423c6c7108ecd1892319c23386032bde4d42766ccdf0342387429986031a3620c47668cf39ace298211dc00b0c2e50b421f85a9049233cc11d80b49c43337c7104ecd8342119c332958c8493185c21f85a9299a092432682ab26bd39fe61a8c3d034239fc61845b5a58216d272cc6170e6a1abc327864d0cee13e49dc88f89bcf185c39a86af06b219dc6f38b549c43318462189831765384e73f8c429ba7181c0d08817283e43ac3f481db1ec936565098f2b15c1346e66f81a11882299407590e899bf142c2838a6491b33ec47a54519a83e18cc9aa430b80160b6c4878bab17460c2c46c850f20be571c5d48a3d157a2eb40758dc90a321fb261fc325293d23665c88ba3175228f40f98ba4901307642b2430b97620c2c5d142db8016068416d880919be2294ae38c3f11b230cc61b8a5f169a30e46e9893291b330fc16d880919be23646ca4c3f987e2e8a66fd4a10c4a373246cc00b114a571c46c8a6316a2313c0ec80eb0a6216f466f94df0c0e314466a8ae291b3236423481a11c2624cc62b80eb1da6393a46cc00b14522364ae38b57064a346a709c1a1105e29a26cacc4d14ce260c7278ed318a9346e5a98d95169e2aac46094c71b9130fe00582db101206844878bab174e571c2348bad105e2ca4a5083211b9a269e3138374905f076429882d126a63e92404c00b05b619bc4048c331746259461b95c71872297c0a182d303b216f46c6880f26c230ea404c2db1f2e20bc4048a63189603ac4708c3e9013002c0d0846910122fc449e8a4d2b8e03ac1698bf31dea2faa404c00b1a36384c4d389712b8e11a44044e13801611a40d088672b8e0b4ca5b8a690ea6201c5304d1b94ce31544d3c14303463882417c00b0cde243c5d58b91175228f4ae381a301d62eb40ec85bd05e2276c3a58baf0eee20ba499c53105b219ac0fc85bd210652f499b45b1801616c4ae3485198ae2d5c7678a68905f4d841c9480985a6068462b8c410abf52dc3a98806891f52dc7718dc885b7123c16d8ba3186e2b7c61a94db0c0e068442842db9e36123c16d81a11f2e157c6268c5315c6181c40b882322a2313c30d8dcd22f22d422afc48f0abe) (ReplayFast.packedGroup 6 0x842db8df38af60fac7b24de7a98615da09cd2310271375e1d980210b6e008ea868023046934f6a9794150c5934be01085b71a5b55cc1f78dd70aea337e2a28de298c30d5462fc44f286531762e28f4498ab00842db8926908b2114414882b0fbe1df462a49278c2e249a62ad57b111e479a0f3c033003e079a4bfc69512fd314645485c78b8e172c7984c4da1e63162424c4730a1a21225d5c6a3291d2e461aa8d2c861b0b741b69189210e3f6c1864b55877e1424b024ae98cbe11cc32c4ae78cbe33cc8114ae5870e02d21bec37d06fe02d224cc511159e126c24c83e91bc52b3e288847519e6378c1f884a0915300844544abdab62126a535c19b0169299e16e836d1fbe462251ec5051cc50c161b683049427142c78c499f86ee3aea4bfc69117bd25de23380eb1c2e122a431c863190924f6b11850b1525218e6b38a9a90a30d4c4cf483199be297c66f85091869155e23485568b6b089c6cc431981d63ada185c5b5264d08ae1b9935f26fa0c2c8cd81951f2235d204ac22b012a482c18c45b19f964d7a2b5c37b01690c6604a822b129a0c622afc2dd03320654205831c87173f6c18e4319812a08ac2af865f07161434501847309a644cc9c785b701c60c642b58bf116aa299c7d08c548abf025411584d3226616dc1c5855f2082214473088310b6214240d0884690a3157c1c58095208206845f88ae71c8e299c62a8c5f057e068c302926e90632d4ca6f8c588b6328a4a6f8a6a8abf0e2c81d822a8a2f14542ee438b871608ac04a835707890e2e11580950a2e157ca26866f0b622824286838b08e6197c11d8dc1135a13f426993a5271e112c0788de31ab23b022d8c5211e46064c437455f929a157a1c5d033071640aa2afc5b11062157c49e82d910a22fb4625835b12fd21464318850927b2d445a782d3296e11ac3a9893c906320c459449338a461c2a428c85117e5218e0a181a11d9624cc2358bea8abf068451e8a6914c2298c169846b0abd20c60d08ba5174e2eb4235882e8a2f08ac04a897717e22eac533902b18ba31540d18c430a2e25345aa45178cd20b4c1ad81f913790b6e1b983510cee3f0428b8dcc82a7185c9af87350ca219344318348812b02541158e0b05b6054a416cf9123361cd228bd581210d0b6e04a851706a20b6a28bc0950456145c4188607105a0c1c730824915c520b604a85171062181c3018a13105a2af40a18ae526922b82509ca6b19aa284a4b9c4331a5120e66e6861d06ee3f048098e7f1f2120c6ae285168be7185c33a85471bee56ca28bcbab0a2e299c4168ae70c0a317c11d8c4d028617ca416c22b060e025228bcbab12ee025411581a118aa299c284883123aa145c62684730ee214347a38b548ee33f0418f852105920dd228bc8c118850c1e1aa89e2812b025463083070a2e0b6c303835315d9145e183809518c22fdc11581a118b629b428481a30d3a1d4c81d8aed245a2d6c886851323d10c1e04a815398c206845d88c5b05a6054c3018c67047629b46298c49134e11ac4608c650f9214c47c741539762068462d830714d9025611580950a2e2fc40a989e30c0e0d4c5674517812a054c34d82db06a6145c3038e6114262b943b8897315d11dc60d19113105220ac3ef877d23ce0d643b84517812a054c16d83530d36299c573860518be31540d18c551886130c6f385131dc50b6e4f1822a82a757147094095812a2fc45c895c50c062fd411d8a4d17d620b45f789a717da23045f98d3d0f91025611581531efe181c16d8e61157a2b9412482d315c62b844d384c308d62ba42ae809485b7180c34d82db1072145c11d8c4718b243cc40a81a31056414c697877d16b2144c68c91e68a2f180c28b8c51188e3df462c45178a22185ca16823f085e378c28b89a718ae313c7be8c44934f40cc2dcc4390a45145e2dc91131be6208441584650ebe1df424f85170c9a4d7c1ac91e70952050c625483985a6180c0d08a6b14ca219c11d89a714c629842618665102a11ac764883910410b6e51e8ba9175e068c11d8ba7174a130c16d4fe386ae1a927bfd5c502a7384c34d8a6718aa068c5d5822b0cbe310c2618ee305b6414c2898c4d16aa40cc6f3815310dd384e0d08a6718aa14247094f7d82864d22798c5c118b93b8e62a8d2f18853b6683984e482a719dc0a986b29d7719dc18f87308ff71f943fd933a9c8f299c2848c549c4f14247bf4dd381c236561b380349a3756bc1424c6386ee30de7238fca96af466c359498387ae259680793468ad7126c24c80e306320f5c2b5493d83422d5c4038b4e8eb3315c2618c4484c7194c32b8eda8457098c11583732b961d643bcc325205d1d66115826306e61d6c1a885d50eb206ac7c883af0ef255940ca865126be35d23bcc3730c521ad23acc3732b960b244db862c8be73154621934918990c2e291937c85cb38040aa82e50be5098e1158263186e2fa418584b90eb244cc8e985b7187230d40ec8a5f0a12068c4ed820118763b3456f47599e360c2e1318be9186e2594115830b0cb630d48158a5f187214240d187590b6e076410089db15be30ec1a991df20811d660d0897b1c4e3dfa185c26317d230dc1158c3d061620a43ef8c3514be120628483c1834614b2185d17922a22d34a6e8c3886133b8c76c4263861219bc32d826317de141c49e8bf10456)) (q (ReplayFast.packedGroup 6 0x10ac61c86910cce19fc40f875510421d2c389867b05a2581c680932d039e01148a384d5064e06e41eb84112256146424281f921491466333851921960d646e3820923264192242c6670cfe20843d78485251e46c40fc8a82890b199c33f88290fbe554c1e083bb94de29dc2008a5e8373340432e85530af2121489286530a5e19349a389cd01920eec86583e70372554c3c086b7241e21aa242c579224a14bc242934686c355ec6fd84f485ef11ac9a9416998720054073c6670cfe20843a58d0101c6454cb0340159872156c07380152015039e2ad8667085630e433f882b0efa20a43ef881f0f72209c3fb86910cf60d8449e935502d24a3c5498a8101ce119c17b934709aa218c2ec861b064e44ea0b4c67b18fa31ac53a91e72af60d6c2898515108a37bc0b48d4718e90d863338f9481f30d8407c82fe8ab7156c3648667187219fc410874b002a4a0485a46c98ab6199c2158c390cfe20a43ef88210e661b24b039605077e222cabd8b010a26145444b8b0a8e671a4433386031ec22d5449746c98cce19fc40f875510421d2cb03873306b61b22399d281158d156e61c8bf10856156c32f8667187219fc40f875510421d2c04a85110e661b241ad8a0317a91cce24086670cfe207c3aa88210e961b24501835b148d156e61c86670cfe20843a586910c06156c3994c2186b621340ae95ea97e30054567cacf1d2e326a567c4c5012929361eb806a9307255cb0d8acf2b8525963fb859291171a447d6442b987245ac215888b0cce19f440f87b9104e1fdc410874b2402073c8a3896510a62fa45fc9151180125965268a51149e0bdc52c488b885630e4333916b0cfa453c410442b9872199c8b5867d104245dc61c866722d61444348842b0d36260c60e8a5711162fc2215cc390cce45ac33e88210a221a4440289831842302c5f8842b28f246da215c6670cfa209c3cd8691184a259420083d7085545de71891771a2b1a4468a5177983a2ffc6b38a568f130f5c8d1447194fe141464840158cce19fc410874b1a02581c022881f0eaa0b4499687fd0d22180c299938d131a074c8bb8efb125e204cb0c850507761afc00a84710f1213141f05177808a19fc41087fd0d2214cc9c6898d03a6204c06483bb25924b3a8b3c1df0af12b2e61c86c925022b2a8abcfd7190d275684785330c0607644ea46c98cce4804364820d28a5454629a9150a2a7073cb16515183f210042c9514f8e9645369008ef91a01452e96682fe9d13106c74442f788ce199c29a8fbb0802164c17b89b2a287119c7dd4965984a14d44b24fad8c0a585a2adc92f09fe156a7c2c5350c16100c2c74ef9839e038cb16496590421d2c40f900f26a512ce20084b28abf1004897455b93220f5c2ad896486eb0c7c1ba414b8052052a1bfc37f0abd318e1b98c628b8f171c7d64ee38cc63e12259c4c30965168e1a985a2878f0f1c77c4dc18a1e37026f4c5431dc50cfe19f8de89b5311d46d447f18d2250da37ec6930fe11b0633586c08be3019c37e45998c0e16620bfc5010be105160bf81449b2300ac6c84d2b8b9e34aa12ac2b704a914760bd851c8f83143c3e04a01940256aa88ec695289d0d8e3018362a22f181ca72423da44a08f27e7d3ff1f9d2b2e1ad8aca93071a0c410874b0fce1a442998983202d098e32782629d73454c8ad841b1d713a568a28e950836450a889cc810a1229e2887c5010a122a2a881d1030a16140c517510396be141451548819102331277ac38507063bd2879c6950d222cda83acc9b0a122a02440c509153914f6523850917a914ee1c1862281db1d4c94040e78cce1a0441087af110a220453a8a8120ea119c8d880ed01ce4d1c29e853b291943ae97a84c909862d720b6c13f02d943a6071806aa16b479458950a5a14a141c2858a94a14b31fc2848a76a13303ac4d4508f96fa1424519507594ea26a454050738cca199c5b7413d827a033c09d505d8ca6195432680e120ab06640cb86b2a09b199c3318b84a097053c82184fb208b195cab25043829e13f20a5c3530062006c7e78fa50472052c05a5041804e13ea689c6a31a25402e8da900a9fbf143c6b94c518cc631427d0cb7f09922d927a2cf4516c214245154b87970e2ad43018ab8970f18143038b869f1f287482e4f7fa3062bd43028c86927b588c49e8c7c9efb1a543488be298a319943338b70987330e46978c509873172c4548c389ecb142c07592bc9e9f11a44574f478cf63c6a61cc8310b8230e2424c849271d1466a15945285cb06541724481899a45e441487df0901122628c863909113d1628592dc9e6302cc2914f1987de15ea69ecc511a5e34f2771c3eb0ae9391ea0b8e469d8319dc7fa4df78a7e51ac1e1931a9a7b37dc0108c511fc20e1c33b865d1a7a15c402e83eb1f7e196475d83870cee16dc3598ec108fa00bc48c951e9d830084731c521016934f61c380211d760e1c0108fe10cee1acc2db8d3d0332398a6fbcc510b6e15dc6fb8105004231447f085b70a8a246432a83870cee0c7475dc38901693a4634a8691173d398e01080b4870f0e1c30e94229cc30fbc2ba4e47840a0a8c1404e139c26122270bd56d0af64dcc7484919840a54bc48c4107820e0c4a709c64108d2119c7a78a7c9873315c53491871871379e32a8de69a7b15ec2ba86550c9a151469e831c9bef) (q (ReplayFast.packedGroup 6 0x442629a92b2a1a7434c42950f18d2a290a143c35304820a1a874c195016942d60ea960687170e2ca2c50a1a82e52a2832c217217d042633b8108a0c318944f65053a94a48327fed0211e293f2615f8b109db728246bb4ca58c363b6a572c38915c904261c4810906390c2e30b86750a8e0c2a3fdc7fb20010b6616c95de916f08a4a0788b70fe1279e57a8af115ee279c65244898992122268bcd171d313eb6a05888c8c470de43114d179a2e49aa3cbc4b90f2d3e8621992ee9f2b075c4cc4f6b81c61cca7b4c1a30eb93d8e59f88c1164d24e649c8b750cd22e3249cc66b0cda32aa399c9390e653d866568ccd0976323a54bc207152e06ea7acccc7153e068c6144f5789762da20e3c2072722071c47c4ebda71e21bc25c8ebc9ea7100468445178346145a77cc6930d2a2b0a750c12f026201a274eca1b142e45b450c4169a21e05a26d1caa50a123332037c06f1b453a5e647850b15493a56290814d2a2d3a3e64c8e0919693a3615b91149d1731c464684011879203630b880d26bd3a1e6538c891c12331a5f8cbf119a13a0e94d92cb23ad39963498695172d39266558cd7991a12ec66543c19dda569c000420b8416335c1e04e4586b62b32375c6950d222f9a0f6c6eb03da1ac2721c15703260654359480da6061aba1e4c3c9101937ee00c8def805a0fdcabb4db1a5961aba64fd44d193d351e29885909a07340c285850515e101be30f867500de1c9c3584d178cc6199c7d04d03942a140c50c4ca58a6220fa64fc8d715d1321e059824b068f0d1c0c9834c984b309474a4c3b9502100454d4c25984a3a342109140984b109c20c8e8e97e32f841148b1e97673c4c27c49a39c52268c83049d58cae2752240c92f0901268e20d9062888300c42868441291d261e4c389a313e212ec4e045ff887a17fa0dcc1b911a50a8e151801093db3a74722916113d901a603488aa96ab0dbcaa64b2f817652d420d8eed00022cbc0af8f56965f3da420d8f6a95b700c41fb4acb849e0a12563c5c9163d0ece2a285788047008c1d94a97a722167c4444a9399d6255c6794a778a22115a2c1ca770b0616148984a77a18e160486847458e8a525c724821321291d1685f874520f9297e02d83f68047404c0114a5b883643920dcca5b042606e252dd0f11eb24422515cc5126d909b6136949094273d8c80049ed9c8a3a824eac65507a922e62e78e42912f44c48688585227d218e4318c47187612ec62c486390c63d4c25e8c9e90c73a1c64048458e560892412c7571a891cee96c867e8e6758b44ab83ef0a2255ac9f480550016586c04e46ed952a14146584549a7821524811451b8cc6199460641398cca22e200ac01502722e0451b8b490a36130c5b9451b8346142461c851b0d05156eafc8a0e87830ac43584139802a45a41e08139002a3d1461c801507de155c0e7855b14621cec28280e300d62dda2adc5090a0228bc874873a8aaf255cb16938501e203cc8104519a4ba2cba1e0c139002a30e48b489d48273155c28c8015187204e45b08b6d142628c209cc13916ba359c51641398ab643ac34188290fbe207c3dc88210f5e19ec1e08a131766119c8d880e307ae13b41938a351f760ba426a8a292142100409c80f7136517662879432878343ac1e08a2a8ab72cf46b38a268aaf00548b480150a32255c1f785110d2230e474c86050ab6155c559455b9872005434188290fbe1a4428c8e990c0a156c55483c1141d156e61c895707de14442abd61b0aae038c07880f3204256449c245578bb227b228cc0150d2230e428c855716fa180c9da926a8aaf133404a4519802a1a4461c8e990c062d145be868310521f7c1e08a3289034d645b14319a226141c2858a96802b005418c84810cce30e433f82d11d6e038c410874b2402073c9408b171442359cb168af88903005418c85190aae30e433396070cfe20843a58481153a2c744408cc50346214c4ac8c8704be24bc65294d10dda3f22240cc392bf22c5c510848115d5155e3338c390cfe20843a5881f0eaa2b2a28cc015184e005418c855515b512263d785568633199c00a8c39063219fc415877d10421c4cb0381cf05a23adc4228863091203ac64091e712b20d641ad82b7177a0d4c144808d013636c409f94591f4a1954a3344898cce005461c83190cfe207c3aa88210f5e1d7cb0381cf05a23adc422886314f22a5c28384c90912292434a835b109a414c28c855b2295122600a884510c629e454b84c90a0e30e4333867f10421ebcb0381cf09121a5c399448986a60054422886314f22a5c26485070cce30e433f88210f5e581c0e7867b104a12241eb85790caa151429f8aa11a060c9c0fc8d6e86330054422886305a2199c61c831914b5218e16886671872260c25c8eb71df22642422c01505a2199c61c88450cfe3adc410874b112e218c0759156912f218c1688667187219fc410875f1d6e40ec04a905b1a2e12045ec48639872199c33f88210e963f5c54e4845908a309a18cc319180521163338c391ffa19fa399c5191509123631e848c8a33119c28c91b08d9358b41f7961b0bb30784005455b899211a49b58519a68e0f5c2978578890b01e4728433f8ca256bc19f86b082d332bc2828a92802b05a400a8c392c0e073c25c8ed71e8d10ae26684c5193906e67418e8b0bca39920b4c169002a) (ReplayFast.packedGroup 6 0x3aba6e8ccf30939372e6a48fa723ad3716720909a9b4b014c42442e185c2471a6cad24505e135de863845f219935ae33491cc9a97552ca9791d69a631a8c13f84569a4355b401a81e11be5337e2a29166979b194c6908cf296bf143c82f4b178a16426228bc6930a2d13be32e86770c2e4d7c48586af26f60e241c0959309de148a50cc5cd14311fc629a87f0962b19e427685cd228e37dc02e9154961319dc9af890b070246f255ec54129990fb623993a5157a0fb47df8cde95ff352c208857495d311cc286854115d211041a08fbe80bf07ac92a805e95af0814a528148957f0fac1f98fbe956749941894a9386a64a52533c4b906c12956ae982290fca1fec92486091b964baa520caa501d6323a51bcc8d01d62a8a517cf6724e90b7e16f867914cd289e57d80eb1445286633c90051bfa3712398c3550e611d663ac8af30a16286a507ca6518822ea45498c3493cf148c7e0473787ba1cda182c2dd06da584c18247b39d9e0a1239bc4010cd246c48e687b30a261fdc39b86ae92e7015404e496788ce19a44c54963a582103c22b480b8286202c25446318cee18c2497c2dd07024da2426c4c11c65212604e8a769027057493b47598a0e258a39bc6091a21152632f84730e6e152480a8d6b1bc5152632f84730e6e0d9c16e8548885710ac3ac48118dca278239bc65f08e637046b58de31b2909d628885ff07d210f413a84568d87185c9af8a6b0d5d041e1c481068c630e046e845eb811239a22adccf312cd12fe9db80b489130e5c6ac446f885e17ec1238034880f42ec6d2439780663ac21b7c43f109108ce3038f9483ff0d541cb40c98c6203220eec60703b646020e9cda908e60d9c08c40f986a60904203809b0bfe02147d88ef51f9d03261b780150cf6154c244942d01920d4c6dc839d070a3b6a064c36f002a08ec30b848904a2175c4d38c510ab619fc410882910561d2c3af87df0efa20442f582d11a02581c0ee81d30192308448a84c32281032633f881f0eaa4cb4410875f097e03e4280926b0ab2204c064846b08de290443886c322e2562439b823281f3290c53e9171109a562407c8233018e07fa2f5c36f002a08ec4d38c510c2e156c33f882b0efa20a43ef881f0bd645a448a45eb944a28b45178a3508d617aa408c36f002a08ec4d38c510c2e156c33f88210f8e1d2c7eb8b411ec6289a2adcc5106de0054a8c855b0cfe3adc410881f0ebe20444978c21179a2f0c5eb86931f6924be25f8a89152a3ed453f481196622dfc9ee85eb8a62563a2adce6515ae2e645a18a551826307c60481430a6211ac40890830f9a144c272843305390e7e203839f01363ec2244c36f002a08ec4d395f90ab6122433f455b8aa602542ad84cd2761156e1b78015047617ac349855a8bd720ac3be88290fbe2c2450c891515a9156e415877d10521f7c41087c7103e0dbc00a823b0ab617ac48a8a19141e287c74e8a170a624d4c26e93488bd72aa456a8ad915a60b4429887ba847750b430b823b299a194c32685eb26bd191e33d85d486df0dbc318c5c50bef154c04a45f392e63ffa244c6650cce1224557436f86de180cae2436f86de0c1c1b78cd50bee17cc41045f79fd21a0a2f9c36f19aa1d2c2f98fd722fd17ce3a58fd7146d12fe34990f0872f143c21f91df0c92191c27b9339299a06541cb436f86de12fcafc8ab903b2581a25fce0b011e144411d85b10c2e193c32686610cea17e42fd82271f961cd428984bf22f61114675831b0972038c8db8ec51589156e58a8ab315fe3ed458444bf8cf6154c2fb82b71aed12260ed86070c610dbe1b791132bf212fc510436f86de1224afc84bf95f2359c58b44898aa61224333823b1f2e57e42f984bf1dbe19f455f89e7104112267a2823b16be1a4c87585f31dbe45e46988b6486df154c1b78f8f2b9a28821b7c55b04763e5c33395f90cfe3be45088a151432286c4108489125d0d261aa90131b3235e411c84530d4a0dbc3258f9113e60d228bfc3551702359c4f18b668b47180cb0b41c3887e070c2d186530bd545ee8bd85010a0a286a8bdcb090a1228628bcca0f1dbe2ab25afcb5f16ee359c5175177806205528b5c5131a311a661718698a2c3130c48a515785ba0e7e9b491fd073d453e07582f10ac243d28a5c3812249408e2a39022861740149c8830a9f6b14c417b4f85979a01ac5db4ce59f6a18bc31d8eb695270b4c4bb46998a9e3392220c47308810cfe1f78a928393072419f454b8cd23e12161c699058504261708108839b152c0e645ff8a9a17fa00bc475002d374e6d48dd29db3141476c47bb8d261eea130c69b04c13b061bb8ec085b70b6c8c445b1a85a16c24bbc50b12ed202e075880a808705d402150bb8836367a240c4811d3142862658ede9b7309046dc8df0a0b70c7c1b682349ffb0c7c18240ed81da1fba720ce41083642721d5c35105920dbc1d54d1f810e022c27d438b8716428468f4cdf8cba196466f849a87eb19dc32e82dd125a44341bf852308e642ec57493451ffa150c1fa914a989b416c626514b9bc601aa8a0cbc3099a2e9289fc6950d222ef289dc4672b1d44c6850831ca24b185ca1142dfa10e4624a0b8fdb0625073616f81cc9fcf0d441b683aa8e630ddc33b87309dbf03ac7f38edf0cf9445607594ed10a5444e1a8837302a5443e94091ff1d65)))) (q (q (ReplayFast.packedGroup 6 0x7543bb874b263a4a04178863b171a038c9c98ccf09de1cca0ffc2d105f9058e08a8c2d02c62e341ad8aa31996068c7b48393027e050c3bb877b197e1d2c3ef925f01c63af451b41638452334c0b18a0b070e332c2b28603199e07fc4c18733016a155c0949405020d07fe6468a3703fd159608a8ccb154630b434a809706b243fc2898cab109a3192114d12506b219dc08a8c2d1546185c66586af0346144c1c984ab0eee1dec0a1874b0fbe32fc92f957b01c6480c51b416382c6333ca88925d0e9e1d043f58b230c0e0ca408a8c2d1c4e445c66982270c2e23e4297864d0aca4d7c35785b718aa066c9ed88fc82c72c8c1698115185a389c98e8cd30e92185c4859249044e4bac8b8835928462e3208ac22917ca0dcc0b18f9106aa06ac11a8121025616942db82cb04522f9408a8b8d141618944288cd329be333c32e80b524ae08e414245a582c60b2c1148be5022a57644558e0b146d0db60a580b502aa08e4756422982c60d5411489e3191908a655180eb199607fe4708caa82c707fc7058be5154604545c68229199e332c0b18cbf0286319465584c1283508a60ff8e0b07de278c11487732612036c31288891af646ba114c229011a07fc1f78a7714161ccc86c8fcb1a5a04a40918fb8845307fc7058be51546332c2848b23022a2e341148ccf0aae32ac0e7928106da1d3c66987410c0a5512114c1ff1c162f946658b23154604545c68163197e050c1148cd30b62185c655864d0bf649dc11387cb0e82360a114c22905b225546c141639646181c2888163091b08ec66941ff991a2a8c5918115171a0b446558e4903fd09b63da848c83ff07544bb4163964608a416884730a66544441b87610ffe17cc16c4115954609b45f2811506aa058c65f89e3191a28dc2348e671c9e28f42928cca82c704540b18a0b03fd04561368be505a62acc667816315462c8ca88860724ba1d249248115044e37f42d9832d027e050c1ac8cbf25a6193c32b8ff4822b058c1368be519ae32fc2d28835022a10fc09f931f0caa19342fe880f06b238aa66bc26d17ca2a8c282911c9567058c551826d17ca0c4c655836d95460db41eb83ef191a335c10e436d9546036c3b981cf197e49740a1846b0e9216cc8ea82271f4213920b1caa306ee058a189c5091995058e66981631fde2c8a0b1c26d17ca181411481d5223a16cc92e8163256d0b7e797838703923f0444681ed063a06640de8ecf1af109b618f908706da0d44a0b8ab31ffa0eb484394171fce09b41b68313022e044c16f952d271e3922778c0bd244136fe6df9132990f30cc0758a62989328e40758b6890c314bc2ba4611a9e6024a070c6530caa03821b5c29f08c618441b543ada10e0b74122886123120eac0a780b487570db418f82de83130c7c1a882dd10c246241b683ad03120eaa623c1e51ad231160ec8c4383aa2c7a620c0310066321a006c7a9001930c69b1892a97d71a749d6926a860b19cc190830523e90a1e2a0828701b52e9616881f91f124a0247dc53f0b9e19c498d88fb0562467c7d44b4f83f22c2694082bf24cd2b863d7874b1df625a6285914e87eb0fd45f58969169e373430483770cee3e6462284cf188e14d45848235117a2b842f48ba496130fd45f58969063e2d3a2f4c6050bd125a65848c4912d22b847cc910f18892c262fb8c4307ea2fac530c5d3187d25a61fa8beb19aa25a46248a611882359c7af8c3092d30fd45f585f7188625a4584837b136e3f42584c3f517d60b2c1aa83af1cd22d7ca7443f58bee310c4b48b0907ea2b847788c311ebe31242e98d2c9ebf17dc6218f99188a3acc410874b13c61ccc1a980e31f693bc662083f515c217dc6218a6101d63e6462289690346359c624866f1fa2174c30e868b226655b410292f3025204bc7af81f9169d0fd65848c4707ea2e94713c2bf04cd0fd67138b09188e18140d08a6107ea30c40ea8ef087eb2c242fb83f51885389e5848c470c0a17dc621838d0342005462485d314c231040d18e269f6b497c5d24b098c2e17dc6218889044e3e6462289691fa231245848ba505a63acc7718821169e1d7cae79422961317dc62189691fa231244448f99188a190c1238ae11612443c5a74f9992d23f8404a426783aa099a71fce3f2126107c84a423d83c208f27b3c4011cad3cfe0628f3e9cfb39f48618217224128167d8834e837f0d5c502834e81b306fc06c4f63a7e218b276dccdd00d222ac699804125da36d272bcedb1df23aac10a8e569df3087c7cc4edba23239cc10b90bc9cdf442c737821f042e42e2737ce6f042a394a762d231242215e275bc0670106116491c47278b3e1c9a57ac1d515e938be65f81f916f538b620a89ec9a4f38b420c84271c5d09d60ef851104ea378c3644309861252da1b8c413171a2d6c2e18b7508020d54193912f0baa0dc413c8d3f2202431c91882131d010dc65ad8b7506aa0c9c8a38b8d0b8610042099147213a44bc1b890c7040e37dc2288cde86e30834315910084e30d4c32e81c30a82190c1208d270bfe3f3c7d8938104e245f41b84eb1987219fa757c59d082536fe2e980948f171be43c584af08be36fc4214e9da94a0702734c18d031e3c8a560c35b15811c9e8eb8727253538b683484211c5939963148fd89c83085473b4df7a722371c1414adb80362b6a643cc8702aa) (q (ReplayFast.packedGroup 6 0x394421090c70822451c1df47ab8f5616b23e5c06300b63ddc02080930bc605141458a6b21851eae02d8f770082049a2dcc5b908250f2e02d8f7702ca01047ee80c502ee05d41e586f501de269405386db09761dfca0d8dad08533db486343cb80b63ddc36f89a482eb016c7bb95872bee1bea021c433088a11240ba90c51e2e1b7c37086dd00fa02e491587230086409496083ca8087016c7bb84b9018e355c02193431aa610a21e5cd5d07951c26ac38fdc8797431c033805b1eee43346bb817b0bee1b9caa8828b1fba064481342b380b63ddc0ae80c721964b3c3d3417580b63ddc2248147934a3c5a007d02700b63ddc38492bb001e42dc7a682a519b5003e02d8f77018e05d4384814709ae409c15990d10d9a430c155800f0796431a007c17500fe019c230800e85670a9c15990b70d9a430a3d3c44521891d660cf805b097204da395d2c1218d1b3606092ae8cf325ac90e92ce8c1f031442145f7894612bc21490ca8be704b4728403f807e03fa2d6d2111ca112968688293216d0c0e60685bd1815049e6ce80b7107904369218dbc80b70c0c02d8123209d016e18181271ca202f402d90c5007e043407a919f218e23941db8077079f1b4c3c183e2876b112478b4303821a432c8ca8f1a80b7043402d81b0821f07940d240cf8ba6527a02dc10d15b6033c7ee840f218e016c6b6810f2196135433795210ada1a2a087c4a707ea107c087413b88a23c5a087d1911ca10436181810d218e103c6b68ceb0c9e195c1e7410d8606005c865810d218a4e941da410d8606432c1f7810d021e394420f8094823f107c2d6410d821a0c0c908813a821b0c0c86584a508a2111478b90c9023e04347288fdd083e129c2d6d2ab1b39129686590c5274a466c307810d219a40947ee84a50f5625aa181c497218a049c728847f0246413c181842711ca433c8cf84130b9a18ac1cb81a4876b467c863841707ea129c2518fdd219a06642914303817a00fc03b86d30f060c0c1f090c7076a467a2d2c629216d166631290d08acb103c8634489a872122227ac9b520490f8e2fb83e2891b1b546ce448382ee10a608d8fdc81971094214841f218a433c06590c6885b4a7c3d343198376526a16bc66f25364c0c358426ba4264cf423e422f8a4226da106c74b2475059e339951a81bf13fc06f893d286621b47f090a51062059c7a281f90b8608341a983510eb22c24718420d90da037c49e8fe1214a13fc7cb94331062170c0b38f4503f208ec18c85350cd628fc16b84010b261fcc3fc874b0d9a4a04ad6875906aa38c206fc86d02ce032406f902b214a13fc96b869b041a1d641a981fd147d08360b38f4505a221b406480df205642947cb823b063216f46c44167841a24f427f816725ae589406f420d89fe50cc0b3c1670b6e34f497980de82cf08340b3822f214a09ac3ac82d70cd20d4c51f82d30d36237c49e883108024be406f8f1b1f8e0864216420d90da08bc852826b0eb20b5c3348353147e3e5c1eb8483127a1dcc4188319080214d4106925d0e9e1d4c3fb882b0b1e3acc3048fd101bd083611790a507ae3e5c241893d0ee60c6429a82d7106210040b38669041a4be42c980df0fee209c7594483845e4294135875906a628fc34d88de85af0b5c283850b14fd0b5e537850918d1059e135875906a628fc169848d045e429416b81d9127a13d492f85650efa0e441ca835902ce508c304861725f220c418c80df02723eec2418a6e8acb0b5c0ec893d045e169485244f585ae076449e822f214a1d4c2d242d784d61d641a98a3f091a3e5c92e874b0eee19dc1c883590d621acc290886d136d09ae246822f214a0afc0ea826b127a14c42de8dc90b321fbc3a9931d05e20b5c27a426b845e429413588210ac909ae11790a5091a075415f869b0e7a1d2c135931d05e20b5c27a85a59056159675992f901bd13d63be943d24e605e43718507014d12361178e3106aa0d4451f82d30eb2429498e874f0ea61fac4158dc91d6624f46a180de845f08bc69b8e30845f3e5c1178979063108be246822f0eb20d4c51f82d309ea24f429f85ac89eb07644548d8c891b08bc3ac8353147e0b4c06f96251a7a24f478d91bf1f8d08be33c8251071a0d5c246869b127a571406f822f057e20ec39587772a760e440f783591e5912361288b14886312f4a534313a67205c6a2f8f1282c700546178b8f06b62f9a08ac31302e2058c5f28115045309044854115845228dc08a8c2d1546332c0d1817106263234285816317ca0d4c21881cf03c20bc43a8874b0e321ddc7d784f5072a0e4c046813f056e0d64142945d1f4a505c19380f51eee48c41098ddc886308a451b8115185a2a8c66581a302e23234285816317ca0d4c63284c7091a1edc3f18431091652b465f84650a26143caf6448d83461df438d83951d1a3eba189cccf19962a8c1148c8d0a1605c408a8c2d02c62f9451b831319a624bc5c6885310f61d4415b87191de602347d74313845228dc08a8c2d1546332c0d18c8d0a1605c40b18be50d22180c04b94931c960d645c6813f28b908a60b8816320762f920b8caa306262c8c08a8c2d154608a451b848d0aca3fac0b887150e3245d48e1877b05e2097c1ca4565954604542b28c2c891b1a4c348848d197d08a608a8c2d15462c8c11492730acb068c66542299646) (ReplayFast.packedGroup 6 0x16c7bb800d218a011c00790c9017a3f7407d8e51021a431c472880e821b0a2c8cf841307ea00b4213930d219e430c2ce829f21a103ee05e8fdd05160034862805b1eee03ec0639025010e064440e90c707ea105c08640fb817a3f7407790b701f642c414c85e081f702f47ee80ef216e0a2c00690c50012016c7bb80890c52434414f90c3032e207486380fb0cf2043608d90ca81f7016c7bb81652c2a3c5a077c291051a0a4c86190b121a2022497b40bd80b63ddcac380bd1ca205d40d240bd8b421b5c050800d218a4a34054d0cf008718ac31284a4801b067c02d800d242204ca006d211001a409402184d71fb5010e07d92111ca202a4867800d204a02f4030800f2192002422d817b0106103c86380ef0802010c93087d30c4a184c86840efa42200348128043001e43249088e51017a0184004845b02f6020c37787d50a3d010e0c88087008502a62108564801b394405e805b1eee00ec030800d001e4324004845b02f6020c26d824d0dfe1c1437080a90e3a0a2c0d3838d057a42dc31582cd021a09440488f168197046c7284043851602d2006c05b1eee059409d4009a19a010c00790c900121164863845d21a20034865805b1eee103c8628487007e0664209919f1d5e1a3c018944b219e30f469e810a807f016c0cf8136801b432c20790c508460032004c03f21a2010c86580090196394407780ffa4224312077c03f21a2010c8658009082e108c863800d9d5e433a004c03f21a2003486181790086432c866800f2192020c02d8f770012394401d80bd01fe0acc36b82970e4637d413d81951e2e40940ae86f304e5002601f90d1001a430c02190cd033e016c1538009028e0a5c6fa8199026d002602190cb00b63ddc031800900ce3f74863840f218a121c07742a7818216920a3d0cd007e434400690c302f2003c864808300b63ddc93087e10d8a1c7413d8f17010a012c0a3815d013a40941288195016a0a9c16290b6828f05e400790c901061f8438e814684f705e402d8f7702ca051e36685a4807f00348618179001e4324041805b1eee0a7c01f90c504f63c5c02080b9028e16b4159c0610565051e01f90c50086432c1af81471ca10d7e13d8f1700b63ddc0b280b9007e431400690c3053e05e400790c90106103c86380670dce1b7491887f91b690ace90c80fe84f700fc139c451218900fe00690c3053e05e402190cb001e4324041805b1eee121c01f8e5104e6002437181a481df003c86483b900b63ddc02383e10f021e1c3bf86f7086a03bc26b815d1fb64092139c00f2192020c02190cb001a430c0bc829f007e394402d8f7700f23c5c05c95f70dcd00fe0308425017a486401f400d8086432c00790c900b63ddc13990c5008e121c1dc800d1ca21094b05803e801b016c7bb8043219609cc8628487219a003486889531c423c5c04386e3018e4092006c05b1eee09cc8628047219a066c7a590b1033e0a640068e1d010e0214812827b1e2e21042f1400d801e432485885e5218a42dc9189077277e003439c42738b5a010c86580fb028f107c2b240fb80b63ddc2288f1702ca1eaa021c0fb219a003c8648043218e1164033808300b63ddc0a390c511ca106424190cf0c56189485b90d101820a4c37386dd134a069603c8f16828f433407d800f2192010c86383bd08b212e402d8f77089e114478b80b902ca269436f86db0dea48ac3bf8437028e120c08d80a71fba0f2cac384ad0f9623ac6f54147801e35b47288421219e18ac31286a5034a234c02e857304e6231a07dd0cd00b63ddc07d82b31ca200ec05e80770da61b7422881468567484407dc0fb035302e405e84851e2d03ee00790c90086431c22c83bd218a06a438f86fb0da6016c7bb804700ce020c03b8e5109061b9c145811b1fba031407d82b3010a02d45358195218640941af924e8567016c7bb90c5008e003c8648043218e11641de81a90da601dc728811b1fba3c5c0b283cb10ce1f2a0d4c78300b63ddc02383e28087016c8cf84130b72143c6b194ef09a9003e96084491e2e06a4827805b1eee059422290c5008e003c0218e5111ca049a0d4c3b5088a003c09681a9258223920d4c05b001e11147bb81a9204a05840968e51218a011c09341a980fa003c02d8f77022e3f74062960f219a06144f9828b2582431c6bb84af0f1e02dc2f94187908612bc381879525f50296063815d1bc24aea007c3b5014a413c0d490cd001e3574812400f814a413c0d490cd00b63ddc0b290cb0eb2066400786f50565003e390800e814b432c02d8f77014a394405b8187204a058437987a6830f029421981872c1e4332052d2c10f4e431c86581131fba129c02d8f77076e105c37c80a528aa433c230859887cb044c7ee40a5a18e0edc02d8f77090e019c020807d018a129c29290cd031e1be4a2a8409014a160caa892df1bea1bec38182d521621e0c3e181b307ca1cfc26846f9890e0104a45878c8a4b26548d2896a8353016c7bb90cb017205ec0b285250352111439090c5246e25ac39541879ca202dc0c390c889eb016c7bb818b032213d48274187a196394402d8f77007635b42248447088a3c5c862842500ee049c368816502c21da437c904f204a26544f98f0f1fba0a2c1c6839b263e430c194818706d1203e95580768ff31eac83b825d216e094431590cf2422))) (q (ReplayFast.packedGroup 6 0x18240338c81131e38947f08c7f186a04e463440a78cee263c051c3870d85028663084ec813f0b2c1aa83771f8219dc1c384cf1f22063c16f87b280cf49ac3328c6880c70c94004406180c22ff44c780632226185c5db80671fc23f4463f8c830cc617040ea809e80cf01845fe8063099e2d84128898f18fa0324641902b18fe03b49b340639902263c0318c831872075403382d31b1a31f47f08c7f0cc6027e78d8ec880cf018c6418c3919021a440308bfd131e2edc1a883730eb631fc29a8067133e2d82033cc8300c22ff41b9875b18fe198c0ea92812aa62e944f5874f18d21fdc256859280c732040308bfd04a219bc0ea80630b6e174c63e94df16c20c8483c8a55176d018e0308c3f17f90186033806116c2018c5db835b0d2a037c9d440778ba625ea033c6051902181c63e806300c20afc5b08bb70d9e089c485406380c22d840318c830cce30d42e5867f00cb20843a5928080c7018c032860512f63202031c06300c22d8406f94fe80cb0afc0308b6104a216dc2e985d118fa31fcaa981d70e5e4d9a031c65b0d261a446398c810cde25ba030c063176e01848a58c8080c701846408251131e018c169931d0e9e1fac4bd902b0ba64d9c63f406380c232046418d3d06520944afc8c7d143231fc331867f10421d2ca9b40619c4e2edc348860500c219cc06f8323255a4eac3458c7f18fa16dc29a8f9480c3037c6418c3924d60e043ad866318fd016e8158dca809710942089090808f082433a801080871054b1794c4807f281c44b403b9cb6390475a400d815606540708034801300ec006919f079a104c01f90c50012394402d8427084a433c865831b017900ee006919f003e016c7bb80091ca235b401d95251b3a02fc78b90b708a64c0404e403b801e432401f90c50772016c7bb80091ca200ec1e7403f881e0032004c009209e04b49088009209e0f9486590c5246241dc02d8f77090e003c86483b9008e00fc0ec83e6807f016c7bb80c500c6003c86483b9008e020c3c081d10d6d003601f8009209e003400790c9218e0ef402d8f770226394408b803b2196047c20f8f17014611443c18929218900fe004904f001a062c863800f00b600fc86584a3219a06b48cd938f232a261c7e58043020a18c44cf83151755010e004904f0316003c9cf93bb267100fe004904f022e00368638009209e3f74006803f094e04b4865403f801a3f74863803f219a0024827805b1eee04b4865852501fd00fe863800f21920ef422c8fdd0086103401f86fb0f4210dc29a8dad09ae1c043b7800d0012413c0c780611bea42c403286ad2186012c812815519fa006c01883511f9d012e1c68609001e432402d8f771ade137419592c3278e19ac17a8f17266e012c6eb809c80c3431c00790c9077a11647ee8043081a00fc37d87a1086e14d46d687010ede003402d8f77018a019c0418d6f21a2234c306858b0bb648c483b80450d7206d403084d9204901960048e05209d0186033800f2192020c02d8f77018a0ef402286b9035e0024827818f08b21e8421b85d71b5a135c03090c3030606b41c683690652055a030c3432a9900fe00790c9218e3f741de8459001a016c7bb80c500ce002482780831086354caf990cd204a430c9189077008a00fc21b87a30d7a06cc7a890b0807f021c710800f1ada175c01f404380b63ddc062800f21920ef422c8d6d0f1a1e443d085a1086e210c6a995f30bae433481290c3010e388401fc8d302b60d0c3558fac801b3f74863800f2192016c7bb8e510076018401f800d12b900fe030803f1ca23f7400790c9218e116421090cf00b63ddc0628009209e003c86480831ada114422780431e2e02dc3c793fb03064094861839b1e1d018601f8e511fba003c86490c708b2002482784af219a018420084212336433c26b8625008636b421690d080c3431c004904f001e43248cd84d708a236b478b848d0f4500fe02d8f771ca200ec7ee80c5001e432486383bd08b2002482790c511ca061c866919b09ae36b43d1878507c500363c887950b421b6404f9550801300fc050800902f6003c864805b1eee02a40068f170172269405386df0db6145491580652b0e01840658fdc801b00fc050800d001205ec00790c900b63ddc07d90c703523adc03b922b01de239207dc0fb021901de050805b1eee00348628047001205ec00790c903523adc91b86d500ed02a6086800f2192003486283b900b63ddc004845b02763c5c07d90c72bce04da03bc07712ba02a472840fb801e35b407d413b87722694a79843481f7467c1e6801f0062114c07d41378142003c864800908b605ec041806703521b9a086c00f2192003486283b90012016c7bb902509b6093438787a90e0d03ee3948a03013903be08d85f70e1102f62e884d4807f003c864800d218a002402d8f77219602f481280ef09ae3f6c01f40efa196016c7bb800f2192002400690c5017a409422d83b9007e03bc3e8851c81df35b425193bb218e467c20983cd202a4c7a05ec0c702ba136c9678ddf0499028605e80a11ca210a4054c5f70011028600690c50142109c05440a1801a01c4145805b218a00240cf80a1218e467c01680b501f604ca050c05b1eee011c05080770da2003c864845b07f24c8c3c58fdd01de42dc3148583015103ee00790c90322342c27a40bd8142) (q (ReplayFast.packedGroup 6 0x2ea42e18b310cd607e4a8c81d90e7e2f6c7fd87570fe60bf4a3e8d4683c7386420c8e1a83af2aec7228adc83a3106c6d041bfa0de41ac20d8e36836b076465d41b385a62ce20adc15b157506be05589e7114906a61189384834b003c2214197936e1484803418b875a03220c3d10d002a51cc1b986270d6905ee63384011959057e0758f9c82a3244c42e414faab615da0a3cb6525022bda09ecd03216a440a09bcb5d25022bba08fc5350bd1045e3328ec880b7003c1ab403f9ec62222013d55f1239000e890903520ce43dc88380031e6900462c187dc801f045c287801103ca50cc11d800f004e410427b83391a45003e00881170a1e0794007803f0cba40dc02e81e3005638141f78ce1267a48446b989b7016a3f441c384d5028d003e2878011022e0794a19865d206e08ec909808b1aa20f4402d856f0b9a174c00782dd1185003e00a8d3f064e045409b81f9001d016e0288197037d01460de811e807f25cc22b40118476143c008865d206e50cc08b8051007e054419c805b004e348c27b405ba28e00540438df30ba60454193813703f200241038cd900b504de00a8b4b171e2aec51c8b83057e068c445925280b70c9c1048207232615149c28ef71cea04ca01fc50f0022197481b8051002a451c820805b064e045401f814f0ca619342a18137139a105409e8008829f451c287865d206e005402d8115064e15dc2bc83eb07e61054312813d001245bc1048d49015a281209ec20f1f8500fe008850f0cba40dc820805b0aae381401f405b8ba63c1c2bd8653088a4ce201fc50f2082004432e903700a200548a38327022a016c209813d0022143c32e903700a20c9c01f8ec4827b38a470a8dc31d02057c05f403fa28e143c67c84150cba40dc00a81150ca6193409b89cd001200fc3158f1b09aa3a8a02dc011228e143c32e9037002a045408b923d00b6385209bc6ad1b6d016e08b8011247a38a48a384131d0202fc0ae8ddd0f26135409e405180a2143c008805b2aee15ec1be86252845016e16e850f002250cc22283eb07e6016c9639339067a05449fb803480b7143c0089433088a0fac1f9805b022e193c32984f106fe364447783870495016e68f912909f613dc01a833d28bd01460089147282e23bc88691470cba38041c386770291004628780510b5205ec0a7843b004e354409b90371fbe062c02d801106fa27e2008c02707a200447028187254a086c31641878b6e11240d24011826e004432886711a920d3a008c0110546273415885d10c59016e0c5850f00a216a40a780270876354409b9037022e05ec0c3801500b631120c5cfdf00a216a40a78027087635440bd80b50316189431583830569069600a832703224064823418b8316065e3568e1d0c5906465528a9f29be28e20c5d3752a11061e0a780510b52009c21d8d5111dd05e6a3f834e82cb001c099414f80a205ec28781790166053c0b28a6b09f505ee287817482f302d429d80b500a216a408b83872a1219442d5866f12ea0c9c2e38015188a428a0bac019289a37ba0b2c14f257e410a0adc1d7171104de350864b06990146028843f004e148409b815b0b5654220adc0890169051e08581348277142c76f4137822e014421f811f048602247318026823f092c9f18f3880a3045c287811f0d4a40dc19d8337067a13ec99c864f08e611e409d84571c0a1c941fb801d00a204da09dc50f022e047c352833d09f64ce423d8473066e40dc91e8793013a00747028137826e18941568df5049606644bd8f3a826f4ce432786b0823f192428790430c8a192c3508089097d045e08b850f06a61a94a19901b2096047c11c80b4823f192c1a98ef51e65045e08b83530a1e13cc35283530c965594a2c8f4b0699045e2878d1f0386009c2878353235a13da086c5c3168d041661c898c81ff02749f440fb8346474434183591d7e20a2077cfcb23ad03b60fc80088197576467640bf950e100453640b7aab23d32053c40123f63cfc25b40678cc61cec2c840639fd23d82030c06118fa019c97c806280c3018403392f300c5018661a85c903b2154c03180670cb6018457980df0ba231fc0538c811c4a363480081fd0c821f945db91d514062a4c886813f09d602da053c0a700c72d84065955300c22bcc05f835500ce018c192800901c345bc6e38280819701845798067017e1744165862d0c2a320461a80cb18fa31846ed40cb96c21724a6f40bf80ce263c81580bf18fa2d840658ffb0ead032e05f8c7d17fa2d840308af318fe56b45db83530b7a0b440ec8d8501da32041ac8db8817f2ff45b0806115e603840e792010e921d540658c7f017e56b41a98bb681db31fcaa9889281c3019c2e98b61279e15ec63f95d9186a10447a98c688197019c4c7902a817f2ff463f806700c22bcc5b0866b2aa60b44900874f0e921fdc3aa95ad05fa2edc1ac91d70c1236e461a8c810b8635c2031cb612aa634fc03180679906019c5b0866700c22bcc0658c7d0cba02fc5db8a732656581c888867f039e20843af8c2117fa469c2878c73028616d49ae40cb9906019c06440bf80ce2d8464180bf039e30e4b0340bf80ce320c0308af3050e0d2400a40bd86aa50cc7c881ab136e1ac435a864f19ce111c99c919a816f5114639406780ce263c054c3871d76508a033c0a719021a446418d3d01be) (ReplayFast.packedGroup 6 0x152c778429980460284073832709a6260a11ec69516a60fd462b866b1a8a1d5c3a58f7324ba119c0e78f9300c1087601180a101ce0c9c11e800d2ada081c8998131043908f6356819b27b618b210ed1d70c5239ba006c0230142039c193956d040e19741ac82990af615d40e781e10caa19342a18689298a12e408e84d3025201847918513001a53a411e803d141e49743a487b9043a2dfc1ad8c1e843b0874a53835b16d90ab6a19845305090a661eb8359004602840738327043625ec8998f2301be018425c851305322dfc6648c9d05a21a4433691b108ce1edc4c587530a5e48040e78f0685330a6433582d11eca29fc8e684010342316414fc53512cd0a665b68eef1ad508765a18bef1ea63022073d56d040e0024073949f0305039e00a8d3b002a111498440a1804616dc2e985cd064e028466f82070012060c00a961d01b6073cb038b7f0cc619fc410874b05d609c4a8c40a18b9a174c1eb856d0ae6028400480e703072e0c0fc811481cf00549c2828700c200f4a41821d01d65034735911e814311446fb40238142008c07385cd0ba604545c1866b03f20b441ac82fd0eae1d2c54c835510a604864f1806081cf02842e985cd00462e0c08a81f905320a7c62d82cb20260d547c8812f024204ac54c943301ce03ac030818319be2f3424e41838ae611546bc40e79f0237647ba842504323dec2b98f6e8143404c1aa950d2ada37a46908c6128660acc98482cb06aa052c2298d1a8047028414f80e70562060c01182ad00c20acc7c8812f2906170498c90ec8567404c7e541838b6e0ac4073866303060d645189483286a514a0c1c2b101ce198c14f82cb046a3e440978121025628c4a418a650306155c3a284cb00c1060e1aa943305a221e42db82cb202609440f081df0ae650d46e8945306020184312844708a6060c98c90e7217e3c7c86e90ef08ba3cf2158c2b10566039a15ac1cf2b910ace2db866306aa278c03082a301d644445a942b181ce198c33d82cb2a1a182470b81cf055a018407582f10e9e1d4c3fb882b18c230e4984867d1fd235c4a0642ada02634b2073d01301ce0ab46968060855b54341658e17039e2dfc1688a9505d61d443da8b171939039e0738a94854f3b2401e40e798ae16dc5bf80e70547037c8508060853f34fc8b78d98853308d46a480088527576472f428d86421cc213dc5470c2a53344d34273873a009a121c609015108c631280a8844b18942fd42238c2e02a2110c65d0c2e083e46d937a830b19748d340e59bd23482053c6631b2900f61078bdb007a54e45d480a717ae16fc331867d103e1ee441387f70e5a20843d780e501be018448f8921178626a42008431236626cc1ec83df018a061411080c5123e248479f86fb0d720b547e34221880207e42ca82230442164c149846300ea14e435d40a7814e248c7f0420f814e174c1078bd725f2090a107cba90b8615f405385d301ca00f40308ba925e62f0c20984bd0802456489781311d56576477c83231662459490040e5807a01845d480e5097a2f0a072ca45039e03945ed820f014e2ea49e785c317ad083e0e78a4501ca2f6c05393cf007a018452280eb039e03945ed80a70ba6029ca3b803d01be018413d92bd06465462072c03d01be0184a9c8f1c807b029c01e81cf0aad00f61078bdb1752172c072827317ae198c33e88210e96029c01e8ded2c5900f601e820f17b62ea42e580e504e62f5c331867d10421d2c17880e3014e248c13a8732807b083c5ed8ba901ca08c41398bd7158a00f415b82bf173208c44918374807b172c331867d10421d2c562931d0c8218fc178881f0f72209c3fb872d05e62484110822503ee01d45e1840123f6163c25b8463030a00f2139d569014d08fe28886c88463083c5ed8ba90b9603940538b310cce19f4410874b04622f5c29f9149270908c6146820f814e174cab992f90462083a074ce6d0d0e39e2072c0a701ca2f6c97c80e517b6029c126820e81cb03945d440a7975209cc5ed80a701cb13145e140a797aa09cc5ed8ba90b8a1a0c41080a7041a2f52053cbd504e62f6c5d485c5148a03ac03085111786199433e882110762b140538b9906aa4812053cba917aa09cc5ed85c50192291407580610a22038c5e186650cfa207c3dc88210e96039407482f3123e248411f83d707b6403c7c2806b0d26141499a855d05aa1afc2d089a7014e2f5a11fcba917aa09cc5ed80c90b8a0a6452280eb00c2038c5e186650cfa208441d8ac50fce36a4491901717b20a7c5eb8547047e2b9c00d83f1013615240ac8eec847f185411f429f8b8a199433e88270f36458a14cc5c5148a03ac03080e31786199433e88210fce067c8e8835903b23f1c31f82cf0ace0f5c18d90090c9e04bcb09427397aa09cc9568ba917aa09cc5eb8673064625343468bc300c2037c25c8736852f076415f883b10890a361468bdb0b822cc40fc857d064e0054b03800903b22a5c5ea428d97b61704598828d216a2b12146cbdb166207e433385c101922f54a1a945306b2248c05e420f851a083c5ea428d97ae2cc42e98ba915fe2f0c20095d91a1109ee5eb8ba9224e2f0c208855e84e709cc2e48ba884e72cc4a6f8bd901922f6c139820f841e2f5a139c5d10c2a36ac6dd862c849b173c121c4ed1a560f0c118c8fb20ad086e2699132841f))))) (q (q (q (ReplayFast.packedGroup 6 0x34041c980e306b2134c79194e923360b521efc0f3051a07ec04183df129625148b687c92386134c4a6913311aa3f5c2e9894e87bf141414681fb00fe020c1ef89ab08d613943e491c309a6253489988f11fae174c4ee43df8a0a01fc041920f03461c4438c91d50ef6273c27141fb83f6048407983eb07860f7c07583db07ca246a1f5c1fb024203cc1f583df9312018449f83df0f8a483a1f5c07f00fa24ac1ed871511d2470c42943db80fe020c03e83da83f7037c090807f010621d443e886b0d2627d43e487cf0f9a470c3b388331bf2216c1e183f882df03cc03f807d10be24ac49f412182de03cc03f807d07d61024090890706a656dc49f892b01d607ea090c3eb02420a34204816f0cb603cc03f8083241e068c38a871b0e32470c3f1877b1a02214c1c980e306b23c8c289957b09724e3c4888a0309d613a4702900c82430a3420483eb02de01fc03e803d06a610343a8871912560482206cd0110a647dc030440982de0a3432d840d007a23c41a98408881b0a340b7865b081a1434501894d11a110361f5816f01e610344838911241e03ac38a87b11c12245a206c3eb051a196c079835314060fcc46a88dd241e03ac38a87b11c12238a204ca0307e74a54275910c87d70a340b7885b0cb628ea0b7c69502de21f46fc87610ece470c1f5886b01be1a741f983f990aa480443881cf0f62119c25d94e7236214bc2ac83d70af222121f9cdf90ec21ec4146807f01020c8c2d98871097646c42b083eda75622121f5c16f07ca038c6fc8761238608fca5b888482df0a340b791f707c905be0b7807f00fa0fac030416f82de4384907416f851a03cc03f807d1296217c2848df90eca1c64495816f23ee24fa1f5cc311bf10a36079895f113201fc4f7920f0e22475414683eb13ad0a3644c80f312be27bc9078711249237e414643eba4ee26fa1f3cd832756253a1f0d1cb2c5e110a1edc9f50f8a24aa079c0f307b60f844eb807f010601f444c83e71db211ac4df43e787b603cc1f089d70106067c1f3916d137d0f9e07983db07c21f243e791c30ece37e449a83731ffa240c9408f9111990f969c18df887c3527403d807f00fa0c9426983e1131240bc48d8df90eca1c641f1c92b10e90f8603d8325293a134c1ef87cf0ece37e481783df0f921ef43d88911122e243423485151b9e10c449288b906610f7e03f808313ea45b44c243db81e601fc04189ef138652744d5846b07b6134c06f84e523761f3c01e87671bf10f6e4d5846b00f601fc04184ff09ca1f3c3b38df90ef200f2146c00f126903ce03f807d07b603cc14689351bf21d8c3b287410e322264284892b02de2684071806b07be197c28691a711990f7e03e80811b060fbc4ff428d86a226fc44c807f00fa56dc4d080eb21b624aa079c28d07c614241f183e107be19bc904807f00fa2444075892b23b203ca1f0c66f07c10f8e33783df10b60f8619288bc87bf37e4169876123864c72146c66f00f60a341ef884e851b482c284807f00fa0f840b7828d0e290f86337807b01d622b41efc32506aa3ef2146c7b12386527425c807b1a020bb4320848b11ba0a3445640f38cde0c9445e890d122203cc48b43db93de0f6c5af88ba87b721f4a4e84b903aa0f6c03f807d01be0184075892b1faa1c521edc07f010214348dd85b300790f66a1686c287a3143c8d34239870608e47e7917706950f3e9428288866b03b448241e9866a07a21e6c01b005e4a621d9c205280a0eca1e5cd1d0d49085e8ac90e3042e3a9a1dec65b0cde531217bc69305ed0ee64db91d681ff141c3cf405787ee015c14440f3897a478a053c0a71e8d005e28880170e660fbc07993a501fd029e1dc80e3077a30e46268ce50c0612e45678ed71212073c053842a87730ee41de84b9187240243998c4d07ae468c9f243c38cee0d4c94a8381251244340ca8df50d610ef61dc83bd08e2131476143bd81be13fc25c8c39289a4e3c9d280e307ae313476391691e924f9476b83ed039e19846ca43b9899a130c1fa43b588e601ac22584fc873719bc499437da4ba00f20aec4a902ba497a1b4c02f0052126456d435f84fe2efa1a6ce0b07de4c2400a433b8a6208ca19cc81324e90cde69e867e863314c47eb81d90b7a3baa18ad4312b16037a187c0eb04db0764178830f04da1d42186c7e703b252e2180c1db0c0e447217ac4bd0e6d0b962a08e6085bf4e648d841bf9a4e06fa078c0f301e211047df8c9e85ab066409a9211094212743519044858b39a40d642639da23402093c64904c500e601c8126857b167c18c42b39a7e37da124c00f04910ac6281956e847f255c11f429992ae34b212fcc51127109761728cfc847b04a4750421d8cea32920fbc3ad0619039e0758469028628f444785de819f142412e825f24810286067809480471b940aa400d849a008c05080e7064e0874006821b0142327401189e500c2119c33791331e461c2c094819303ee15ec2ba81e120ba40820fbc06101be2dfc1eb911515290036050802301ce0c9c10e800d053201840fb86690cd62db20fbc03d047a104c073956d040e0ac40fb403f807e4dca158c69525361824158863d1ee62092158c5c30d8107de01e823d0d2a23b44788b6d1dde170c25e846722b643948ac8f7303ee04740988129025e1fcc4bd88952a6223648378b8101d6) (q (ReplayFast.packedGroup 6 0x139434d850504d2213a000c1dd0a220484011874b00020fc406d900f006210fc3e3873d00fe020c03e8081001500c6288874b07e2403c3e3873d00fe020c03e808114ee014c035800b8062360c45a800b109d00c603f808313922214005c50509c9000603d874b03ba070c090865f000200cc0188475085e10f42a683e907aa156c2d38412800301ec0ee805b0a22008c3af8df90f8e1f9c09085d700fe020c03e80d70c7e19041688035048e33cc033962d001607bc1eb8d3d0232027400082e90ace3c3477089c90bea0d0c2738f1106d63c2a04ec51100f6048401a8247001601fc041826508963d6c174901c80cf00d403d8121048e378a01ac2d10c7e048403d81cd013a365c06888d7006a4e1403381ef8406016a0e6c2d10c7e144402d807b2c5a07340f7844b0016019c101c0c911e907be041808121160ba47c541cd80fa020478282e90001019e02d8d3d024201ec01786990a9e073423781ef0662182403340d783ba048403d80d70ca633cc12388f90241035e0ee874b05da038cb1680230406027403f807d01ae3ba4132c33d13c5035e03d8121048e1d2c17680e325ce070c06b811d1ba5035e03d8121048e00d43a581c30cbe1c4c19e834301ae0994811867722610996079805b0192090e442920f13b9080e0ee85110e960bb4071849f08a201f404180811e4e1d2c17680e30a22111424f41c38cae0b3c17680e31b520d9c7d8402381e60774415877d0e96048403d82410bfe0e7c090835300f6070c1018241039e0bac1679381068e008a101c287039e0bc4071823e83bb1d7c090807b02de07746fc89110386080c13889928407016c0ee80c91a7a05bc415877d13121f1c3a5805b00fe020c10181cf05d6206c320869b09c907760b787c70e2601fc041807d13ea07741f142038242016c07983db22ae03220eec12100f6070c132416f8e2601fc03e82030e7a03cc03e80812a7d04860b7805b18720774090938c83bb016c0798c3913d2077434188210e26483c44841dd814e016a090c7ff104604820b7c05b01e60e3400a807b02de20843af87fd068a0cc4204838103ba090c1f24409868a0cc40b788210ffa016c079838d002a19dc61c94230c12029c1f2889101f627a21f2c08301020f921a2c16f10421d7c02d80f3071a005403d875b07023f841ef418986160cc2079c34500b603cc06488f50cce062475843f98b7e02521a2c18900b6062e03d818a835307642d940f380b634f40c480f3099e34dc05390290661062e7f08eb306610626079882103120d143af818b0c420fe43fe875f0e7a01f4040938d1b0606a20c5c7fd0ebe1c4c204938d0316016c064875f0ffa4e3426781dc84cb1d7c389807f00fa37e4132418b80b601fc03e818b112224ac4cd4409801e0f7a1fcce0b07bd0d161a2882087db480447a43458ffa1f1c3af805b068a0f7c9c681dd099e03221efcdf912490f6e3e3875f00fe020c1ef8df907b50f7e3af8df912210d1602d807f01060d441a2938d031627444fa89e313350d161a8807f010627244fa89e3132506261ef818906a2278c41083450e961c4c1f691490cba40dc2298d7887db01fc03e8855125623721f5c9bb03490d1602d867b06a2020c0408373222635d405389e309aa0d146f88d5d21f50d161a8865d206e444c6ba800f010601f41a28d7b18823e340d284551e810f9e45187c70e961cf403f808300fa02040e7826905d61a6c302864112621394a99843f12350f7e410875f07be1ff404180811b9a133c69b860903ba0cc41f2c5350bdd0f7e3af874b07be37e4451928111a10f7e32e87fd0ebe01fc0418081030a0b54329852f0c9a15047d681dd0bde18243578ce71b2e113481643db93ea246a16ac75f1bf21d2c389807f00fa234442d92011256073c9c28910851b08fc48842659256216a101c8ad1256213a0eecdf9126106a602d88c9031637e4451416f80b630e4090c0a70d0503ce42f807f010203cc09085b3120e05bc8a5895a82df05bc453808100fe04842d98907001e2524282869300b603cc69e860517d505be040807f024216cc483800f12920f6c81d893e8243252c0e7812103b2253a090c05b1ace155c49f40f380b6032400a88d5129e15044a5893b1ace13340d4893e80b7016c101816f01e6077446a8121114e0a3403e808125021d3c3a08d83129e174c14c420381e6016c0ee88d50242229ca7e871483bb016c0ee816f129a0a320eec28d06461c5c3a080f30242016c453828d00fa02041f3405b80b604840ee88bb241e1c543d8828d0406227c4a688ad1e5622c2101c12103ba016c45d920f0e2a470c146920110a63f5c0e788ad1f2622fa0eec1d5057e077402d807d010209943a18719241e0b5447841dd83aa04840ee81e5051a0484041807d06464ab484f8f092742112c91e8dc50129077697c828c80b70484146807d0102213c02d83df10aa0f940ea82030c760c8c06f81dd07d90f96079885f02420afc42743df81e6217c090884f05ab0b4403e8081057e0754101405b85aa21d4079812100b656da16ac87d051a01ec041902b0662219443881fb8a2a45b42358669080213047d94121810604840fd82d510ea21f4438916d0f9e1d9c6fc903b10b50b5614681fb024203cc1ef89c31292483c0d187150e221c648e192490ef637e448d83c311d2) (ReplayFast.packedGroup 6 0x100415f8afc8097062412180ff0176016c2a98c17161a076c0f28297057e01c484b908d0d0e3eac0258e3e8487172402d41898312148c8194189831208b621c90328313016c2e480bb03b202cc07f866f045a0e241c2880d03361fbc3a98188845b016c2e480bb03b2154c0f28e6901fe475c20986252092425c85590a7071e305c2008c0681ff02ec02d8553293a07940ec8d390b9203fc0558e6906f639941d88687064204c4aec95b9212d03fe05d89e701fd066e8008cbd1b922c3a07fcc632c620ee205dc0bb202603bc30e80b51cd203d61bd8f90817719bc121822d0176185c9af819b253502ee121902b01762a3454780ff0c060f141a981fd148502ee05d845100b6090c81580f5082602ec1e28353045a02cc03c84d3129a418416b40f581be090c815805b01ea0f742e4830e81eb037c132805a8177090c11681931cd240ac02d85530176095406f80ff01ea0f041ee826598f231dc2dd85ae81eb095407a93e90d463994408828881ff03fc02d425594ee134c86c40bb8176093e22792d681ff2a345448a8f14e216ec07f41938326065479140bb80b6090c81583d706a602ec34d961f049e142418486ec849f29f45468a890982158a05dc243045a19bc1a98e4307ae39a4815805b01762a3454785bb234502ee081805b0cde02ec30187890b6e16ec3448cb10f2e305a05dc05b0822306465e8cb3192e0bd420081a3098231e405d849720d9090e2a9808501160084a1689c5203621dc4e986a30a121e2422b422d816a19bca8483870735004e00994a5049d08463158282840708447ec41f590a603ac7e641ef80121a1c87241c38b862d3a02dc05b03850776aeb9472839b32d44658c1a8387314c6df84d318960284619832316a20fd46438efc8353181416988b6831718740c541a7aada3fdcad7818b858e18b20b7c115152232645e98c7b019a19a4075958f0f5a3a3a02dc18b012a25b47f08c4f0cc6016c7598821103e1d2c3aa883916a20b440fc82fd06b202f48a4834880b702544b68fe1189e198c571816f0b6e19fc41081d50e96581c92e8b5100b62e9a0b7c0951896069c78c816e834f02544b68fe1189e198c625865d039e298c6b38c33034e2d4469e84cf05b605120d3cd2f2c0d00fe30b803e831702540d3818b12da2e9c6258a631fc20b4c6b38c4f1866198c2e082fb047d069e0d3835313c605bc62541a7812a062e4b68ae317da312c5318fe1189e198c61c82bf12b106269008518828b19fc410874b028a3dac17841458cfe20843a5925d148605145da416f9866321c3b641619b9603b20a2c0eb1ace0bc41889244823707e42e18ffb03b221ca074c0e91ced044e792825504ae4232049c0930426087c8764093a0ca446a048c00102ee0314ac3878f0df648ac36e872101220aec0d34037800201e479a91912462484402690a3224e3e8c01b913d1eda44bc22f816f0dbe1c840499139023604b47f9889520ce3d5406284af01720fec6da81a70f1e441c128838d05160b32049c3b7090e105c29284051fe6044c833403780f248448c8801b003e013401b8fa3224e3cd47aa8161025a044c0c7903522723fcc0aa81f509ae44d48cf912f082e129c3ce4037a322007c01b919f225d00de8c8804d1f46484489380370036006400e80791e6a0edc0c490670172024c81a819502aa07d426b913508b2184421a4093800201e479a9191003a00649089127009a3e8c0c4906701720edc91890a3006e031c0c5913902363fcc480809305e61b6c0a2940322424f2c004418b890e1b8a0c4c12d22721264ad2416fa46e48ac4b591390236183c7f9412183b2334208cc155045a02ba079d51905d5035e7f2811d21d9034629082c8815f19148ef409d822a38bc0c185150101020e44e82f0810303b45ba407fa27a1614896407d8c4a1ac203dc1970d61019e3398381221a452c1bf94e880b70d444cf4053a7fe0db201ac1d919ed00c62de912280470ffc20183f4801702bc895400180f6016c000882100160cdc33183311fc2008c02d80011042002c19b86651a7a57e44d8402380b60004410800b066e199401188b100b60004410800b066e1994090807f010224bc48b81a91361008e02d80011042062a005c12100b600044108eb30311000601181cf0016000407c8120800300c4000875f00b637e446886671d6100c6000875f00b60cdc3328df9122d008e011803100161d2c090805b00f609c406483ec8063002c49781208047000402d80230ebe1d2c6fc80308047008c19b400b801605ba018d20111a1008e3a59172801700043af87130242016c03d807f0102008c2aa80310a824e140e7803505aa0cdc31986610c6a002c5748333123500d6389800100b6008c2aa8031006a0cc433183370cfe16dc1a640358e26016c01185552ad200c612180f2804703cc45d920f109d00060ee875f0e7a048403e80811bf2000401188a31b060f7c2a083e72709008e00081dd0ebe048401181cf00620f7c1f780da8063077400081d900471d7c6fc805b08fe1f1c3a587e7024201fc04182f105d64804071863f0c8218d4468828d1a7a0f7c2b3918507ae1a6c3e084e51235000601181dd000200c41f781e4806307743a580f30002073c17880e305d61904011873d00fa0204035800b2a7a22d2005c7c70e7a01fc041807d0102))) (q (ReplayFast.packedGroup 6 0x3d4c0d0821f04060a7c5d1421f86b63b2c7299051136a3de20e1c3f50b86070c56090d483df07bc17e8ad91f3630ac5ce82671c9a087c85942fd85a23a4417e8b9515a6047c60742fd9ea62fd414f8be883df2cec0868b47167e10040f741f1a3ae182406f81f105de2d1c5548b27023e2d22177c1f905a22fcc6068ad918023e7c98e41f19e46144c06f81f104060bbc5958b35165212d459642ef8d2207e410bd4ab1591080e5d78b3717923d4c5f141f19e46144c06f81f104060afc0ea95370e921ee49718b5917162dcc2188b6684072bac5828b211ea62ae20f8c2d30d2a389c0ac81f903af0d6c43f82031cdd056655694f5053e2aba065c015064e045473e800902c6075c0fc8b4b1c4e2ce201dc4b922660c9c01d80088127014402781bb012615dc32686b10c3a0b343b54093801606bc028801500aa379c16a828d0cba4cf49098571079210540084051987e00e201dc115030607e47ab8b7480730a3401d804f03760b540d78aff07ea3c6c26a82170072068461c811515da2d6c2c2857f0b0207540f840398076013c6f381bb051a002c32e8eb5215a44e40498051267a490c1d183a912ea3d0c8ef8159007227841d2403b987e0b5402a804f03760a3432e84d51e3600ec0658d412271032e61c85c3022900ee26a8f1b012600ea02ac57b288215d499e902100aa19342979213039e013c0dd82d5035e0a340058309019607ce05a89b70c5a0a9435840cb8166032c8038c630a42063c3588d1327d1032e1fa8015059a0bbc0f980cb0c121a2411e82fc8613002c2ba864d0af6510499e902100aa484c16a84150cba194c02c852f009e06ec0d7828d01be27b426a949f1fa23994192812f136e064c59783091cae10041dd8a351542287c233866d05a21a4494e4309847a28b45288a1703862a0a17ec1a1145229a4176c1f903e319a416892010e9e1d243fb87550b2d013e90885750c9a19742bd85750ca6013a0d7d2f905da0e1c1468f1b162a07c40d782fd061200aca2082051d82558c3a242fd9c1e07c418441af8caa3b1432e8b150cee0e1c32b814903e20bf41468f1b0612021c045944126721d140d7956283e319dc58a828d070e1974055838921fe14840c7819915ae0c740f886551d8a0c8402c94568643195455f8578863f0e243004309870e02d217ec67700160bee496910d07020dfc4db942285df0b3431641bb83760b5448c42ed851a135216dc1bb1a950b564a18fe083e730f41fa8bf718b607cc53642c98842106474f428d87de0aec1468a7705922efc18d42c98ca611cc73086251b621ac2146c9e30246002c14642bb8246002c327864d0a220fbc4f1834110920a361f58356802319d433781150cee0c9c69f801100121a9c04e807e82470fbc09142218d622d5c1104123851a51349d2806b057604a4091862b1f960ec215dc65d051a01ac2398e610af6193402cc05925c90a5e86f8a5b1cbd0a36005931304d31ccc6d28a768443189c1d7400b80160fbc005890b0a8258742bc927f00b20f4c1108367048a193c361400b84d2185c48585410016444c146857927de2af46bd428d888a5472134d61d0c2e3f4426a400b89de587430b8fd1064e242c7f0916f001254749d08269022a3c6c0054269ac3a185c7e88f1b121658747f084ef22de150433d8327001209a4ab082cc84d315048828ec504263a12132c06115de2bdc56f84b315e1095605983790c3a0d92110c90b04424fbc6bd83568487288409d8af8846b2b4c4978b94845f133403040f19a7a1a0c33d8f1b1a7a1a0c053942d229612e419b86630cc210ac4d380f1271d066e5f5862f0c76491a000c0010f1d062600086e6823700043a340e7a24e3a2489740e19ee20812040c081022902ee32e92c480a72c1c4e08fe101762f2c8cc800f022a014c1e18327010234fc07040bb99422c1c4e08fe1022a039c64c8053017627ec60840e78cba02f41e88c10817b0b4c65081a3017a0e4c3a68777039e1d2c2ab958518e102f61ac835b16ea27047f080bd022902ee0758c71160e270426b80e7194e3f8408a83f500a602ec60840e781d631c465089e3160e0d54608919901ce068c0ec82d3223a1d34301835906b632b48928b7481cf142465040bda84643fc4e0822f0cee32641e18bcb01ce0fd405d8c7080a73264029835906ee0dcc5ba8bcb02863514a1784a880a727044168235195a014c65385bd29be0c7c5ba405386aa0b2c05e81dd00a503fe0ea955481772a1c65085010b86068c543825113c64664ac1814301c61d74255823f16ea0d6465386770b5e4d7c656407181d63b44177404b809603fc05d95631cc9012e03880bb03b2012c02d85bb0236181c9d787ef0ea6154c0f2818901fe104c9168b4104862daa038c19b00e1090e15f8401212501c602d8189017601c40ec804b0236104c2a981e501fe3eac12a82432151095605d855300e207940ec8fab00b60624025811b082603fc343909d0487100415f8c06823701c402580bb00b619bc08d91f90d0e239c06f8af105ea2bf20cdc4b923f1046e03880bb03b2154c0f2804b0a62016c2dd81891b962ac47fd80ed0cd6046c0fc87f30d0e164c20f907c80e325ec02d804b0b76062407f80bb03b2066c3f7875300e22b5494092f3168101c605d81d900b6012c2dd81890aa6079484b84132156) (q (ReplayFast.packedGroup 6 0x4974512813b165506ce25c84c9099a0cfc0278b4d1dc62e8a0d4c0b10ae61dcc06b80bb0b9a34fc2e983270012073c08a8e2f035201c416881b2835302c4b0e8274817708a40d482cf001e0d4c05885cd1a7e174c06b83270012073c00a81151c5e02ec038c0ed147250340388b6883530d4c05885cd0ba6035c19381e1210a09c400a80bb06a642140078d3f001206a4ab284d5013a3c6c89b41a9801e0d4c11c80b48337559429140b181b60d4c14385d30b9a035c32e81a919be15e472386550c9a0f0c0e194c513c60c9c0eb80151e36066c058811483530fbc06d83532422174c06b85cd0cba0f0c0e18d35064e0acc78d952c81b706a40eb85d301ae06a419381c31dae3c6c2e682b32a5a48447628cdf01b61934446821083af174c0e18ed71e36035c19385cd00f2075c05982092a59075e19386ca8387174c2ab84d48377148487f41a98c5618942f580a8834304540c181f91696068c51c419b8c4e33c20bbc4cd098e31ea086c0791af1041e1aa85d881af19741e880d681ef2a440fd8a8681af095432e91a705960d548098cd5089e02d42298cdf03ba2b2a03bc6771a7a03ea02ac7190fbe0d82021c1cf012234fc0218b3505a649743a9882b16fe205408a85d3043600ec5b289771469010e1688d3f039e02440218b9d24ba1d4c4158c1f102a04542e9821b00760152021c0910cda0b440e792010e921d443aa92490fbe01dc97191712b120d6c11382ff01ee242c69f8091002a045400685d30cba19bc706821b0086037c01d8527042a084ca984077839e48043a887b50e9219b416880d7022a01dc7be85d30436037c5dd8bad2366119c1eb88610d8d01de0e780d700ee045206bd2010ea620ac40a803c812304346368091193a131c1fa409181222a0c0868c6d01d6035c2878c951c9e098c5e383c316e1035e06b8ca301222a0c0868c6d01d6142c0838c0d0cba280c5e3925f1c9e1d4464a87190f6a1f7c245846506c23272086c10d0ea620ac06b8ca3012226e4b0d8bcd2b8612e40bb85b70d06134c08a417781ae0a64651410d8122035c651823f01c6144432e925f14062f1a06bc10d01ae045407888210e960244ae294b70c062f1c4978ca881af05dc64e80d7150505de4a6810d8192045432d8107181a32745b882d101222a0c0d180d70a22280c5e3835b116502460838c0d16060244651810d10761ddc15f8c9d072a068c541410d8122328c2e483f481232c0c01280910229041e083810c82b303ac131410d993a04540868ca302b205dc5b8825f229a1d4c415842b0d0105de0868ca302bf20e40d74159822a31b46b38a82821b045406480f110421d2c3f38d3d03b249748008bc7075a32a2083c107241631b2083cc9d07ea2984651850707ba30fc2db830f1505035e63680df01ae057c1ee83f481af035c33786070c062c0c654823b26be3b3464a835910162f1a06bcd670229032e94093b324e5031669e819a81230244128828c812331b464e84c904a207544c881af16e101d6349930480ab013c606897714b1013e03a8c0101222ffc0278055167a02445ff8075180230141938015152e03b202ac075180201545fc8be9180a19dc1c380751802250436180a91806182409c409183b2024459e80c9180a01d4600807317d1024603a8c010a6202446018603018a496460240c580ea0154600409180ea30040488ad11b921fbc3a9953722962e4a048c091180a01d4339865b018a0d4c16e82412702003c4418fdb22fa0c8c18b40c5949e01d4600806101be2e4c34a925d05a61d243a8875323aa1f7c5fc8be9098223044038bfb08ca3b72048c0f110421d2c8a5925d172501d64a08fe10eb62ffc03a83811726024460280f110421d2ca5b4091928240aa03ac9411fc22ffc064902b180901ce29885c30cd63fec3ab87f323ba51f4a654055809e2ffc0ec857d17d225041c3832317f2104c200909d280a041c05a404f8afa2fa42e982db25e6104c59e8f5317f100962e9800080470b4429a88af035211a45e94001801606bc028801503760b54146803b004a000406583590016014402a83d71bce06ec16a81af051a037c027874b0f5e46c40398b3d155a008c5b3407383f2002419383bd1ea64a0456f404f8002009433480cb06b2002c0d78051002a01541eb804f1bce06ec16a87570eee1e648ee8073077a01d459d810d22c501d61c8943d056e3d9c5554073957650f45a540258002032c1ac800b035e014400a805507ae013c0dd82d5051a037c08a9133097200943ab877700e62d1ca1e8ab680e7037c336807305de07fa039c391287a36cc16f8af6804b1d2c3d791b1028d00060658359035e014416a8001181a2dc458182d10839000602881af05aa06ec0058015010244cc6f383bd293e032c1ac8055009e0a3406f8001167e2abc5b98023857e1814012400187ea170c09784b9025207e4684829301ae3e0c82c802300e601d4062817700020a2c22882cd1e4208f404890c081030c9c04040cb8126003c14681af05aa06ec028800b012601541eb804f1bce005401d84d701be032c337949f22660ef479191d703da04a428985210c1204bc0f881ef034243cc0e181d702b22cac55395351659075e5b98b59096a2d9a0acc2d31c4e05620e1cb35156e389c5c541a181be06847be81d7042e080a0d0c2d10386) (ReplayFast.packedGroup 6 0x543203dcd370eb60dcc020808f1b0101c626a80fc8083191c33a80410c361d6c1b988a5015d010669b8646807701042908071289a26dc038800f007612e41b780a680770104038944d01a2485c01d8dcd019241cc310800f00f65814153407b80763734064907300e2513433e88270f3601ec84790750a1202bc33a8eff1536038c04a8a4d22c501ee020803b1b9a0324839867d10521f7ca5140718082143c01d800f0a4208ec05d8dfb1872029c03880df0ee20324839807b26a902ee1aa901b178a26dc057cfcb0d6101a692e8991166501060208ed50082193c9bc40418082143c8d38d1f0c8a401a020c50f008201a43048c630d6901060078fc1019200ec4bf8c3910de13e4053804100f730e45c38f8f21a63dfa034d0331f82003c064803b027e029c826850f187219f4410875f00d22e1cb0382d1012a01ec302825906662f7a03dcb1d160204e458d40699872029c826867d10421ff43af897f008228ac27b908f110214f421982d9299e179a020c47301be120201dc069008200ec1a88373118a02bc03d403b814e16dc01d80df00e2041c48481af18a228ac33e8821104e1d2c3fb80b9027604dc0a380bb017b18149408b668177090c56f9151155902e60538c510cfa20843a580b91492181450840b985a64c740538243142e28548a18a1e80ff018401e82d30276286c532959714fd01c634a8691227e2ee41614069820e002a020c107000100ee28681850245009602180111d9a00fa001c025008200ec2a0800300a6010c0ce81a70c5a385c2b88d310559010601d864d0a82003498a40038cba477c01d80430c9a150432980d70d460d4c0018d1f09f203940a692f90e1500ee021956d0aea053c029803b0d460104034808700e23c4cab840718326055a034c041008615dc01d82790aea4844207827f0d46014c1eb814f2ada0944034807125f244cc3168577039e0af4730824d0972197406f8ced047a395c34283bb0cb2384c16793950f6d01c6908862d07ae15dc0e7865d0c9e195c24883c70d121a2c1e480df25f212e409780c3057a3b6c11e8e130f6e1d4c92e9201144901a668f8bb2808300ec021897b000500ee021824f0ae900b6334913a805300ec0068053008655b406b8019005200b437880e1082a464403480710042022c0428029003202240438957017606c40204069805a010c2bd81cf00d238b4038c95709a901a6010890f07ea26044b884c3022d010687691591e8643f481f915f20e245747db80b900820a540db8181018e17c201dc00d2065004600680432ada004481982068023035c1938009002a00340219033022a004404e841300fd004606b8015001a40cc08a865d03f20dc48ef400d9212003429180030bb1003602180532ada24640d380032866034c06b80ab0a4201c400a800d00760a14008864d00d1004602180d70aea104400880698c5202c201dc45328650036ab6857b08aa4222001c05300861a8c0d380030aee15ec329864d08a20a0c314800d015602c2006d5e503e5000e0018043031600347318ff8801b00342b88d30801b010c13c862d01a619742ba86e9008609e4908840f07ae000c06b8e050c5a09fc0f081cf01a6144c029956d0cba09443278bcd1e26035414780df1e62148c061861b040a042400a80bd007606a40064003808609e431686ad01ae381413f8053034e1a8c069956d04a2021c01480ab015a0084291861b0d4e5134963820500062784329857524220364a23817d19ba22ac0348d331cde0544020827d06b6215a06cc021063a059c08e898727a9034e32b80f30d46034c05595e481a703cc02186550aee09e43518575088a18b4356827f00a62afc021956d0caa195c0c5875b040a035c702857524220f5c2bb81cf0a26094417380d90186037406984fd026604d419384b91cc2003406f81a99db647b470940f38086195462f8574817b0c9c26a8f1b10b20452029c3530086062c02980bd0caa193484280f30d66066e1c280b481e70d4c0cd40bd808615d432e844f140502c631686b11c3a1aba029c65d1475010e02180b106a6014c30c8ee68163010c32e8625041d014e05880430ade46bc1124043808602c42b9856f0cba014c07980bd0a1e55dc11840f38086255c11840bd81e220843a581cf017a0b3c17540bd8cee196447f823080e319dc18f405380860f0c06b85d30162173408a80430ae615bc0ef81e10b6e19741288071126e00f45d88be71742292c29a81a30cee014c05d8401017a0b3c78a8bd324ea14540fd85170fae176c25840bd976200f43dd81a917a501c62e9804301ae02c42b9856f03be07840e7825124ba1d248ea80711846297432e8053118206a460d40718ba602c40e7925d0e92173408a80430ae615bc0ef81e10cba01c454c8ccd0a6a02f433481a92b1e11ac65a40718ba602c40e7925d0ea21f7c16980430ae615bc0ef81e10cba01c43a6835901e606a62878dc12aee3efc33b8f1481e73cdc05d85290a2643fa05dc4b9067e3c6a038c5cd0ba6045432e81a3013229b4552853523be278c0b787bb150d010e2e980d70162073c2e6865d1a7e0c9c00480bb0086005408a81f906e22ce416991df13c601c47174043817603cc06b85cd008602c2079c0d7016207840ef80bb0352073c2db86630cfe20843a580f303665874b0382750e96)))) (q (q (ReplayFast.packedGroup 6 0x8c61e40b984a202960d7809481470d64aae402d801e02945ad809514da00b43a48d0110a648040719153187900b65d88095014626041248fe1051a319c08a8c3d07ea14d401640a5812a06bc051c9810a1e025402180e503163a5405a40a180f6025203ec04900fa154c04a80a101be17241ee8045061e0c9454294ef05ea2a82050c553012a0f740378ccd154a3c0c090870c80fb01240378c8f064a30fc03e8b670ba20584645407d808a0ddc03e404980de0124030804f191e29e40d180a306460284a778c6f0826322c20082c520c5028e0248b67133a01bc6478553012a01cc8158c8a80ff003c9f640498092018e2a985c90129012603f869700de01140248ccd185e2a940d18ae10eee1f641c983590d66144c031957a8093154c06f8045014603ac024902b1542218c54287370129028e2a980df012a0f74136407f81be01fc0ec946f108d01fe3a787530fd61a7431b880880df037c0518051187203c4410874b0f5e02e4052806f01d625a4672406f8172028c02880df00de076403f406f8172154c051805101e220843a5806f01be011440286031f1e0764a5b82eb14920b3c1c0800f06a60e2a052c0b901460144078882101be029468a8a788173028c05c802980a219ec0d78387001a00a475d90fe8173028c02880f1103e208403780df017229d454e8a9b0d2214d43318805143a02ec0078a47005a2a0205dca8b08d2563c1e18a46817302940518c39014e04ea052c017014630e40228061009e029c07d40a38cf601ec03780450127185ca1685d5016101d633d82eb2c0e1d4ca0689c680df242404a806f00a230e40498075110e015a03ac01700ea01141518d6701f6013a049c06f1872025403a8017008a024c030804f01f630e406f85af14f1024e037805101e220843d787e71872025403a80df1f0e04ec71a8a8480df01bc30f8399008a028a037c06f0c3e0e640229005048a1b0a037c0170192025403a806f0b6e1a0c410875f0e96011486b8093200a089c9b092ea81270a6c72e407f8d2e031203ac4cb045d015e30d80a880a3005c00a40458cee19d4330805100ae005c00a80c90126018402786811042207c414874b0f8e1d543ef807516c632146358d012402011403f8c750a2a49d493b82f708d61efc05285892b11024e33b80570192005c00a805101be19d4330864d012611a403a86811042207c3d787c70eaa122c30b85f90866139426f85130e6a0d6405c8cc323ba2df205cd16d16de302c19780eb05a23844a0c407580ae19dc00b80750029024e33b8017002a024c03ac00b00ea00fa049c677002e005403f8caf1ace2a2a032c64d0ca20192047c5310a6a334203fc64d0c9e5334353937880cb4da4354934e80b32e3c6568a411df9015e02c805700ca01ee30b800b0c8600fa032c66f0cea045433b8b6903f219840088c8f15f6000429a92810b6e1d3c745896480af01643378675022a014433b866100ae00fc00880010b6e019403d8bcb160e32b45d2826701fe047c15c82c10c164fea03dc2d10dd6119c03d8acd17ce4424940407b88ce07e403d8aed164a100429a883f0fe6164a03dc46705a20754a9b89770e92563c29a8aa480cb2dd40328b38807f002c021803e80cb2e3c0088535157600b43a4953680af016433b866f00ea019455d8b8316ea075402b406580ca016203ac6770cde01a6766801080cb19bc33a811500a2003c066806900ca2a1c0ac8c9880d32a640ac8cb480cb0b440368a9114da1a4c28a929301ee14d4219951d15490166337867700b22e246638ca7191201b454f405980b219bc33a811500ca033431c85bd03b214c4326806908ce537c1768c8f0c125332034c66f0cea04542de864d29be25f46564065905e1a5c18c40598cde19dc5c18b7503b2015e5b48c49010501463378f1a8077414c10540379e4a044c1298f28802f00dc06b8016805f1894057401780ca029c01d8069020600dc61c80170aae01442bc83d7035e04f416a8c510cfa3a6441080b90e961ebc67f802e80a300dc0d780370076019400b855700d214fc6288c39027a029c081807f0cfa3a6441080b90e96359c017c0bd04c9005e0328037005e1974028873300b2124c00b405180d200dc017865d0076023c02b856f00a101a60328037005e197401d835106e64df46ba825d0d610196005803680af4cf474e826b114100be01b800b00760954328803700ae0d441b98d7512ea024c125802f0232575cab2818680af198461c80a70cfa20843e3874b006e0aec06f86770cea00ec0818d1700fe02e46b38265026e181463c88c1177901069b78056806f00dc1aa80412036062c032856b1f21019601b804103160d5480d81ab016900de03d808f01922b3c826809500ca1a04410874b1046172c01b803b01922de403a8b87222656840344037811e032404a807b0176010456780652c0e3b1c07183bf1ace2bd4afe85111b520e9c98584151eaa00dc1ae80e680cb03248268c5d00c902ee04780c9159e01ec61c808f0192413405d806596262df4032867c817700ec04780c902d201ec8268041187219f441487df0a5a067ca3985270a2620843a580bb0d660ebc35a864f0d463e9c0f2806921ae0efc0718d6715ea280424d40bb811e067ca398c36811f023c1ba86291b99023e01d80ab13cd01ee020807b0c36) (q (ReplayFast.packedGroup 6 0x1542019c06f002a0a3400a867b0022010c17240158192005c00a8033168900560118017002a00fc5be84cd20e61a04415877d10521f7c5be84cd122a28ca01fc017006500e6303825a806b00145014027804e00d40018039151632bc0d1803f16f20b4400189cb0cde016c0658b0b205632dc33585c303f226f41ac835b23ae4d7c052860919720d4c6b887f30e96214c4f18c74807f000c657894d18ea0254075808311c2075405283c3161500e60258034804f00d400180270096305201ac027006a304c60d803900f6305405d80f110421d2c01f94b7172d00e60138a531ace013c00a8c1927d630e407888212c2e222c3018ad5182a010c06295691e32146c0e78144806b00d465a80390052009c00a80f1103e20846598311195e00b430181050a6601b401e4039806a32d41888a89004e008c03d8617195e02ec01685c501e2508c01e882106b21d2c3af804c806b00d403d803500ea2a4401c8bd31e6e009c9f68cc100a62c4430280c6806b01d479b8a91197602f49f68cc10c06033463d80eb0069033603a8a91004e02f49f68cbb1982180c79b81cd00722f4c81d8fc8817b01d465d803917a602f47668b10817b01d479b8a91004e181c05e80c7857e073205ec1db0c0e18ec02d82eb134e1d3c08a87eb299101d601c8075017a00fc05d80f110561df441487df148645845e040bd80f601d601c8027002a01d405e8053035d031602983eb07de09a205ec027002a03c44108a4317a2359c4458bb515860286021829880eb009c00a80f1104200e401f8a4302062f442d18bce807f009c016403985a600e40e7925d0ea21f7c01f8a911e6e068c88e874d00b60d641ad8b7b0cee43fc9af8513198214a43018605097205dc65d8983162100fe92e875310560ca401380f1002a00fc05d403985a602f492e8753105600e407880bb1872028403a4039817a0b4c5488f37018a068c88e8cbb0e9a180c1ac835b198200e49af40bd817a06d4062c329228e045403d8cc10a6a05bc061c28d01b63c6205ec0bd014201ba05ec0bb1d2601dc266805a8177009c01980c916f1028661c8ed72ba258b2036c3d7062900e633b8b7a804f00e400b80268073012c01c8305293a12e4905802300da02ec04a80a511c203ac05040a580062f3a036ca8900c200f40018e23195d009e0368027013e00e2036c02720b600e2013c039075600e45e9802702be32ea013c027022a123c5884027962200e40fb8bd31e6e009c1808cba804f2f4c8a38027039e3304302911c807300e403680a5017a2a445bd8cbb18f60b4465a805b02ee0f747b240bd814a00e40648a8b18ea359c65740a5802e00e40368cbb060e01b45888b7b03b6181c90083190e9e04543f5867500b61724ae985b1198100e600b80d7051a01b406b89d900f63f846608039022a14d40b7406d8006029402580bb19262de40368a8a8177482c0018c74814b482c06f802315122ddc03081f5192102860018a8a812b000c649402d805a19dc8a582fa80e3003c291402d8066032400a8a33168a01c400780f9005a2ad415f8b7d134e41344ac4071800a01bc2888a0303c900ce17980c90066302c52b8015183a130c40a8eff104220a43e387df067208ec60a403385e60054a16861700660fe40378ec701c601c469d80b1088a193c18d4071806615f4323404d82ba265a019cc3905e6032400a86670cfe2084414875f0f8e1f7c76380e3006627dc54d8c2100de2f7401181d3012232dc2628339198500ce179827b002900b62db88f71b0202542df8b84800b029402684b900661a84016800500f202941448070809b00b4918802d000a1974350807923220a2402680bb026204ac0508d651a1a57fc6a740bb800a1a84144802d0d3e19746c78d5b0796341c09695ff1a990286016813101410296918802c8143049469240718cba196c32f80a0805b583401689af19e900b60168071135e103c6cf40718046109c4d78daf0c4a26bc32f865d0d3e37ec052402d805a008c4d78070805b02ec0028d87043200b46b040bb8cbe197434f8dfb004610844798daf0c4a029632280af046233ba038c407084a107c6cd4033ac1a3592016c05d000a197435081e5265211441e7400580e200b4011865d0cb6001461c8ac6805b197412881e500660944011865d0cb618ac05d802d0c5230e49998c45081e3db4052402d84a218ac01640bb8c56008c32e865b0826171c6d38d0f00f211440e88cfa8067094432e865b017618ac01986292666171c038402d8cbe01bc01640338542467c9608413006656cc12540bb811a008c34f80bb12c602f40618421242233a412b8ce280e3196c32f862b00e102ee04680230d3e02ec4b180bd0832030e06182570221030e3158d68817b358412b8d7e8177357c12b8d7c8173402c7f640a599c6109c6af40a180de3112016c65d0cb6311a011c02300060252011c02d012a06bc01180a100a100b604a8043053201bc011c0a500460f0c01640a5814a00b6016809480730d441468373008a088401c402d9302008c0348aed005a314c62d850116b63f8403d828d022a319c61e82d11e9d008e0118aed0172009404a40b980462bb45d8802d18a6025406b8c5b17ee29b40a181a309560d6403d800d21fd008e128802d18a6260405c8b5b012a316c2808fe100f60a3408a8c67008a) (ReplayFast.packedGroup 6 0x26600a809881c7005479b40e1802a241206cc0151135034600a89f0819f00544e040c9802a2582063c01516e9029e00a8bca8147005451140a1802a2d2a045c01516d101fe00a8afa80ef005458c406f802a2b72035c015119d01a600a8b8280b300545664057802a2ce2028c015126d012600a8aba806700545834031802a29ea00bc0150062005c617803301ae048a019c0150066333402c8c8e80670054018801702be30ba018c0150242015400b8c2f141a01f4019804917ce49743a787eb0062045433a861b015d012600a80171c1630ba019c015060e14da00bc015154a33340d1801700660e043ad811500722c940d7820100a900e633b838121fe0dfc3ad82dd06a6516402980351c020fcc0688154806700546668015154a00cc5208e97002e068c01c8b2500fe033a01cc01500660e34024805500d2005a019c015171e005c6668da3207600541688aa5164a0a3402a8033007214349f64033802a0b4402a85370072076c916863727da1d3c3a884730fd61c643ef856907ae01ac9d280e314cd005e00a8ccd002a2f9c00b8c8f148223846564017802a1bac00b803301422c92019c015154a068c2848251019e0a345204017802a333400a8cad002e00545528055071a01240d18be7171e058c7b48393027e050c3bd80270fbe21bc0118513098255ea00bc015154a068c50683871d76005433b8cad0eb643fc35881150a26182400b84c10045005e00a8cad0cd22a9428480550a521f6c3fa802302f6344200ac015002e19ec019807b0cee024a016c617285a02c200ac051005a0052028c0170a8e58fc02b402d802e151c8a385cd200a053c139927e805338b40114017805201bc00b80510cee19ec66289df1936015c011808b1985005e01480a700a203c441087c7002e30e40378387005a01dc0518a5712a22e6c60588c1004e2b9405cc1bb0169028e03786770cf603ec4438a810046015c54d808b8baa04e430480b080ef01bc00b8051153a01dc613406f80de022c81d80a28117032407888210e9652dc06480f1104202e40ec80c91a7a03c4410808b00de029c3a587e72002584452483d70636193c00b837d01f62e7a05cc0e30419022e0648553011650e4111408b81460324037808b0bd6088a045c0a30a220134314826f0bfa17ec04584450ca63b9418d40a3802e01bc051835713c5028e2a9802c812310642108e55042a39c2041c3fd07fe024202ac0a3198e02e47ac884b018e008c02a84c1194d01562398a9f0a1e028c614804d001e08ec1ab8be112fe01540418e3d0bba48d48b58b8880ab497c02a8750818f2a7c6638c8901d6003c65388e117c102e601380a3198e2a7c7ac80c7191203ac65380b91cb23a1a067c0cf1fd64902063c0c7004e329c0118511153e1a4c0518cc7185214542608e33006a0362063c0270146331c5f08a9f1eb2008c65384c1145e2302051c0a3099e2e240638b1f1886079465382d1263a1d243aa86170cda0c2c08a81c703f247745d28d5521020d649af864d0bf24e8483d84ad0b0e4d4a051c0c7163e334429b8ca700e62f845f882d3153e4c740708749022a4924051875a81c319a429a82d3163e27f498e8267023e03fc3a7874905720b04305814102862004ac781890bda11b4af340c780ea0b2c063837328e6143c705804516ad031e66a8cd1013e2e2403a8be105a6329c34885d7004603940708d99044e3cbc44680c50392072c23280c7198e0454260853529ce4a4c3b0851310d20cb2072c0450cea143408a8027198e14d43dd40e181c2188c2ea818a81c31e941658355050a3b3c0d580f481b70dcc756408d8d2611ac2708669239d020e6638a9f01d63224071869b0346020c3a887df011a009c65385150a55023634d938f097214b2041ca9f01b6003c0758c8901c64e3c25c81a30d362f84169925d039e020c3f185290a2621bc09f8f69095634645c4408397c21434239877d0e361d9c1c9839506b20d6c15b8b890cee023414182270106508c19981c51a510236286869b011a05b41da40db953e068c01380db17c2050c92e81cf194e230428a846b0f9e39ec3be8767011a0e5471d935c81b70d4c54f80eb13c6322206cccc70d3614dc7058f590046329c28a846b098205fc29484330fb656cc3de91fb0229033e34d82611f5e1c5438c91c30ef60bc4067839480e7003c7058045045500fe24a8a5e803b007401f84db03c500fe1648ea8803b3a6c20c8ea48037007400d801f007e0b9c033c47d00b5018e03180d9181601cc59f80db060603846078e39172a003c03340e180e62cfc1c380630ce6251c36140db80c601cc9568b3e80e703646058063128e40ac0488073004503660018063982200cc69e80f110421d2c06c8c0b1076018ca5b823480c703646058c11006603c44108c0f0c06018a06cc0d9182200cc07888210e96155c0e782f101c608fc14640d980de3042031c7e700c600c4048406380c61d2c0ec925d172a1f9c800883b181e0e745694005800a0f8201dc0050075035600291de802700140094047800a011a069c0051d39034600282e0819b00140a440cb800a1222063c005043903160028fac817b00146ac40bb800a26b2052c005291102560028d9281070014a054075800a469a036c0050381016e0028658809b0014352404b800a3f8a01fc01d003e))) (q (ReplayFast.packedGroup 6 0x18a40c790e92aca0d2c32b82e3044e114c2278cf10046104c4ea81cf012a2784597804f003601f2000c001000e00ac1c28029003a1a8c47e802f015602cc874876b26b625cc0f381a5140a017422b402f8d66011414681e50ed5007647e80b3003a4d6c3b5402b800e0e1431486b5015602c432880b3005500a60038385016602ac014862901621ad4328802ba1d20d3c70180b68053383447e800703ba00c40788017001e008c01380e30002039402a85bb26ae01dc03780a30066130428b401d870a02cc6ea81951be1001e003861d070601c435a4007800e02d200dc0490ff500660aa917d01ba0132009c0eb13b5001e0438089010a0084a16892d01b6002c00381ad1c1a005c03580d10192038406c86910c0a0b4428491e10346568c780400b80a60d4c80d40078112021c06d892d059a50b400c802b0ed6073c0f58003051a005c03580e101be1a44302918c800b002c01b802f1d0618a4018866f00ce1a24209803f04a21a2c00380290c3a004c1cd9055032639a40b980050006006c01d802300b604c409481bf00ae1ab400e4057837e37fc25c8c2500ae01840608291071e046c0418e5680af309472b842108360a5c7ae90f9207a4a2c7f8401d8972009c00e80571cad0076030801d01820a5c75c8e071c3e3aac6f2810080cf002c01b86251d0500fe005866f0d121a2c098800b0cde00c40018037000e00a401f803b005e0e6caac876a80af015c20d880280c303a473884191ce500fe06981e70b360b9c2a88066800f00bc01b800b0cde001c7348932800f002c473800b09a6002c3378029000e521c8eb4029805e00dc005866f0051001e005866f00c21a240178727006e000c036847708ea341403a9211007e001a03ac475078a1444abb900927d20d5c24c835f04ee517a036c06119d6002c337802f00c20314344800324220da4682800701960f141ab806d08a20a0a036c02f00160b1c31382d680c3134c005405788420072017c00b0cde2294017805680b702941fb4057987e002a026d1c100b500de00580030a1e05d406a803700160d5c337819701dd00de005850f20be00dc163862905ad00de005850f20be19bc0188dc1082a00dc11d80031b960134312929b05ae148470280ad00ae0a0c04d844902e202ec18940578cde48c4372810b00ae11cc03681e880af27840b2404d8062372c011850f0cde000c0c586890d16086c3168131025204bc6fd8609016a064c29084fb086611142248b2f0506073c026804f9876395a026c07d142601260488e56806f08ec005866f03da223411b81bd1e5e2d7c16b80d504de18945008688805320347988ed4804b00c40e3400b8062002c7d38d491a7e57643588045018616aa005c00b004a002c00f8327006203c407e800901fe00dc02280310b8e17540c59067005239fc35940378062002c00f8327001203c44f181f901cd002e01880f1006e002c30b81e501d6012432685f92742171c2ea90ab20fe16348574049801600c40494037806203c400b853500920a342e3805501d603947758036809301140268077009201fc07a8efd0065013601880f10a6a181402680e100ae389c08f80a10c1202ba026c03101e219ac94083190e9e1d2402a87f70eaa00048ee85b706b2407ca65401180f6004401880f1064e07540768048806f537c92e805680631d6c01882a5045a40cc01b804d1212406c05a404d8d4609e48a38a0902ea148a01bc75b18c61d6c9ec8031809a1d6c116861b0c5a16dc2e885cd1e96015480280170d22180c299803113c60a1406f80eb133100c630d862d0ba2173402a822d0eb63d2c80280170a661a442db86a3006202d40688dfb287251342f5802700d6140411940318c3618b42e8822d0eb63d2c80280170b9a01542db804d0cea0de41c39509064e00c49188037050638e402c40318c3618b42e883870eb60de419382af015a08b47a585cd009a19d408780290506049c1cb83cd017a00c2026c75b045a186c042902b00f2013405480b508920de415782ab2b660c9c0dc8016809b02143ad8e1d206501060f280eb064e3f12018cd050265005681d801500a6015200ac023001e009c0208359003e01d400b900501e216ec298804d006203e40e785670fda1ed4a6b8015056100c600f8061009e00c40d18393061a1dda026c3590b7614c402683dd0ac20184027803103461d341688381011501362a9869301be205c80187b107ba0134030407586b2175c03a404186b2007c12080170d22003c07180272076014c02a8603008211a4011809706c6005402a83dd012e362a020c04100c1025e45485c680eb003c01380e3003e005c348805320760154301881723861ec40268061002a0f7487a404d80aa535c020c04f012e00c2014c01f031a06b200fc10306aa035c00f8105008235e41cb804d088e01d4ad985d5005101d61aa80d7059601046bc804d0a1e009c3498285039e0f3c18380df00aa404c00b8b550c063e440d58df52a1a16dc40c404188a601d200fc30706aa0b2c06b8041003e11445c84105860e1352081d2310219005600a95e880ab005402a408f802a023a07fc0150341020600a8080813b005404e40fd802a0cd207dc01502b503de00a818281eb005451340bf802a02fa079c015032103c600a811481d7005462240e7802a0dc2072c0150a6d) (q (ReplayFast.packedGroup 5 0x484c91884151cfe268a000c00d0001007600d8013000200c435685d5006203c400a800b0002000c2b98d49082200447e24013806203c400a800b000e00643578045051a004c012829d27420102009c01701c6001c00085b7051a004a00dc007000216dc00d87350d663c8c00e80448037006c000801f0c4a475a00fc01500160c9a00dc2a9004e002c00280070062007c03d861726be00940a9817923ae193c32680450d46091c07885f900be10cc291819900460154298801b05f201a40fd80c6803f001c00085b7003e0114337801d851a007200fc0190d61007600b80e30025006e02a80fb03b60b4403b87bb0065000e00a800b00060c9a00ac00b00e60012005c0010c4a002c00394231b9a0e04025401380260152005c6a30cee0064a1186af071203542914007800e00541c3800b07b100560038ecd0009002e33b80650009001e00080430b6e00c400386510cee01143378005002a03c400b801f00aa023c1a9803528b23cccadb84ff027e45bc0138081064e03cc00480f7013a03fc93b808d02d61f2417487e92001001e00380052a12002c00c819b0d6100663128000800f00040218007001b00c42ea4007800e253400080431bf608c2003c00100861a8c80d82308003000400286772542001c0138693000200c4078800d00aa006c00c803d00b2140419d85bb0045006600c8017001a0154301803103fa03c200dc001000a00741ac90ff0a26006c3168609013e006400b800d00aa180c01880f1000e009c33b8e4301c6381401185bb004200f437e80a6804314d4169802106561fc2010d031011a40441c78062803b003402a803101e2001c0138001000a007487f8021032a008c20985bb228a40e420080bf0286029a010c0070a4500760008005000e009c00d801d15c9003600d8019000e009c0008005035e003487f8359003a00040028019035e003457290fe803b3f4c2f58051056a026200dc019000e009c000800500620adc00d8003035e003406b80f1002e43fc29a835915ca032402880cf072211ac334958f0ee9006e00c8001000a19dc0038031254203c402a801701c63b4a00cc001000a50b449340078002001433b802d000e06bc00690ff0a1e347c57240078002001433b802d000e4a840108051002e38e402a4007800200141c380b900022b94002400180620004003801b0cee0e1c0d7892d07020b74493910d08160dfc00c84f10199006e00080312bb1001e000818b000e193c33b8046800f062c0058353000200c401680b1007218a48b783a105010006000835313c6001c1c280011d9a00d4223814b00a60d4c05980ab0062011435886b30c12) (ReplayFast.packedGroup 1 0x16001400780191d06002c002801b07060054003803101e2004c356801d000201ec1f580031f1a0ecc00b80fd0046002400880ff2a1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39895 : (runProg 6 (evenMask 217) (s39895,get4 s39895 0) p39895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39895 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,Z7294,(R u1 Z4 1)⟩,⟨Z958,Z4688,Z958,Z958⟩,⟨Z1773,Z5612,Z1773,Z1773⟩,⟨(R Z2771 u125 125),Z6758,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4097 u78 78),Z7500,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z5023 u78 78) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2138,(R Z5770 u112 112),Z2138,Z2138⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6841 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z519,Z4362,(R Z7690 u28 28),Z519⟩,⟨(R Z1365 u28 28),(R Z5279 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),Z6038,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,Z6944,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R Z4508 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1592 127),(R Z5490 u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2619,Z6478,Z2619,Z2619⟩,⟨Z3632,Z7103,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3859,Z7320,(R u65 Z24 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4933 u78 78),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1828,(R Z5634 u112 112),Z1828,Z1828⟩,⟨(R u127 Z2866 127),Z6779,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4196,(R Z7527 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5047 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2188,(R (R Z5800 u107 107) u112 112),Z2188,Z2188⟩,⟨(R u126 Z3206 126),Z6861,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4395 u112 112),(R Z7739 u28 28),(R u76 Z584 76)⟩,⟨Z1427,Z5303,Z1427,Z1427⟩,⟨(R u127 Z2443 127),Z6138,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3471,Z6969,Z3471,Z3471⟩⟩,⟨⟨Z768,Z4583,Z768,Z768⟩,⟨Z1640,Z5519,Z1640,Z1640⟩,⟨Z2647,Z6622,Z2647,Z2647⟩,⟨Z3663,(R Z7131 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3898 u78 78),Z7398,(R u1 Z40 1)⟩,⟨Z1058,(R (R Z4970 u78 78) u107 107),Z1058,Z1058⟩,⟨Z1914,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1914,Z1914⟩,⟨(R u57 Z2947 57),(R Z6796 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4234,Z7586,(R u7 Z342 7)⟩,⟨(R u20 Z1194 20),(R Z5226 u107 107),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2247,Z5833,Z2247,Z2247⟩,⟨Z3324,Z6886,Z3324,Z3324⟩⟩,⟨⟨Z602,Z4432,Z7769,Z602⟩,⟨Z1485,Z5435,Z1485,Z1485⟩,⟨(R u121 Z2538 121),Z6238,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,Z7023,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),(R Z4616 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1675 1),(R Z5551 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u20 Z2675 20),Z6720,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3725,(R Z7178 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4072 u78 78),(R Z7445 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1092,(R (R (R Z4993 u78 78) u100 100) u107 107),Z1092,Z1092⟩,⟨(R u7 Z1996 7),(R Z5696 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6817,Z3018,Z3018⟩⟩,⟨⟨Z436,(R Z4334 u107 107),Z7611,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5249 u100 100) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2318,Z5971,Z2318,Z2318⟩,⟨Z3376,Z6918,Z3376,Z3376⟩⟩,⟨⟨Z657,Z4464,Z7851,Z657⟩,⟨Z1559,(R Z5466 u112 112),Z1559,Z1559⟩,⟨Z2579,Z6374,Z2579,Z2579⟩,⟨Z3593,Z7070,Z3593,Z3593⟩⟩,⟨⟨Z909,(R Z4654 u112 112),Z909,Z909⟩,⟨(R Z1734 u38 38),Z5575,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2729,Z6741,Z2729,Z2729⟩,⟨Z3763,Z7220,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,Z7299,(R u1 Z9 1)⟩,⟨(R Z968 u84 84),Z4703,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1789,(R (R Z5618 u107 107) u112 112),Z1789,Z1789⟩,⟨Z2825,Z6763,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4102 u78 78),Z7504,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5029 u78 78) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2157 u58 58),Z5777,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3118 u128 128),(R Z6846 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z531,Z4372,(R Z7696 u28 28),Z531⟩,⟨Z1373,(R Z5285 u112 112),Z1373,Z1373⟩,⟨(R u62 Z2364 62),Z6070,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3445,(R Z6949 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),Z4559,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1598 127),Z5497,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2629,(R Z6538 u28 28),Z2629,Z2629⟩,⟨Z3641,(R Z7108 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z7332,(R u65 Z28 65)⟩,⟨Z1032,(R (R Z4954 u78 78) u100 100),Z1032,Z1032⟩,⟨Z1838,Z5641,Z1838,Z1838⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6783 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4206 u100 100),Z7548,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5209,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,(R Z5807 u107 107),Z2200,Z2200⟩,⟨(R u127 Z3255 127),Z6866,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z588 76),Z4402,(R Z7747 u28 28),(R u76 Z588 76)⟩,⟨Z1447,(R Z5419 u100 100),Z1447,Z1447⟩,⟨(R Z2477 u64 64),Z6162,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3505,(R Z6982 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4594 u107 107) u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1649,(R (R Z5525 u100 100) u112 112),Z1649,Z1649⟩,⟨Z2658,Z6650,Z2658,Z2658⟩,⟨Z3670,Z7148,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,Z7409,(R u1 Z45 1)⟩,⟨Z1070,(R Z4975 u78 78),Z1070,Z1070⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5678 u100 100) u107 107),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2952 121),Z6802,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4239,(R Z7591 u28 28),(R u1 Z396 1)⟩,⟨(R u120 Z1217 120),Z5230,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2254,(R Z5843 u112 112),Z2254,Z2254⟩,⟨Z3333,Z6890,Z3333,Z3333⟩⟩,⟨⟨Z625,Z4439,Z7799,Z625⟩,⟨(R Z1496 u125 125),Z5439,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2547 121),Z6286,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,Z7040,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),Z4627,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R Z5555 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2682 20),Z6724,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3737,(R Z7192 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4082 u78 78),Z7461,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z4997 u78 78) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),(R (R Z5754 u107 107) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z6822,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z457 26),Z4339,Z7621,(R u26 Z457 26)⟩,⟨(R u26 Z1296 26),(R Z5253 u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2323,Z5982,Z2323,Z2323⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z667,(R (R Z4480 u100 100) u107 107),Z667,Z667⟩,⟨(R Z1577 u63 63),Z5471,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2585 u58 58),Z6394,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3606,Z7074,Z3606,Z3606⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4659 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1743 102),(R Z5588 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2741,Z6746,Z2741,Z2741⟩,⟨Z3778,Z7240,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,Z7305,(R u1 Z15 1)⟩,⟨(R u20 Z974 20),(R Z4923 u78 78),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5623 u107 107),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6767,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z268,(R Z4107 u78 78),Z7514,Z268⟩,⟨(R u7 Z1137 7),(R Z5034 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,(R (R Z5789 u107 107) u112 112),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6850,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4383,Z7708,(R u76 Z575 76)⟩,⟨Z1384,Z5290,Z1384,Z1384⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6102,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3451,Z6958,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),Z4566,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5509 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z6558 u28 28),Z2635,Z2635⟩,⟨Z3647,Z7120,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7351,(R u65 Z32 65)⟩,⟨Z1044,(R (R Z4959 u78 78) u112 112),Z1044,Z1044⟩,⟨(R Z1844 u40 40),(R (R Z5663 u100 100) u107 107),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2939 57),Z6787,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4219 u107 107),(R Z7568 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5214,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,(R Z5818 u112 112),Z2209,Z2209⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6873,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4407,(R Z7753 u28 28),(R u76 Z592 76)⟩,⟨(R Z1471 u30 30),(R Z5424 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2509 57),Z6198,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z6989,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R Z4599 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u128 128),(R Z5530 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2663,Z6710,Z2663,Z2663⟩,⟨Z3710,Z7156,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4056 u78 78),Z7414,(R u65 Z65 65)⟩,⟨Z1076,(R (R Z4982 u78 78) u107 107),Z1076,Z1076⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5683 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z2957 121),(R Z6808 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4315,(R Z7596 u28 28),(R u65 Z418 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5237,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2266 u12 12),Z5858,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3351,Z6894,Z3351,Z3351⟩⟩,⟨⟨Z644,Z4448,Z7814,Z644⟩,⟨(R u126 Z1530 126),(R Z5446 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2556,Z6342,Z2556,Z2556⟩,⟨Z3569,Z7057,Z3569,Z3569⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z4635,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u65 Z1703 65),Z5562,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2697 120),Z6730,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3752,Z7202,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4087 u78 78) u107 107),Z7484,Z141⟩,⟨Z1105,(R Z5013 u78 78),Z1105,Z1105⟩,⟨Z2105,(R Z5759 u107 107),Z2105,Z2105⟩,⟨(R u121 Z3046 121),Z6831,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4343 u112 112),(R Z7633 u28 28),(R u76 Z470 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5269,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6002,Z2334,Z2334⟩,⟨Z3412,Z6928,Z3412,Z3412⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4488 u100 100) u112 112),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1582,(R Z5476 u107 107),Z1582,Z1582⟩,⟨Z2596,Z6418,Z2596,Z2596⟩,⟨Z3612,Z7091,Z3612,Z3612⟩⟩,⟨⟨(R u20 Z918 20),(R Z4668 u112 112),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u102 Z1756 102),(R Z5592 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2757,Z6750,Z2757,Z2757⟩,⟨Z3784,(R Z7249 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R Z7310 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z982 20),(R Z4929 u78 78),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1821,Z5628,Z1821,Z1821⟩,⟨(R u120 Z2855 120),Z6771,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4115 u78 78),(R Z7522 u28 28),(R Z272 u38 38)⟩,⟨(R u7 Z1145 7),(R (R Z5040 u78 78) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,(R Z5794 u107 107),Z2183,Z2183⟩,⟨(R u62 Z3182 62),Z6856,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4388 u107 107),Z7716,(R u76 Z580 76)⟩,⟨Z1391,(R Z5296 u112 112),Z1391,Z1391⟩,⟨Z2406,Z6118,Z2406,Z2406⟩,⟨Z3456,Z6963,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),Z4574,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1634,(R Z5514 u112 112),Z1634,Z1634⟩,⟨Z2642,Z6594,Z2642,Z2642⟩,⟨Z3653,Z7126,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,Z7368,(R u1 Z36 1)⟩,⟨Z1051,(R Z4964 u78 78),Z1051,Z1051⟩,⟨Z1897,(R Z5667 u100 100),Z1897,Z1897⟩,⟨(R u57 Z2943 57),Z6792,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4225 u112 112),Z7579,(R u7 Z336 7)⟩,⟨(R u20 Z1183 20),Z5218,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2242,Z5824,Z2242,Z2242⟩,⟨Z3319,Z6881,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z596 76),(R Z4422 u100 100),(R Z7764 u28 28),(R u76 Z596 76)⟩,⟨Z1476,Z5429,Z1476,Z1476⟩,⟨(R u57 Z2522 57),Z6222,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3525,Z7009,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z825 1),(R Z4604 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),Z5545,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,Z6716,Z2668,Z2668⟩,⟨Z3716,Z7170,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4066 u78 78),Z7421,(R u65 Z69 65)⟩,⟨Z1083,(R Z4986 u78 78),Z1083,Z1083⟩,⟨(R u7 Z1990 7),(R (R Z5689 u100 100) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6812,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4324 u100 100),Z7605,(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5242,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2304,Z5958,Z2304,Z2304⟩,⟨Z3359,Z6899,Z3359,Z3359⟩⟩,⟨⟨(R Z650 u78 78),Z4454,Z7828,(R Z650 u78 78)⟩,⟨Z1553,(R Z5450 u100 100),Z1553,Z1553⟩,⟨Z2567,Z6358,Z2567,Z2567⟩,⟨Z3575,Z7061,Z3575,Z3575⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z4644,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1714,(R Z5568 u112 112),Z1714,Z1714⟩,⟨Z2720,Z6735,Z2720,Z2720⟩,⟨Z3759,Z7213,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4093 u78 78) u112 112),Z7492,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1113,(R Z5017 u78 78),Z1113,Z1113⟩,⟨(R u121 Z2126 121),Z5764,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6837,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z512,Z4350,Z7665,Z512⟩,⟨Z1358,Z5273,Z1358,Z1358⟩,⟨(R Z2344 u125 125),Z6018,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3422,Z6937,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R Z4494 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1588 127),Z5482,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2611 u118 118),Z6442,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3616,Z7098,Z3616,Z3616⟩⟩,⟨⟨(R u20 Z926 20),Z4678,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1765,(R Z5608 u107 107),Z1765,Z1765⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6754 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3792,Z7266,Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,Z7295,(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z4695,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1782,Z5613,Z1782,Z1782⟩,⟨(R u62 Z2777 62),Z6760,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4098 u78 78),Z7501,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5024 u78 78) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2143,(R Z5772 u112 112),Z2143,Z2143⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6842 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),Z4363,(R Z7691 u28 28),(R u76 Z520 76)⟩,⟨Z1368,(R Z5280 u107 107),Z1368,Z1368⟩,⟨(R u62 Z2354 62),Z6042,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3430,Z6946,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R Z4554 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1594 127),(R Z5492 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2620,Z6486,Z2620,Z2620⟩,⟨Z3633,Z7105,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,Z7321,(R u65 Z25 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4935 u78 78),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1832,(R Z5636 u112 112),Z1832,Z1832⟩,⟨(R u127 Z2869 127),Z6780,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4199,(R Z7529 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z5049 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R Z5802 u107 107),Z2194,Z2194⟩,⟨(R u126 Z3209 126),Z6862,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4396 u112 112),(R Z7741 u28 28),(R u76 Z585 76)⟩,⟨(R u76 Z1430 76),Z5305,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6142,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3472,Z6970,Z3472,Z3472⟩⟩,⟨⟨Z774,Z4584,Z774,Z774⟩,⟨Z1643,(R Z5522 u100 100),Z1643,Z1643⟩,⟨Z2648,Z6626,Z2648,Z2648⟩,⟨Z3665,(R Z7135 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3899 u78 78),Z7399,(R u1 Z42 1)⟩,⟨Z1060,(R Z4971 u78 78),Z1060,Z1060⟩,⟨(R Z1923 u103 103),(R (R Z5674 u100 100) u107 107),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6797,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z387,Z4235,(R Z7588 u28 28),Z387⟩,⟨(R u20 Z1199 20),Z5227,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2248,(R Z5838 u112 112),Z2248,Z2248⟩,⟨Z3325,Z6887,Z3325,Z3325⟩⟩,⟨⟨Z609,(R Z4434 u107 107),Z7774,Z609⟩,⟨Z1487,(R Z5436 u112 112),Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R Z6254 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,Z7032,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z849 65),(R Z4623 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R (R Z5552 u107 107) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2676 20),(R Z6721 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3732,Z7179,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4074 u78 78) u100 100),(R Z7446 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R (R Z4994 u78 78) u100 100),Z1095,Z1095⟩,⟨(R u7 Z1997 7),(R Z5698 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6818,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4335 u107 107),Z7614,Z440⟩,⟨(R u121 Z1279 121),(R Z5250 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,Z5974,Z2319,Z2319⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩,⟨⟨Z661,(R Z4474 u100 100),Z661,Z661⟩,⟨Z1564,Z5467,Z1564,Z1564⟩,⟨(R Z2581 u58 58),Z6378,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3594,Z7071,Z3594,Z3594⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4655 u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1735 u38 38),Z5577,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2731,Z6742,Z2731,Z2731⟩,⟨Z3764,Z7223,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,Z7300,(R u1 Z11 1)⟩,⟨Z969,Z4704,Z969,Z969⟩,⟨Z1790,(R Z5619 u107 107),Z1790,Z1790⟩,⟨Z2837,Z6764,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4103 u78 78),Z7506,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5030 u78 78),Z1129,Z1129⟩,⟨(R Z2159 u58 58),Z5779,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3119 u128 128),(R Z6847 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4374 u100 100),Z7703,(R Z545 u107 107)⟩,⟨Z1374,Z5286,Z1374,Z1374⟩,⟨(R u62 Z2367 62),Z6074,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,Z6950,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),Z4560,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,Z5499,Z1600,Z1600⟩,⟨Z2630,(R Z6542 u28 28),Z2630,Z2630⟩,⟨Z3642,Z7112,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R Z7333 u28 28),(R u65 Z29 65)⟩,⟨Z1036,(R Z4956 u78 78),Z1036,Z1036⟩,⟨(R Z1839 u40 40),Z5643,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6784,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4208 u100 100),Z7550,(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5210 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,(R Z5809 u107 107),Z2202,Z2202⟩,⟨(R u127 Z3256 127),Z6867,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z589 76),Z4403,(R Z7750 u28 28),(R u76 Z589 76)⟩,⟨Z1461,Z5421,Z1461,Z1461⟩,⟨(R (R Z2478 u40 40) u64 64),Z6178,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3509,Z6983,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4595 u107 107) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1654 u128 128),(R Z5526 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2660,Z6666,Z2660,Z2660⟩,⟨Z3703,Z7150,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4053 u78 78),Z7411,(R u65 Z62 65)⟩,⟨Z1072,(R Z4977 u78 78),Z1072,Z1072⟩,⟨(R u102 Z1957 102),(R (R Z5680 u100 100) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2953 121),Z6804,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4240,(R Z7593 u28 28),(R u1 Z398 1)⟩,⟨(R u120 Z1223 120),Z5231,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,(R Z5845 u112 112),Z2256,Z2256⟩,⟨Z3337,(R Z6891 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z637,(R Z4443 u112 112),Z7801,Z637⟩,⟨(R Z1497 u125 125),Z5441,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2548 121),Z6294,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,Z7051,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),Z4628,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R Z5557 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2686 20),Z6725,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3738,Z7193,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4083 u78 78),Z7466,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z4998 u78 78) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),(R Z5755 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z6823,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4340,Z7622,(R u26 Z459 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5254 u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2325,(R Z5990 u28 28),Z2325,Z2325⟩,⟨Z3386,Z6923,Z3386,Z3386⟩⟩,⟨⟨(R Z675 u30 30),(R Z4482 u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1579 u63 63),(R Z5473 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2586 u58 58),Z6398,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3608,Z7075,Z3608,Z3608⟩⟩,⟨⟨(R Z915 u90 90),(R Z4660 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1744 102),(R (R Z5589 u100 100) u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2743,Z6747,Z2743,Z2743⟩,⟨Z3780,Z7241,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,Z7307,(R u1 Z16 1)⟩,⟨(R u20 Z976 20),(R (R Z4925 u78 78) u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5625 u112 112),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6768,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4108 u78 78),Z7515,(R Z269 u38 38)⟩,⟨(R u7 Z1139 7),(R (R Z5036 u78 78) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,(R Z5790 u107 107),Z2166,Z2166⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6852,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z577 76),Z4384,Z7710,(R u76 Z577 76)⟩,⟨Z1388,(R Z5292 u112 112),Z1388,Z1388⟩,⟨Z2401,Z6106,Z2401,Z2401⟩,⟨Z3452,Z6959,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),Z4567,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5511,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2637,(R Z6562 u28 28),Z2637,Z2637⟩,⟨Z3649,Z7121,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R Z7356 u28 28),(R u65 Z33 65)⟩,⟨Z1046,(R Z4960 u78 78),Z1046,Z1046⟩,⟨Z1871,(R Z5664 u100 100),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6789,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4220 u107 107),Z7576,(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5215 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,(R Z5819 u112 112),Z2210,Z2210⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6878,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4408,(R Z7755 u28 28),(R u76 Z593 76)⟩,⟨(R Z1472 u30 30),Z5425,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2512 57),Z6202,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,Z6990,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R Z4600 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1658 u128 128),(R Z5542 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2664,Z6713,Z2664,Z2664⟩,⟨Z3712,Z7161,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4062 u78 78),Z7415,(R u65 Z66 65)⟩,⟨Z1077,(R Z4983 u78 78),Z1077,Z1077⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5685 u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u121 Z2961 121),Z6809,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4316,Z7598,(R u65 Z421 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5238 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u76 Z2284 76),Z5864,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩,⟨⟨(R Z646 u78 78),Z4450,Z7815,(R Z646 u78 78)⟩,⟨(R u126 Z1535 126),(R (R Z5447 u100 100) u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3570,(R Z7058 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u26 Z873 26),Z4636,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u65 Z1704 65),Z5564,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2703 120),Z6731,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3756,Z7203,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4090 u78 78),Z7489,(R u20 Z157 20)⟩,⟨Z1107,(R (R Z5014 u78 78) u112 112),Z1107,Z1107⟩,⟨(R u121 Z2115 121),(R Z5761 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z6832,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4344 u112 112),(R Z7646 u28 28),(R u76 Z481 76)⟩,⟨Z1341,(R Z5270 u112 112),Z1341,Z1341⟩,⟨Z2336,Z6006,Z2336,Z2336⟩,⟨Z3413,Z6933,Z3413,Z3413⟩⟩,⟨⟨Z705,(R Z4490 u100 100),Z705,Z705⟩,⟨(R u127 Z1583 127),(R Z5477 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2602,Z6422,Z2602,Z2602⟩,⟨Z3613,Z7095,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z919 20),Z4674,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u102 Z1757 102),(R Z5593 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2758,Z6751,Z2758,Z2758⟩,⟨Z3786,(R Z7255 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,Z7311,(R u65 Z21 65)⟩,⟨(R u20 Z983 20),(R (R Z4930 u78 78) u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1822,Z5630,Z1822,Z1822⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6772,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4116 u78 78),(R Z7523 u28 28),(R u102 Z292 102)⟩,⟨(R u7 Z1146 7),(R Z5042 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,(R (R Z5796 u107 107) u112 112),Z2185,Z2185⟩,⟨(R u62 Z3191 62),Z6857,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z581 76),Z4391,Z7728,(R u76 Z581 76)⟩,⟨Z1392,Z5298,Z1392,Z1392⟩,⟨Z2408,Z6122,Z2408,Z2408⟩,⟨Z3458,Z6964,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),Z4575,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1635,Z5515,Z1635,Z1635⟩,⟨Z2643,Z6602,Z2643,Z2643⟩,⟨Z3656,Z7127,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,Z7370,(R u1 Z37 1)⟩,⟨Z1053,(R Z4966 u78 78),Z1053,Z1053⟩,⟨(R u102 Z1902 102),(R Z5668 u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2944 57),Z6793,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4227 u112 112),Z7580,(R u7 Z337 7)⟩,⟨Z1184,Z5220,Z1184,Z1184⟩,⟨Z2243,Z5826,Z2243,Z2243⟩,⟨Z3320,Z6883,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z597 76),(R Z4423 u100 100),(R Z7765 u28 28),(R u76 Z597 76)⟩,⟨Z1478,(R Z5431 u100 100),Z1478,Z1478⟩,⟨(R u57 Z2524 57),Z6226,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3527,Z7014,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),(R Z4608 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),Z5546,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2669,Z6717,Z2669,Z2669⟩,⟨Z3718,Z7172,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4067 u78 78),Z7436,(R u65 Z70 65)⟩,⟨Z1086,(R Z4987 u78 78),Z1086,Z1086⟩,⟨(R u7 Z1992 7),(R (R Z5691 u100 100) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6814,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4330,Z7606,(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),Z5243,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,Z5962,Z2310,Z2310⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩,⟨⟨Z651,Z4455,Z7830,Z651⟩,⟨Z1554,(R Z5452 u100 100),Z1554,Z1554⟩,⟨Z2570,(R Z6362 u28 28),Z2570,Z2570⟩,⟨Z3579,Z7062,Z3579,Z3579⟩⟩,⟨⟨(R u26 Z882 26),(R Z4650 u112 112),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1715,(R Z5570 u112 112),Z1715,Z1715⟩,⟨Z2722,Z6737,Z2722,Z2722⟩,⟨Z3760,Z7216,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4094 u78 78) u112 112),Z7494,Z194⟩,⟨Z1114,(R Z5019 u78 78),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z5766,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z6838,Z3071,Z3071⟩⟩,⟨⟨(R Z514 u12 12),Z4351,Z7674,(R Z514 u12 12)⟩,⟨Z1361,Z5275,Z1361,Z1361⟩,⟨(R Z2345 u125 125),Z6022,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3424,Z6938,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R Z4496 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1589 127),Z5486,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2612 u118 118),Z6446,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3618,Z7099,Z3618,Z3618⟩⟩,⟨⟨Z928,Z4680,Z928,Z928⟩,⟨Z1767,Z5609,Z1767,Z1767⟩,⟨(R (R Z2767 u118 118) u125 125),Z6755,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3801,Z7270,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R Z7297 u28 28),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),Z4696,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1787,Z5615,Z1787,Z1787⟩,⟨(R u62 Z2781 62),Z6761,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4099 u78 78),(R Z7502 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5025 u78 78) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2145,Z5774,Z2145,Z2145⟩,⟨Z3107,(R Z6844 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z522 76),Z4364,(R Z7693 u28 28),(R u76 Z522 76)⟩,⟨Z1369,(R Z5281 u107 107),Z1369,Z1369⟩,⟨(R u62 Z2358 62),Z6046,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,Z6947,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R Z4555 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1595 127),Z5494,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2623,Z6502,Z2623,Z2623⟩,⟨Z3635,Z7106,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7322 u28 28),(R u65 Z26 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4952 u78 78),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6781,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4200,(R Z7530 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5052 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,(R Z5803 u107 107),Z2196,Z2196⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6863,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),Z4399,(R Z7744 u28 28),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),Z5308,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2461,Z6154,Z2461,Z2461⟩,⟨Z3500,(R Z6972 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z778,(R Z4590 u107 107),Z778,Z778⟩,⟨Z1644,(R (R Z5523 u100 100) u107 107),Z1644,Z1644⟩,⟨Z2649,Z6638,Z2649,Z2649⟩,⟨Z3666,(R Z7136 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3939 u107 107),Z7400,(R u1 Z43 1)⟩,⟨Z1064,(R (R Z4972 u78 78) u112 112),Z1064,Z1064⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5675 u100 100) u107 107),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2949 121),Z6799,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4236,(R Z7589 u28 28),(R u1 Z389 1)⟩,⟨(R Z1206 u56 56),(R Z5228 u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2250,(R Z5839 u112 112),Z2250,Z2250⟩,⟨Z3326,Z6888,Z3326,Z3326⟩⟩,⟨⟨Z620,(R Z4435 u107 107),Z7780,Z620⟩,⟨Z1490,Z5437,Z1490,Z1490⟩,⟨(R u121 Z2542 121),Z6262,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z7034,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R Z4624 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R Z5553 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,Z6722,Z2680,Z2680⟩,⟨Z3733,Z7180,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4075 u78 78) u100 100),(R Z7449 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z4995 u78 78) u100 100) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,(R Z5700 u100 100),Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z6819 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4336 u107 107),Z7616,(R u26 Z446 26)⟩,⟨(R u121 Z1280 121),(R (R Z5251 u100 100) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,Z5978,Z2320,Z2320⟩,⟨Z3382,Z6920,Z3382,Z3382⟩⟩,⟨⟨Z663,(R Z4476 u100 100),Z663,Z663⟩,⟨Z1565,Z5468,Z1565,Z1565⟩,⟨(R Z2582 u58 58),Z6386,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3595,(R Z7072 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4656 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1736,Z5579,Z1736,Z1736⟩,⟨Z2735,Z6744,Z2735,Z2735⟩,⟨Z3775,Z7225,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,Z7301,(R u1 Z12 1)⟩,⟨(R u20 Z971 20),Z4716,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1791,(R Z5620 u107 107),Z1791,Z1791⟩,⟨Z2838,Z6765,Z2838,Z2838⟩⟩,⟨⟨Z247,(R Z4104 u78 78),(R Z7512 u28 28),Z247⟩,⟨(R u7 Z1132 7),(R Z5031 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u58 58),Z5781,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3120 u128 128),Z6848,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4375 u100 100),Z7705,(R u76 Z573 76)⟩,⟨Z1375,Z5287,Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z6086,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z6953,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),(R Z4562 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,Z5501,Z1606,Z1606⟩,⟨Z2632,(R Z6546 u28 28),Z2632,Z2632⟩,⟨Z3644,Z7116,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7337,(R u65 Z30 65)⟩,⟨Z1038,(R (R Z4957 u78 78) u107 107),Z1038,Z1038⟩,⟨Z1842,Z5645,Z1842,Z1842⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6785,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4215,Z7562,(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5212,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,(R Z5812 u107 107),Z2204,Z2204⟩,⟨(R u127 Z3257 127),Z6868,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z590 76),Z4404,(R Z7751 u28 28),(R u76 Z590 76)⟩,⟨(R Z1469 u30 30),(R Z5422 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6190,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3512,Z6984,Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R (R Z4596 u107 107) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨(R Z1655 u128 128),(R Z5527 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2661,Z6690,Z2661,Z2661⟩,⟨Z3707,Z7152,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4054 u78 78),Z7412,(R u65 Z63 65)⟩,⟨Z1073,(R (R Z4979 u78 78) u100 100),Z1073,Z1073⟩,⟨(R u102 Z1959 102),(R Z5681 u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2955 121),Z6806,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4247,(R Z7594 u28 28),(R u1 Z402 1)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5233,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2259,(R Z5848 u112 112),Z2259,Z2259⟩,⟨Z3339,Z6892,Z3339,Z3339⟩⟩,⟨⟨Z638,Z4446,Z7806,Z638⟩,⟨(R Z1498 u125 125),(R Z5444 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2550 121),(R Z6310 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,Z7055,Z3566,Z3566⟩⟩,⟨⟨Z859,Z4630,Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5559 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2693 120),Z6728,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3739,Z7194,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4084 u78 78),Z7470,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R Z5000 u78 78) u100 100),Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R Z5756 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),(R Z6829 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4341 u112 112),Z7628,(R u26 Z460 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5256 u100 100),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2330,Z5995,Z2330,Z2330⟩,⟨Z3388,Z6924,Z3388,Z3388⟩⟩,⟨⟨(R Z676 u30 30),(R Z4484 u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1580,(R (R Z5474 u107 107) u112 112),Z1580,Z1580⟩,⟨Z2589,(R Z6410 u28 28),Z2589,Z2589⟩,⟨Z3610,Z7078,Z3610,Z3610⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4666 u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1746,(R Z5590 u100 100),Z1746,Z1746⟩,⟨Z2744,Z6748,Z2744,Z2744⟩,⟨Z3782,Z7244,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,Z7308,(R u1 Z18 1)⟩,⟨(R u20 Z977 20),(R Z4927 u78 78),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5626,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 Z2852 120),(R Z6769 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4113 u78 78),Z7518,(R Z270 u38 38)⟩,⟨(R u7 Z1141 7),(R (R Z5037 u78 78) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z5791 u107 107),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6854,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4386 u107 107),Z7711,(R u76 Z578 76)⟩,⟨Z1389,(R Z5293 u112 112),Z1389,Z1389⟩,⟨Z2402,Z6110,Z2402,Z2402⟩,⟨Z3454,Z6960,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z746 71),Z4570,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5512 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2638,Z6570,Z2638,Z2638⟩,⟨Z3651,Z7122,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7360 u28 28),(R u65 Z34 65)⟩,⟨Z1049,(R Z4961 u78 78),Z1049,Z1049⟩,⟨(R Z1893 u38 38),(R (R Z5665 u100 100) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2941 57),Z6790,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4223,Z7577,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1177,Z5216,Z1177,Z1177⟩,⟨Z2212,(R Z5821 u112 112),Z2212,Z2212⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6879,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),Z4415,(R Z7757 u28 28),(R u76 Z594 76)⟩,⟨Z1474,Z5426,Z1474,Z1474⟩,⟨(R u57 Z2518 57),Z6206,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,(R Z6999 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z819 1),(R Z4602 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1659,Z5543,Z1659,Z1659⟩,⟨Z2665,Z6714,Z2665,Z2665⟩,⟨Z3713,Z7162,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4063 u78 78),Z7416,(R u65 Z67 65)⟩,⟨Z1079,(R (R Z4984 u78 78) u112 112),Z1079,Z1079⟩,⟨(R u102 Z1968 102),(R (R Z5687 u100 100) u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2962 121),Z6810,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4319,Z7603,(R u65 Z422 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5239,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z5939,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3353,Z6897,Z3353,Z3353⟩⟩,⟨⟨(R Z647 u78 78),Z4451,Z7817,(R Z647 u78 78)⟩,⟨(R u126 Z1541 126),(R Z5448 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2563,Z6351,Z2563,Z2563⟩,⟨Z3572,Z7059,Z3572,Z3572⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z4642,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1706,(R Z5566 u112 112),Z1706,Z1706⟩,⟨(R (R Z2716 u84 84) u100 100),Z6732,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3757,Z7204,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4091 u78 78),Z7490,(R u20 Z160 20)⟩,⟨Z1108,(R Z5015 u78 78),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z5762,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6833,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4347,(R Z7648 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1353,Z5271,Z1353,Z1353⟩,⟨Z2339,Z6014,Z2339,Z2339⟩,⟨Z3415,Z6934,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),(R Z4491 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1585,(R Z5479 u107 107),Z1585,Z1585⟩,⟨(R Z2607 u118 118),Z6434,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3614,Z7096,Z3614,Z3614⟩⟩,⟨⟨(R u20 Z922 20),Z4675,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1758,(R Z5594 u100 100),Z1758,Z1758⟩,⟨Z2761,Z6752,Z2761,Z2761⟩,⟨Z3787,Z7258,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7314,(R u65 Z22 65)⟩,⟨(R u20 Z986 20),(R Z4931 u78 78),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1826,(R Z5632 u112 112),Z1826,Z1826⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6773,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4194,(R Z7524 u28 28),(R (R Z294 u72 72) u78 78)⟩,⟨(R u7 Z1148 7),(R Z5043 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,(R (R Z5797 u107 107) u112 112),Z2186,Z2186⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6859,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4392,(R Z7734 u28 28),(R u76 Z582 76)⟩,⟨Z1393,Z5299,Z1393,Z1393⟩,⟨Z2423,(R Z6130 u28 28),Z2423,Z2423⟩,⟨Z3469,Z6965,Z3469,Z3469⟩⟩,⟨⟨Z754,Z4576,Z754,Z754⟩,⟨Z1637,Z5516,Z1637,Z1637⟩,⟨Z2645,Z6606,Z2645,Z2645⟩,⟨Z3658,(R Z7129 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7375,(R u1 Z38 1)⟩,⟨Z1054,(R (R Z4967 u78 78) u100 100),Z1054,Z1054⟩,⟨(R u102 Z1903 102),(R Z5670 u100 100),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2945 57),Z6794,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4228 u112 112),Z7581,(R u7 Z339 7)⟩,⟨(R u20 Z1187 20),(R Z5223 u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2244,Z5828,Z2244,Z2244⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z598 76),(R Z4424 u100 100),(R Z7766 u28 28),(R u76 Z598 76)⟩,⟨Z1481,Z5433,Z1481,Z1481⟩,⟨(R u57 Z2525 57),Z6230,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3528,Z7018,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R Z4614 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5547,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2670 20),Z6718,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3719,Z7173,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4068 u78 78),Z7437,(R u65 Z71 65)⟩,⟨Z1088,(R Z4989 u78 78),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z5693 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6815,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4331,Z7608,(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5245,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2313,Z5963,Z2313,Z2313⟩,⟨Z3373,Z6901,Z3373,Z3373⟩⟩,⟨⟨Z653,Z4462,Z7838,Z653⟩,⟨Z1555,(R Z5464 u107 107),Z1555,Z1555⟩,⟨Z2572,Z6366,Z2572,Z2572⟩,⟨Z3589,Z7064,Z3589,Z3589⟩⟩,⟨⟨(R u26 Z884 26),(R Z4651 u112 112),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1726,Z5572,Z1726,Z1726⟩,⟨Z2725,(R Z6738 u28 28),Z2725,Z2725⟩,⟨Z3761,(R Z7217 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4095 u78 78) u112 112),Z7497,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R (R Z5021 u78 78) u107 107),Z1116,Z1116⟩,⟨(R Z2131 u107 107),(R Z5768 u112 112),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6839 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4354,Z7683,(R Z515 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5277 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),Z6026,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3425,Z6939,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R Z4498 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R Z5488 u112 112),Z1590,Z1590⟩,⟨Z2613,Z6462,Z2613,Z2613⟩,⟨Z3619,Z7100,Z3619,Z3619⟩⟩,⟨⟨Z943,Z4685,Z943,Z943⟩,⟨Z1770,(R Z5610 u112 112),Z1770,Z1770⟩,⟨(R (R Z2769 u118 118) u125 125),Z6756,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3803,Z7276,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,Z7298,(R u1 Z7 1)⟩,⟨(R Z967 u84 84),Z4702,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1788,(R Z5617 u107 107),Z1788,Z1788⟩,⟨(R u62 Z2790 62),Z6762,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4100 u78 78),Z7503,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5027 u78 78) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2151,Z5775,Z2151,Z2151⟩,⟨Z3117,(R Z6845 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z525 76),Z4371,(R Z7695 u28 28),(R u76 Z525 76)⟩,⟨Z1372,(R Z5283 u107 107),Z1372,Z1372⟩,⟨(R u62 Z2360 62),(R Z6062 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,Z6948,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R Z4556 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1597 127),Z5495,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2625,Z6506,Z2625,Z2625⟩,⟨Z3637,Z7107,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z7324,(R u65 Z27 65)⟩,⟨Z1023,(R Z4953 u78 78),Z1023,Z1023⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨(R u120 Z2911 120),Z6782,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4203,Z7537,(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5208,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,(R Z5805 u107 107),Z2198,Z2198⟩,⟨(R u127 Z3254 127),Z6865,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z587 76),Z4400,(R Z7746 u28 28),(R u76 Z587 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5418,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6158,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3503,Z6976,Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),(R Z4592 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1646,(R Z5524 u100 100),Z1646,Z1646⟩,⟨Z2656,Z6646,Z2656,Z2656⟩,⟨Z3668,Z7145,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3947 u112 112),(R Z7401 u28 28),(R u1 Z44 1)⟩,⟨Z1067,(R Z4973 u78 78),Z1067,Z1067⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5676 u100 100) u107 107),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u121 Z2951 121),Z6800,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4238,(R Z7590 u28 28),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),Z5229,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2253,(R Z5841 u112 112),Z2253,Z2253⟩,⟨Z3327,Z6889,Z3327,Z3327⟩⟩,⟨⟨Z621,(R Z4436 u107 107),Z7792,Z621⟩,⟨(R Z1495 u125 125),Z5438,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2544 121),Z6278,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3550,Z7037,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),Z4626,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z5554 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2681 20),Z6723,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3735,Z7181,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4076 u78 78) u100 100),(R Z7451 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z4996 u78 78) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5703 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6820,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z450 26),Z4338,Z7619,(R u26 Z450 26)⟩,⟨(R Z1282 u90 90),(R Z5252 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2321,Z5979,Z2321,Z2321⟩,⟨Z3384,Z6921,Z3384,Z3384⟩⟩,⟨⟨Z665,(R (R Z4478 u100 100) u107 107),Z665,Z665⟩,⟨Z1574,Z5469,Z1574,Z1574⟩,⟨(R Z2584 u58 58),Z6390,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3596,Z7073,Z3596,Z3596⟩⟩,⟨⟨(R Z913 u84 84),(R Z4658 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1737 u38 38),Z5582,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2740,Z6745,Z2740,Z2740⟩,⟨Z3776,(R Z7228 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,Z7303,(R u1 Z14 1)⟩,⟨(R u20 Z973 20),(R Z4922 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5621 u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2848 u56 56),Z6766,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z261,(R Z4106 u78 78),Z7513,Z261⟩,⟨(R u7 Z1135 7),(R Z5032 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u58 58),Z5784,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3121,Z6849,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z574 76),(R Z4376 u100 100),Z7706,(R u76 Z574 76)⟩,⟨Z1376,Z5288,Z1376,Z1376⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6094,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3449,Z6957,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z740 71),(R Z4564 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,Z5504,Z1614,Z1614⟩,⟨Z2634,(R Z6554 u28 28),Z2634,Z2634⟩,⟨Z3645,(R Z7118 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7345,(R u65 Z31 65)⟩,⟨Z1041,(R Z4958 u78 78),Z1041,Z1041⟩,⟨(R Z1843 u40 40),Z5648,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2938 57),Z6786,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4216,Z7566,(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5213 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R Z5817 u112 112),Z2207,Z2207⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6872,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z591 76),Z4406,(R Z7752 u28 28),(R u76 Z591 76)⟩,⟨(R Z1470 u30 30),Z5423,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2507,(R Z6194 u28 28),Z2507,Z2507⟩,⟨Z3515,Z6985,Z3515,Z3515⟩⟩,⟨⟨Z811,(R Z4598 u107 107),Z811,Z811⟩,⟨(R Z1656 u128 128),(R Z5528 u100 100),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2662,Z6694,Z2662,Z2662⟩,⟨Z3708,Z7154,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4055 u78 78),(R Z7413 u28 28),(R u65 Z64 65)⟩,⟨Z1075,(R Z4981 u78 78),Z1075,Z1075⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5682 u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u121 Z2956 121),Z6807,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,(R Z7595 u28 28),(R u65 Z415 65)⟩,⟨Z1235,(R Z5235 u100 100),Z1235,Z1235⟩,⟨(R Z2264 u12 12),Z5855,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3341,Z6893,Z3341,Z3341⟩⟩,⟨⟨Z641,Z4447,Z7813,Z641⟩,⟨(R Z1499 u125 125),(R (R Z5445 u100 100) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2551 121),Z6334,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,Z7056,Z3568,Z3568⟩⟩,⟨⟨Z864,Z4631,Z864,Z864⟩,⟨(R u65 Z1701 65),Z5560,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,Z6729,Z2694,Z2694⟩,⟨Z3741,Z7200,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4086 u78 78) u107 107),Z7472,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,(R (R Z5012 u78 78) u107 107),Z1104,Z1104⟩,⟨(R u57 Z2100 57),(R Z5757 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6830,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4342 u112 112),Z7629,(R Z462 u12 12)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5268 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2332,Z5998,Z2332,Z2332⟩,⟨Z3390,Z6925,Z3390,Z3390⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4486 u100 100) u112 112),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1581,(R Z5475 u107 107),Z1581,Z1581⟩,⟨Z2590,(R Z6411 u28 28),Z2590,Z2590⟩,⟨Z3611,Z7082,Z3611,Z3611⟩⟩,⟨⟨Z917,(R Z4667 u112 112),Z917,Z917⟩,⟨(R u102 Z1755 102),(R (R Z5591 u100 100) u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2745,Z6749,Z2745,Z2745⟩,⟨Z3783,Z7246,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,Z7309,(R u65 Z19 65)⟩,⟨(R u20 Z980 20),(R (R Z4928 u78 78) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1820,Z5627,Z1820,Z1820⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6770,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4114 u78 78),Z7520,(R Z271 u38 38)⟩,⟨(R u7 Z1143 7),(R (R Z5038 u78 78) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,(R Z5792 u107 107),Z2177,Z2177⟩,⟨(R u62 Z3181 62),Z6855,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4387 u107 107),Z7714,(R u76 Z579 76)⟩,⟨Z1390,(R Z5294 u112 112),Z1390,Z1390⟩,⟨Z2403,Z6114,Z2403,Z2403⟩,⟨Z3455,(R Z6961 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z748 71),Z4571,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1633,Z5513,Z1633,Z1633⟩,⟨Z2639,Z6586,Z2639,Z2639⟩,⟨Z3652,Z7124,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7361 u28 28),Z35⟩,⟨Z1050,(R Z4962 u78 78),Z1050,Z1050⟩,⟨(R Z1894 u38 38),(R Z5666 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2942 57),Z6791,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4224,(R Z7578 u28 28),(R u7 Z335 7)⟩,⟨Z1182,Z5217,Z1182,Z1182⟩,⟨Z2213,Z5823,Z2213,Z2213⟩,⟨Z3317,Z6880,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z595 76),Z4416,(R Z7763 u28 28),(R u76 Z595 76)⟩,⟨Z1475,Z5427,Z1475,Z1475⟩,⟨(R u57 Z2521 57),Z6218,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z7007,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),(R Z4603 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5544 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6715,Z2666,Z2666⟩,⟨Z3715,Z7168,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4064 u78 78),Z7419,(R u65 Z68 65)⟩,⟨Z1082,(R Z4985 u78 78),Z1082,Z1082⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5688 u100 100) u112 112),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2963 121),Z6811,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4322 u100 100),Z7604,(R u65 Z424 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5241,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨Z3355,Z6898,Z3355,Z3355⟩⟩,⟨⟨(R Z649 u78 78),Z4452,Z7827,(R Z649 u78 78)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5449 u100 100),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2566,Z6354,Z2566,Z2566⟩,⟨Z3574,Z7060,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z877 20),Z4643,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1712,(R Z5567 u112 112),Z1712,Z1712⟩,⟨Z2719,Z6733,Z2719,Z2719⟩,⟨Z3758,(R Z7205 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4092 u78 78),(R Z7491 u28 28),(R Z163 u12 12)⟩,⟨Z1110,(R Z5016 u78 78),Z1110,Z1110⟩,⟨(R u121 Z2119 121),Z5763,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6835,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z493,Z4348,(R Z7650 u28 28),Z493⟩,⟨Z1355,Z5272,Z1355,Z1355⟩,⟨(R Z2342 u125 125),Z6015,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3417,(R Z6936 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z710 7),(R Z4492 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1586 127),(R Z5481 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2608 u118 118),Z6435,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3615,(R Z7097 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u20 Z924 20),Z4676,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1762 u100 100),(R Z5596 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2764,Z6753,Z2764,Z2764⟩,⟨Z3789,Z7265,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7318,(R u65 Z23 65)⟩,⟨(R u20 Z989 20),(R Z4932 u78 78),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1827,(R Z5633 u112 112),Z1827,Z1827⟩,⟨(R u127 Z2862 127),Z6777,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4195,(R Z7525 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5045 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,(R (R Z5798 u107 107) u112 112),Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z6860,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4393 u112 112),(R Z7737 u28 28),(R u76 Z583 76)⟩,⟨(R u76 Z1426 76),Z5301,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2427 u63 63),Z6134,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3470,Z6967,Z3470,Z3470⟩⟩,⟨⟨Z758,Z4582,Z758,Z758⟩,⟨Z1638,Z5517,Z1638,Z1638⟩,⟨Z2646,Z6614,Z2646,Z2646⟩,⟨Z3661,(R Z7130 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7393,(R u1 Z39 1)⟩,⟨Z1056,(R Z4969 u78 78),Z1056,Z1056⟩,⟨(R u102 Z1905 102),(R (R Z5672 u100 100) u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2946 57),Z6795,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4231,Z7584,(R u7 Z340 7)⟩,⟨(R u20 Z1193 20),Z5225,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2245,Z5830,Z2245,Z2245⟩,⟨Z3323,Z6885,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4431,(R Z7768 u28 28),Z599⟩,⟨Z1484,(R Z5434 u107 107),Z1484,Z1484⟩,⟨(R u121 Z2535 121),Z6234,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7020,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),(R Z4615 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),Z5549,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2674,Z6719,Z2674,Z2674⟩,⟨Z3722,Z7174,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R Z4071 u78 78),Z7442,Z88⟩,⟨Z1089,(R (R Z4992 u78 78) u100 100),Z1089,Z1089⟩,⟨(R u7 Z1995 7),(R Z5694 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6816,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4332,Z7610,(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5248 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2316,Z5970,Z2316,Z2316⟩,⟨Z3375,Z6909,Z3375,Z3375⟩⟩,⟨⟨Z654,Z4463,Z7849,Z654⟩,⟨Z1558,Z5465,Z1558,Z1558⟩,⟨Z2576,Z6370,Z2576,Z2576⟩,⟨Z3591,Z7069,Z3591,Z3591⟩⟩,⟨⟨Z897,(R Z4652 u112 112),Z897,Z897⟩,⟨Z1727,Z5573,Z1727,Z1727⟩,⟨Z2726,Z6740,Z2726,Z2726⟩,⟨Z3762,Z7219,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4096 u78 78) u112 112),Z7499,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R (R Z5022 u78 78) u107 107) u112 112),Z1119,Z1119⟩,⟨Z2136,(R Z5769 u112 112),Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6840 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4356,(R Z7689 u28 28),(R Z518 u12 12)⟩,⟨(R Z1364 u28 28),(R (R Z5278 u107 107) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2348,Z6030,Z2348,Z2348⟩,⟨Z3427,Z6942,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R Z4506 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z5489 u112 112),Z1591,Z1591⟩,⟨Z2616,Z6466,Z2616,Z2616⟩,⟨Z3620,Z7101,Z3620,Z3620⟩⟩,⟨⟨Z956,Z4687,Z956,Z956⟩,⟨Z1771,Z5611,Z1771,Z1771⟩,⟨(R (R Z2770 u118 118) u125 125),Z6757,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3805,Z7288,Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39895 ok39895)
