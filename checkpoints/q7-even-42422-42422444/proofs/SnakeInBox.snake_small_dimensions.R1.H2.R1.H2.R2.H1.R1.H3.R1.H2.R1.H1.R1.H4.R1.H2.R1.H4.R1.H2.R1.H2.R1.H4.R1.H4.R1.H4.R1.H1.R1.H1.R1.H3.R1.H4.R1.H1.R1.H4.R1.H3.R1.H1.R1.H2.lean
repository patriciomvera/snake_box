import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s34653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 109963377033240) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 8855464081656258527296) (lf 14161584323) (lf 14161584323)) (node (lf 15906726117) (lf 7969660049559096819724) (lf 15906726117) (lf 15906726117))) (node (node (lf 13490004101) (lf 13422878744) (lf 13490004101) (lf 13490004101)) (node (lf 101166882275464) (lf 1144013271868620852) (lf 101166882275464) (lf 101166882275464)) (node (lf 15839346884) (lf 1117021365079048298) (lf 15839346884) (lf 15839346884)) (node (lf 2007251) (lf 891795194960723990) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 1080962875676033076) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 8412580083304722071596) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068487) (lf 1103473178237517846) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249018097) (lf 130849266335806) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330573015638421454856) (lf 131956026171504) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1107986125593821334) (lf 8855464075059188760628) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15772459235) (lf 1103500669115629636) (lf 15772459235) (lf 15772459235)) (lf 3195179))) (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 128656283090968) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 1144031966519083094) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324303) (lf 828747003763834900) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1206988890464952330) (lf 98966516588596) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 26941055131661) (lf 1116998271174115392) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 9372026979807314968678) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 101165807829024) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1080963973643681803) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1053962171115716652) (lf 1466419) (lf 1466419)) (node (lf 136903762043081) (lf 134702523744288) (lf 136903762043081) (lf 136903762043081)) (lf 3547567)) (node (node (lf 88521223397517) (lf 1053968763756265483) (lf 88521223397517) (lf 88521223397517)) (node (lf 12617859226) (lf 963880283634581558) (lf 12617859226) (lf 12617859226)) (node (lf 1099008066820014244) (lf 666607515802435592) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391797))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1053967664244621336) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044291) (lf 1080992566852059242) (lf 127008023044291) (lf 127008023044291)) (node (lf 140203907735727) (lf 891813891221798932) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 81605370723245044590002182) (lf 126454307012619) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 126458468204646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 1103490769484300296) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 909828290939273254) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 1144019867529101376) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 8412535051706494795828) (lf 29140480991253) (lf 29140480991253)) (node (lf 12913288357382309134366) (lf 1103478676869480486) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3244303)) (node (node (lf 4228128799) (lf 1144050653250650123) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956079) (lf 1080983769551077430) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108016365720846534) (lf 7231871349203642138632) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 109962706780204) (lf 127005875364007) (lf 127005875364007)) (node (lf 118760746287240) (lf 9150621006130030886998) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856716849) (lf 747680005676646422) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 1080958476085461003) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1144042958682570858) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 1103464382010146836) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753864851644) (lf 999895880608383024) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 963857191810515078) (lf 1026938371845161046) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1499191) (lf 1080973873812209716) (lf 1499191) (lf 1499191)) (node (lf 9371950412022486253726) (lf 134701986218032) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277083)) (node (node (lf 35736342700049) (lf 119858310512664) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197695665) (lf 1026930679088971840) (lf 141300197695665) (lf 141300197695665)) (node (lf 1630363545429098570) (lf 7969885227341442498568) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3178833)))) (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 1080963973643681816) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 9150620994035402981440) (lf 15235342531) (lf 15235342531)) (node (lf 1974509) (lf 7453178237092054122508) (lf 1974509) (lf 1974509))) (node (node (lf 106507) (lf 125353386082328) (lf 106507) (lf 106507)) (node (lf 10994736874783047434250) (lf 1035927980323160118) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15839297676) (lf 1144050659424714872) (lf 15839297676) (lf 15839297676)) (node (lf 2023603) (lf 828753601236353050) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1144013269854748683) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 119860190609452) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571270) (lf 1103489670912180246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248952513) (lf 8781623065464292442182) (lf 17248952513) (lf 17248952513))) (node (node (lf 1270031589404983306) (lf 136354072559627) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953526455) (lf 8855473082258443518004) (lf 12953526455) (lf 12953526455)) (node (lf 15504007363) (lf 1103512763877933126) (lf 15504007363) (lf 15504007363)) (lf 3391789))) (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 1026938369496236056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687948871) (lf 131956026703984) (lf 56630687948871) (lf 56630687948871)) (node (lf 110620845065368920025317422) (lf 7969714097152671875092) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537246853) (lf 100066028249142) (lf 10537246853) (lf 10537246853)) (node (lf 1351106279510458404) (lf 126457260245094) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 9372063014101892137072) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 87966299439136) (lf 7986798679) (lf 7986798679))) (node (node (lf 3556941843) (lf 109964048203787) (lf 3556941843) (lf 3556941843)) (node (lf 3691405347) (lf 9150611975841031946284) (lf 3691405347) (lf 3691405347)) (node (lf 122610245001371) (lf 134700912476192) (lf 122610245001371) (lf 122610245001371)) (lf 3227913)) (node (node (lf 88521223348365) (lf 1144040758250029158) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548469) (lf 1080973873946427446) (lf 1548469) (lf 1548469)) (node (lf 7449927719) (lf 5903633718300100444168) (lf 7449927719) (lf 7449927719)) (lf 3522869))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 1053968763756265496) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 1144046260170244208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773485231) (lf 999900282278887444) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433745) (lf 136349911810059) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 139652607737982) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 1103503963624030216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 206716307161176) (lf 1071957877524906022) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47832447000599) (lf 117661167083606) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347742228) (lf 9150404814656219037748) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967070879) (lf 1103492970520854566) (lf 14967070879) (lf 14967070879)) (lf 3162391)) (node (node (lf 6375596059) (lf 13423050776) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 8855464076158700388406) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1108016365720617126) (lf 7969741112153366380552) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195205))) (node (node (node (lf 188423) (lf 10470088715) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 1053936881274535980) (lf 11208532105) (lf 11208532105)) (node (lf 13893198019) (lf 9150666042126304673878) (lf 13893198019) (lf 13893198019)) (node (lf 140753663541484) (lf 828755799991205910) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5435957261) (lf 864790093561856052) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 900818893063749676) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 1103478675661520916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640382) (lf 118759604551742) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143619768341) (lf 1035945568885194763) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578646) (lf 8634040095779488186420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248755873) (lf 16443179070) (lf 17248755873) (lf 17248755873)) (lf 3211553)) (node (node (lf 10625612834976808763408) (lf 1144008871808172056) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1153027620096901280) (lf 1117002671636545600) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 131407546245323) (lf 5682263784414951669772) (lf 131407546245323) (lf 131407546245323)) (lf 3293521)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 1026926274868150296) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 9371999937318829768768) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 972878683977744396) (lf 1941677) (lf 1941677))) (node (node (lf 1155211) (lf 128651921014808) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 1144014371380248630) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 8855491123045232099428) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 7305658338692754096160) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 109963377729590) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 1117002670294368300) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 1103500666028621846) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 10537361555) (lf 1035953265466703883) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184565) (lf 9150639001836842729524) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 1103503968992739416) (lf 1876069) (lf 1876069)) (lf 3178801))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 1144031961552699416) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511622) (lf 1053967670552903780) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 132507192090855) (lf 7305658332095684329492) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 139271) (lf 13423050887) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 139651399778430) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513271052884099088) (lf 1103469878763061256) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130791) (lf 972878685588357156) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626131) (lf 1026926274868150283) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 9371981911925203976236) (lf 12148170915) (lf 12148170915)) (node (lf 122060489179290) (lf 1103475378200330276) (lf 122060489179290) (lf 122060489179290)) (lf 3178765)) (node (node (lf 720662262378037388) (lf 1117021359509012586) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559213) (lf 8412679167994082541622) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 675614715057192968) (lf 61029808136231) (lf 61029808136231)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 1080992560946429976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 1080983771698561110) (lf 110514274869385) (lf 110514274869385)) (node (lf 9372026984762366017710) (lf 1071938082557116436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1695883) (lf 864785690750451723) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 1117018062383415396) (lf 7449485359) (lf 7449485359)) (node (lf 729157) (lf 1103472078054785036) (lf 729157) (lf 729157)) (node (lf 1121531563521802424) (lf 999890383050244134) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517546404981246148614) (lf 126457260073062) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 8633941016587685855284) (lf 103916265447589) (lf 103916265447589)) (node (lf 17114587343) (lf 1103478677137915946) (lf 17114587343) (lf 17114587343)) (lf 3293463)) (node (node (lf 10805829787) (lf 126454307012632) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 9150620988537844842550) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121098343) (lf 101164197068808) (lf 8121098343) (lf 8121098343)) (lf 3227975))) (node (node (node (lf 1237127) (lf 10470088728) (lf 1237127) (lf 1237127)) (node (lf 12416589989) (lf 864790094971142196) (lf 12416589989) (lf 12416589989)) (node (lf 15772246211) (lf 1080989269525135460) (lf 15772246211) (lf 15772246211)) (node (lf 974931) (lf 909828289865531414) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 963869285364187188) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605713) (lf 8633886968994110799916) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311441748119) (lf 1103490770289606676) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754603131118) (lf 1071965575314260038) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 48930482233367) (lf 1144031962157006934) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957911) (lf 1026940573888315444) (lf 101717107957911) (lf 101717107957911)) (node (lf 17181687968) (lf 16443179088) (lf 17181687968) (lf 17181687968)) (lf 3195173)) (node (node (lf 106113677893777) (lf 963869282075574296) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 9150548936441364922432) (lf 1597507) (lf 1597507)) (node (lf 131407411765419) (lf 6272559594774731063308) (lf 131407411765419) (lf 131407411765419)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3211625) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 117661166649368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 1035945575461994582) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574823) (lf 828744804740546580) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 136348502523928) (lf 1155085) (lf 1155085)) (node (lf 15771984035) (lf 1026926278626541632) (lf 15771984035) (lf 15771984035)) (node (lf 7449731147) (lf 9372026978707803340900) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 8781442900588476366880) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1026920779659116598) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 9150548925446248644652) (lf 16174817457) (lf 16174817457)) (node (lf 8120901657) (lf 134702523695130) (lf 8120901657) (lf 8120901657)) (lf 3350935)) (node (node (lf 14698143899) (lf 1117018060974129252) (lf 14698143899) (lf 14698143899)) (node (lf 12684976283) (lf 9372062981116543303732) (lf 12684976283) (lf 12684976283)) (node (lf 1099008066820260036) (lf 5903624711100845686792) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309873))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 131956025983000) (lf 12148056197) (lf 12148056197)) (node (lf 118211393167559) (lf 1053968770064531558) (lf 118211393167559) (lf 118211393167559)) (node (lf 140203907735783) (lf 828759098391920660) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 385035) (lf 125354795368455) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 1080981568782991446) (lf 97318390243469) (lf 97318390243469)) (node (lf 712787) (lf 1103478674856214536) (lf 712787) (lf 712787)) (node (lf 17114783959) (lf 8781442903887011250214) (lf 17114783959) (lf 17114783959))) (node (node (lf 98966516703378) (lf 1080969473014235200) (lf 98966516703378) (lf 98966516703378)) (node (lf 12282388627) (lf 9372062976718496792620) (lf 12282388627) (lf 12282388627)) (node (lf 69825364418639) (lf 1103490771363348516) (lf 69825364418639) (lf 69825364418639)) (lf 3293453)) (node (node (lf 846764701413179532) (lf 1117024657037197323) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12684992669) (lf 9371909859828724056118) (lf 12684992669) (lf 12684992669)) (node (lf 135805726941383) (lf 828750301493461000) (lf 135805726941383) (lf 135805726941383)) (lf 3326271))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 1144050653250650136) (lf 12282355879) (lf 12282355879)) (node (lf 972888033719779464) (lf 8855464093750886432854) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9372022478413690945710) (lf 7969714098252183502870) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433759) (lf 119858311258156) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1117019161895043174) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257321074708) (lf 134702523580428) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2105533) (lf 972878686393663536) (lf 2105533) (lf 2105533))) (node (node (lf 118208171532435) (lf 131954818023435) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 119860190674996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245099679) (lf 134701986070576) (lf 122610245099679) (lf 122610245099679)) (lf 3522841)) (node (node (lf 14966579355) (lf 139648446742552) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 9150666024534118629430) (lf 175926222913568) (lf 175926222913568)) (node (lf 197920146980966) (lf 972878683709308936) (lf 197920146980966) (lf 197920146980966)) (lf 3162443))) (node (node (node (lf 9739988966106397196292) (lf 100064618266648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 828759099600830600) (lf 1035926880811532340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906463941) (lf 1080990369036763238) (lf 15906463941) (lf 15906463941)) (node (lf 679987) (lf 1071957876451164182) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 1035926877187244043) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 9150404810258172526636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804250415255) (lf 1103512760522489876) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249067257) (lf 999917876880851032) (lf 17249067257) (lf 17249067257))) (node (node (lf 48929945329673) (lf 125358956437604) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107986675685277862) (lf 1117012566435889204) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7181475939) (lf 134703462531134) (lf 7181475939) (lf 7181475939)) (lf 3227943)) (node (node (lf 864779649745649808) (lf 1053941275965161496) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6644359235) (lf 1080983770222166080) (lf 6644359235) (lf 6644359235)) (node (lf 1071986469458493610) (lf 7231790286609372577804) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3490135))))) (node (node (node (node (node (lf 90117) (lf 3244383) (lf 90117) (lf 90117)) (node (lf 3422871587) (lf 119858981683224) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 9150611986836148224064) (lf 15235326147) (lf 15235326147)) (node (lf 1941739) (lf 8191020978444014092300) (lf 1941739) (lf 1941739))) (node (node (lf 13490069641) (lf 13421969419) (lf 13490069641) (lf 13490069641)) (node (lf 101166882259080) (lf 109963377868854) (lf 101166882259080) (lf 101166882259080)) (node (lf 13557596300) (lf 1144042962843320426) (lf 13557596300) (lf 13557596300)) (node (lf 2007219) (lf 7969885235038023893014) (lf 2007219) (lf 2007219))) (node (node (lf 792721505079361672) (lf 1080962874132037643) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030849709) (lf 8855301941074556616748) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 1103478675795738646) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105593) (lf 1071978764487606334) (lf 2105593) (lf 2105593))) (node (node (lf 10330573015638421438472) (lf 131956025982987) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115288719541) (lf 9150611980239078457396) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369789635) (lf 134703462613062) (lf 15369789635) (lf 15369789635)) (lf 3244331))) (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 131954818023448) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026930679425286276) (lf 125358956937316) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324271) (lf 6125039689778361270292) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731940485) (lf 98966515908619) (lf 9731940485) (lf 9731940485)) (node (lf 24741897609229) (lf 117661167222870) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 9372063008604333998182) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 972878685319921696) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1116992772206690358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1080983768879988780) (lf 3691421747) (lf 3691421747)) (node (lf 16711885001) (lf 134700912328736) (lf 16711885001) (lf 16711885001)) (lf 3383707)) (node (node (lf 103914654638235) (lf 1080990361923141643) (lf 103914654638235) (lf 103914654638235)) (node (lf 103366039781530) (lf 119860190691382) (lf 103366039781530) (lf 103366039781530)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455)) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1080989262411497496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023109831) (lf 1117021363871088746) (lf 127008023109831) (lf 127008023109831)) (node (lf 140203773485287) (lf 909828289731313684) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187979) (lf 128653330300939) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 128657491460202) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 1103492968507588616) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957162926262) (lf 101166210482214) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 47830433718291) (lf 117661166649351) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347856932) (lf 8486322028001467220020) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967070935) (lf 134702523793446) (lf 14967070935) (lf 14967070935)) (lf 3260687)) (node (node (lf 6375612447) (lf 94568469331992) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956063) (lf 1117012566570106934) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108016365720846502) (lf 7305658325498614562824) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 119858311430188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 9371981935014948159574) (lf 1663051) (lf 1663051)) (node (lf 7583965233) (lf 7305658333195195957270) (lf 7583965233) (lf 7583965233))) (node (node (lf 1140957193) (lf 1116987273641295883) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 1117024659453182064) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470487) (lf 1103469879568367636) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 8781623053369664536624) (lf 2089087) (lf 2089087))) (node (node (lf 963870385950048390) (lf 1026938369496236043) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307581975) (lf 1117002670831239220) (lf 34638307581975) (lf 34638307581975)) (node (lf 17248805081) (lf 1103500667773452336) (lf 17248805081) (lf 17248805081)) (lf 3293467)) (node (node (lf 10625612834976808763408) (lf 1026915279751708696) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197630113) (lf 1035937878343729216) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630363545429098538) (lf 1071931485487497224) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3211601)))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 1116992771199516696) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 9371981922920320254016) (lf 14161633475) (lf 14161633475)) (node (lf 16175177901) (lf 828753600296828940) (lf 16175177901) (lf 16175177901))) (node (node (lf 221195) (lf 125351036649483) (lf 221195) (lf 221195)) (node (lf 96218878664867) (lf 1053942378832674870) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695823) (lf 8855473108646722584676) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 972878684917268506) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 864791188308672523) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 1035937877001551916) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002144061571222) (lf 1103490770423824406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105537) (lf 8781650087062056714310) (lf 2105537) (lf 2105537))) (node (node (lf 87421711769747) (lf 136354072715384) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184567) (lf 9150620987438333214772) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 134703731048522) (lf 15504007331) (lf 15504007331)) (lf 3440941))) (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 1035945568885194776) (lf 11611185315) (lf 11611185315)) (node (lf 12027664488512300269574) (lf 136354073215096) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110621361578709332567638062) (lf 8781370836397368541204) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11610988677) (lf 105563586355264) (lf 11610988677) (lf 11610988677)) (node (lf 1351106279510458380) (lf 128656283500650) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040845519) (lf 1103458883646619656) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 1071944679626883104) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677893637) (lf 963875882433953856) (lf 1677893637) (lf 1677893637)) (node (lf 11289650596080848748562) (lf 9371972904725949218860) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 120410684874907) (lf 1103500666699710496) (lf 120410684874907) (lf 120410684874907)) (lf 3260681)) (node (node (lf 103914654638229) (lf 1144040757645852683) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548461) (lf 1117002670965456950) (lf 1548461) (lf 1548461)) (node (lf 6912794663) (lf 6124994647185017716744) (lf 6912794663) (lf 6912794663)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 1080990361923141656) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466157489772093574) (lf 1144050658216755320) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140203773452495) (lf 1071957876316946452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695889) (lf 139648446816382) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1035953269090599012) (lf 3288719403) (lf 3288719403)) (node (lf 729171) (lf 1103512759717183496) (lf 729171) (lf 729171)) (node (lf 1153058410315284696) (lf 1071947978161766438) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 47832447049751) (lf 14631370887) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 900825490670485556) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967038159) (lf 134701315129382) (lf 14967038159) (lf 14967038159)) (lf 3211543)) (node (node (lf 4228112407) (lf 117658213859352) (lf 4228112407) (lf 4228112407)) (node (lf 96114251527134608588390430) (lf 9150611981338590085174) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9076870067985174806694) (lf 8191102041038283653128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973))) (node (node (node (lf 319495) (lf 100064618266635) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 1080958479038808108) (lf 12416589991) (lf 12416589991)) (node (lf 14698537163) (lf 9372026971011221946454) (lf 14698537163) (lf 14698537163)) (node (lf 1153054011731837104) (lf 101165136592918) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731785) (lf 864790088797028363) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 981883686356418604) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 134702523645972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563509310) (lf 972885284000301124) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 13745439023113) (lf 1080981565829988359) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 8855401024664405458996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17181688024) (lf 134703329247300) (lf 17181688024) (lf 17181688024)) (lf 3244321)) (node (node (lf 106113677910173) (lf 819754091852234776) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620096835744) (lf 8412679173491640680512) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 130307900137643) (lf 5903624713299868942348) (lf 130307900137643) (lf 130307900137643)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 1035933474257109016) (lf 15235080355) (lf 15235080355)) (node (lf 1459221259480481796) (lf 9150666030031676768320) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 5903633724897170210836) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 128649974185995) (lf 1269899) (lf 1269899)) (node (lf 15772000427) (lf 109964048957504) (lf 15772000427) (lf 15772000427)) (node (lf 7449747535) (lf 9150639028225121796196) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 747685504442744864) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 963870384875814966) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 1144024268058640428) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901719) (lf 1103512760656707606) (lf 8120901719) (lf 8120901719)) (lf 3227907)) (node (node (lf 120407060603027) (lf 1053967664244621323) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 9371999930721760002100) (lf 16711622837) (lf 16711622837)) (node (lf 6778806309) (lf 1103512765085892696) (lf 6778806309) (lf 6778806309)) (lf 3211569))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 12148121765) (lf 125358956118040) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 1080989268317175908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203907735787) (lf 8191102047635353419796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 253969) (lf 117658214260822) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 119861130002518) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513271052884099088) (lf 1103472077786349576) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130775) (lf 1071957877390688292) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626117) (lf 1035933476472012864) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 9150638997438796218412) (lf 12148170899) (lf 12148170899)) (node (lf 120410617757850) (lf 1103478676735262756) (lf 120410617757850) (lf 120410617757850)) (lf 3195149)) (node (node (lf 846764701413228692) (lf 1117021358502264843) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559197) (lf 8486466144289054965814) (lf 12953559197) (lf 12953559197)) (node (lf 131407143526599) (lf 7305586267904576503816) (lf 131407143526599) (lf 131407143526599)) (lf 3244351))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1117021358502264856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 1117012568717590614) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855513644349823500462) (lf 6125039690877872898070) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302663) (lf 109962706608172) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 1144039660147687524) (lf 3154468903) (lf 3154468903)) (node (lf 729109) (lf 1103473177566429196) (lf 729109) (lf 729109)) (node (lf 1153058410180837560) (lf 8781623047872106397734) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 84023517546408279848181766) (lf 128656283328618) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 8855301945472603127860) (lf 103916265447573) (lf 103916265447573)) (node (lf 17114587295) (lf 134701583564842) (lf 17114587295) (lf 17114587295)) (lf 3326231)) (node (node (lf 10805829783) (lf 128653330300952) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 9371981917422762115126) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121098341) (lf 882806691161735176) (lf 8121098341) (lf 8121098341)) (lf 3260743))) (node (node (node (lf 1368199) (lf 10469179403) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 109963243651124) (lf 11879620745) (lf 11879620745)) (node (lf 15772377291) (lf 1117018066544164964) (lf 15772377291) (lf 15772377291)) (node (lf 974899) (lf 101165136740374) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 119858848129076) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 9150395803058917769260) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881991) (lf 134700107169812) (lf 122610110881991) (lf 122610110881991)) (node (lf 140754603131102) (lf 1071967774337515594) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 48929945346057) (lf 1144031961552699403) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 1035947773143072820) (lf 101717107859607) (lf 101717107859607)) (node (lf 17181638816) (lf 134704671424600) (lf 17181638816) (lf 17181638816)) (lf 3227941)) (node (node (lf 10805813393) (lf 119858847449112) (lf 10805813393) (lf 10805813393)) (node (lf 4765294659) (lf 1026940574693621824) (lf 4765294659) (lf 4765294659)) (node (lf 129207851638955) (lf 6493920523659648335884) (lf 129207851638955) (lf 129207851638955)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 14631370776) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 1053959973971509334) (lf 15369576645) (lf 15369576645)) (node (lf 62129856897071) (lf 7305586274501646270484) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9887652990688889487364) (lf 139647037456408) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 1035933477881299008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 9372063007504822370404) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 101165807681568) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 1026920777309929483) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 9371909854331165917228) (lf 16174686353) (lf 16174686353)) (node (lf 1549304248486510616) (lf 1103472079396962336) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3449251)) (node (node (lf 14698111123) (lf 1117018059967332363) (lf 14698111123) (lf 14698111123)) (node (lf 12013887643) (lf 900825490804703286) (lf 12013887643) (lf 12013887643)) (node (lf 1099008066820260004) (lf 6124985639985762959368) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326257))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 136354072559640) (lf 15369412773) (lf 15369412773)) (node (lf 127007486189767) (lf 1080990367828803686) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192058063) (lf 8781442893991406600212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385055) (lf 125354795655268) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 1117010365802020950) (lf 130304007577741) (lf 130304007577741)) (node (lf 680003) (lf 134702523547656) (lf 680003) (lf 680003)) (node (lf 17114783927) (lf 101166210334758) (lf 17114783927) (lf 17114783927))) (node (node (lf 98966046916740) (lf 1116998269764829248) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466531) (lf 7084369478396991160372) (lf 1466531) (lf 1466531)) (node (lf 69825364418591) (lf 134701180911652) (lf 69825364418591) (lf 69825364418591)) (lf 3326221)) (node (node (lf 1302559) (lf 1144046255808168048) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 1026940574022533174) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805726941351) (lf 7969714090555602108424) (lf 135805726941351) (lf 135805726941351)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 810742501396086828) (lf 15503581351) (lf 15503581351)) (node (lf 110514207752328) (lf 9150611998930776129622) (lf 110514207752328) (lf 110514207752328)) (node (lf 1974385) (lf 6125057705276382412822) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 119858310512651) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1144040759659315302) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 134699570151436) (lf 1761367) (lf 1761367)) (node (lf 2007277) (lf 1071957878195994672) (lf 2007277) (lf 2007277))) (node (node (lf 118209782145171) (lf 136352864723064) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 1026930678283665460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202699612319) (lf 1103489672657010736) (lf 140202699612319) (lf 140202699612319)) (lf 3162395)) (node (node (lf 14966579351) (lf 864785690750451736) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 9372026953419035902006) (lf 106115557171377) (lf 106115557171377)) (node (lf 197920146980964) (lf 999900281473581064) (lf 197920146980964) (lf 197920146980964)) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 105557411430407) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882275492) (lf 1053941279321047092) (lf 101166882275492) (lf 101166882275492)) (node (lf 13624713357) (lf 1117019166055792742) (lf 13624713357) (lf 13624713357)) (node (lf 1666396739890462770) (lf 891795194289569814) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 1053941277911760948) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 9371765739143089799212) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122609976631495) (lf 1103466581167652886) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249067249) (lf 1071975470918910040) (lf 17249067249) (lf 17249067249))) (node (node (lf 48930482233353) (lf 126458467762187) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107986675685277846) (lf 1144034164200161332) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7181492323) (lf 16442327102) (lf 7181492323) (lf 7181492323)) (lf 3260711)) (node (node (lf 1335331) (lf 1080962874132037656) (lf 1335331) (lf 1335331)) (node (lf 5570650179) (lf 1117012567241195584) (lf 5570650179) (lf 5570650179)) (node (lf 1062978719843958954) (lf 7305577262904345001996) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 1026920777309929496) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 9371972915721065496640) (lf 13624729795) (lf 13624729795)) (node (lf 15906726061) (lf 8781316788803793485836) (lf 15906726061) (lf 15906726061))) (node (node (lf 900799099506311300) (lf 117656804573208) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 119858982518838) (lf 1400875) (lf 1400875)) (node (lf 15839346828) (lf 1117024663613931632) (lf 15839346828) (lf 15839346828)) (node (lf 2023651) (lf 8191246163922941165590) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1116991672695062580) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 9150449846254446313516) (lf 12953460911) (lf 12953460911)) (node (lf 135804653068439) (lf 134702523662358) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018049) (lf 999907975236288582) (lf 17249018049) (lf 17249018049))) (node (node (lf 1270031589404983306) (lf 136354072559623) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416639157) (lf 9371972909123995729972) (lf 12416639157) (lf 12416639157)) (node (lf 15369789603) (lf 1103500669249847366) (lf 15369789603) (lf 15369789603)) (lf 3309867))) (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 136352864600088) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 126458468565094) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 828750302298767380) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10537279629) (lf 100066028216374) (lf 10537279629) (lf 10537279629)) (node (lf 26941055082509) (lf 14631370908) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 9150666053121420951658) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 999900283084193824) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 1116992771199516683) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 1117012565899018284) (lf 3557187619) (lf 3557187619)) (node (lf 136354006221000) (lf 1103489671583268896) (lf 136354006221000) (lf 136354006221000)) (lf 3178761)) (node (node (lf 86322065875085) (lf 1117019160485757030) (lf 86322065875085) (lf 86322065875085)) (node (lf 11946770586) (lf 1026930678417883190) (lf 11946770586) (lf 11946770586)) (node (lf 6913024039) (lf 7969660047360073564168) (lf 6913024039) (lf 6913024039)) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1117018059967332376) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1144042961635360874) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407411994831) (lf 101165002522644) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187975) (lf 131951865233419) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 131956026343536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 134699301863432) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 972878685722574886) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 117661167050838) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856916) (lf 8633895980591412068404) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967070927) (lf 134701314981926) (lf 14967070927) (lf 14967070927)) (lf 3293455)) (node (node (lf 2080595991) (lf 100066027552792) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672815) (lf 1144034164334379062) (lf 69823216672815) (lf 69823216672815)) (node (lf 1071983720075411622) (lf 7453232278088559411208) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 11879637157) (lf 1026915283510263852) (lf 11879637157) (lf 11879637157)) (node (lf 1486230763019452426) (lf 8855491115348650704982) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1657386792661942320) (lf 747680006884605974) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731789) (lf 1144008871808172043) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 1144046257217454192) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1103472078591655956) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 107764488110142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963870386419851398) (lf 1035945568885194759) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11437260579116744491030) (lf 1144024268595511348) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967054497) (lf 1103503966308384816) (lf 14967054497) (lf 14967054497)) (lf 3326235)) (node (node (lf 1297054836638023696) (lf 1080958476085461016) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 869298094524989600) (lf 1053952276853243968) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1630363545428901930) (lf 8781623031379431981064) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3244369)))) (node (node (node (node (lf 548871) (lf 3375461) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 109964048203800) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 8855491103254022799424) (lf 15235375299) (lf 15235375299)) (node (lf 1941733) (lf 7305658327697637818380) (lf 1941733) (lf 1941733))) (node (node (lf 352267) (lf 126452897726488) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 1080963976596946998) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 9150621013826612281444) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 6125057710773940551712) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 109963377696822) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1053952275511066668) (lf 11879686289) (lf 11879686289)) (node (lf 9076770979996205891734) (lf 1103492969447112726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 8781623067663315697738) (lf 3162371) (lf 3162371))) (node (node (lf 10671595675) (lf 139652607565950) (lf 10671595675) (lf 10671595675)) (node (lf 16711622839) (lf 9371981916323250487348) (lf 16711622839) (lf 16711622839)) (node (lf 15772442819) (lf 134704670638160) (lf 15772442819) (lf 15772442819)) (lf 3457325))) (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 1080981565829988376) (lf 12148056227) (lf 12148056227)) (node (lf 12027736546106338197510) (lf 139652608098430) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361578709332299202606) (lf 828752501322055700) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11611119757) (lf 105563585773579) (lf 11611119757) (lf 11611119757)) (node (lf 1351104630041640972) (lf 131954818383984) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 184723389923344) (lf 1103463281693196296) (lf 184723389923344) (lf 184723389923344)) (node (lf 7986667575) (lf 1071944679627030560) (lf 7986667575) (lf 7986667575))) (node (node (lf 3556974613) (lf 119859653435456) (lf 3556974613) (lf 3556974613)) (node (lf 12282405043) (lf 8855473077860397006892) (lf 12282405043) (lf 12282405043)) (node (lf 122060489244874) (lf 1103512761327796256) (lf 122060489244874) (lf 122060489244874)) (lf 3293449)) (node (node (lf 103914654638221) (lf 1080992560946429963) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548445) (lf 1144024268729729078) (lf 1548445) (lf 1548445)) (node (lf 61029808365607) (lf 6493929528659879837704) (lf 61029808365607) (lf 61029808365607)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 1117019159478976536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 1026940576170016854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773452463) (lf 882786895388983316) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302667) (lf 810742494416699403) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 1053967667600113764) (lf 3288719399) (lf 3288719399)) (node (lf 680005) (lf 1103463281961631756) (lf 680005) (lf 680005)) (node (lf 1153058410315284664) (lf 891803991053746214) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84022336846697872777953286) (lf 14631370891) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 8412580087702768582708) (lf 101716973740181) (lf 101716973740181)) (node (lf 17114587351) (lf 1103500667102363686) (lf 17114587351) (lf 17114587351)) (lf 3227927)) (node (node (lf 6375596055) (lf 14631010328) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070564040734) (lf 9371972910223507357750) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7584145509) (lf 8781397851398063046664) (lf 7584145509) (lf 7584145509)) (lf 3162439))) (node (node (node (lf 581639) (lf 126452897726475) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 1116987276057837612) (lf 11879637129) (lf 11879637129)) (node (lf 15772278987) (lf 1035953273251348580) (lf 15772278987) (lf 15772278987)) (node (lf 1153054011731837104) (lf 882806692101259286) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288473609) (lf 109963243479092) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 8412526040109193527340) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038389123694614) (lf 134700107022356) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310388959) (lf 1071964475802632260) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 48929945346069) (lf 1080981567373705302) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503480342) (lf 9150548929844295155764) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14899937440) (lf 134703463465030) (lf 14899937440) (lf 14899937440)) (lf 3277089)) (node (node (lf 10805829789) (lf 864790088797028376) (lf 10805829789) (lf 10805829789)) (node (lf 1153027619828400288) (lf 8486466149786613104704) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407411962059) (lf 6051198665889813790732) (lf 131407411962059) (lf 131407411962059)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1080969471201902616) (lf 12013887651) (lf 12013887651)) (node (lf 13490495683) (lf 119861130362966) (lf 13490495683) (lf 13490495683)) (node (lf 62129856929895) (lf 6124994653782087483412) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1400971) (lf 131948911722503) (lf 1400971) (lf 1400971)) (node (lf 11745452195) (lf 963875883843240000) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 9371999957110039068772) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 792721499508572192) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 119858982346806) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 981902378054369324) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401625) (lf 1103469879971020826) (lf 5973401625) (lf 5973401625)) (lf 3252619)) (node (node (lf 14698127515) (lf 1080989263955099748) (lf 14698127515) (lf 14698127515)) (node (lf 16711688377) (lf 9150666023434607001652) (lf 16711688377) (lf 16711688377)) (node (lf 6778560549) (lf 5460866824533992112136) (lf 6778560549) (lf 6778560549)) (lf 3244337))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 126458467762200) (lf 11611185285) (lf 11611185285)) (node (lf 118210990497987) (lf 1117018065336205412) (lf 118210990497987) (lf 118210990497987)) (node (lf 132507192090831) (lf 8781397857995132813332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385041) (lf 14631010315) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 1026938373254447190) (lf 95119232770189) (lf 95119232770189)) (node (lf 184725470322704) (lf 1103473177297993736) (lf 184725470322704) (lf 184725470322704)) (node (lf 16712130743) (lf 828755801064947750) (lf 16712130743) (lf 16712130743))) (node (node (lf 810733704834072708) (lf 1035933474257109003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499315) (lf 9150666019036560490540) (lf 1499315) (lf 1499315)) (node (lf 999919527894007962) (lf 134702523777060) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244301)) (node (node (lf 846764701413228684) (lf 1117024657037197319) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058221) (lf 8855401025763917086774) (lf 12685058221) (lf 12685058221)) (node (lf 131407143526567) (lf 7969669054559328321544) (lf 131407143526567) (lf 131407143526567)) (lf 3277119))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 1117024657037197336) (lf 12282290339) (lf 12282290339)) (node (lf 119310502109321) (lf 1144034166481862742) (lf 119310502109321) (lf 119310502109321)) (node (lf 9372026984762365821102) (lf 828750302432985110) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433735) (lf 109962705862667) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 1053968767111741542) (lf 4228243499) (lf 4228243499)) (node (lf 5973254165) (lf 1103475376589717516) (lf 5973254165) (lf 5973254165)) (node (lf 2105589) (lf 972878685991010346) (lf 2105589) (lf 2105589))) (node (node (lf 84023517546408279781031942) (lf 131954818023431) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 9150449850652492824628) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245099727) (lf 1103500667370799146) (lf 122610245099727) (lf 122610245099727)) (lf 3408153)) (node (node (lf 14966595743) (lf 131951865233432) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 8855491097756464660534) (lf 175926223028256) (lf 175926223028256)) (node (lf 197919610028132) (lf 891813890416492552) (lf 197919610028132) (lf 197919610028132)) (lf 3293511))) (node (node (node (lf 1630343) (lf 98965106622488) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 119858848301108) (lf 12416491657) (lf 12416491657)) (node (lf 129207314768067) (lf 1144039664308437092) (lf 129207314768067) (lf 129207314768067)) (node (lf 811091) (lf 972878684648833046) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 119858847449099) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 900819992575393836) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 1103500665894404116) (lf 122610110881943) (lf 122610110881943)) (node (lf 140754603065566) (lf 118759604551760) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 18143619751945) (lf 125358956404836) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 1053962171652587572) (lf 135802102669479) (lf 135802102669479)) (node (lf 1859683) (lf 134705074077790) (lf 1859683) (lf 1859683)) (lf 3162407)) (node (node (lf 12953329821) (lf 1026919677798285336) (lf 12953329821) (lf 12953329821)) (node (lf 5033730115) (lf 1035947773948379200) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458690250) (lf 828743704692031500) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 55528894275619) (lf 125357748158488) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495621) (lf 1080981571735781462) (lf 13490495621) (lf 13490495621)) (node (lf 69826572574767) (lf 7969669061156398088212) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1206973497100812292) (lf 94568470077484) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1417261) (lf 1053947876390813760) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 9150639029324633423974) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 882806692772347936) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 1035927978913873974) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 1026940573351444524) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384969) (lf 1103473178908606496) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 1144039658738401380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12617924778) (lf 8412580088802280210486) (lf 12617924778) (lf 12617924778)) (node (lf 1099004218327990436) (lf 6493920521460625080328) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195187))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 139652607492120) (lf 15369281669) (lf 15369281669)) (node (lf 127008023060679) (lf 1117019164847833190) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192058031) (lf 101165002375188) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647199) (lf 125354795368459) (lf 647199) (lf 647199)) (node (lf 103915460010125) (lf 1144031963566293078) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151171) (lf 134699301715976) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 882806693175001126) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 1116998268757737483) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466515) (lf 900819993112264756) (lf 1466515) (lf 1466515)) (node (lf 1576312102153994270) (lf 1103500666968145956) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3162383)) (node (node (lf 2214846491) (lf 1144046255204073483) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 1035947773277290550) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407143297191) (lf 6494001586253917896712) (lf 131407143297191) (lf 131407143297191)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 819749700650844204) (lf 15503646887) (lf 15503646887)) (node (lf 972888033719779464) (lf 9371972927815693402198) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211025) (lf 7305649325995941199894) (lf 7584211025) (lf 7584211025))) (node (node (lf 1695919) (lf 1026915279751708683) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1080992563899269226) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 134699570298892) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 8781541988576371720240) (lf 2007229) (lf 2007229))) (node (node (lf 118209782210711) (lf 139651399606398) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 1035937877538422836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202699579599) (lf 1103490772168654896) (lf 140202699579599) (lf 140202699579599)) (lf 3195163)) (node (node (lf 1318945) (lf 109962705862680) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 963880284305670208) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 1071957875511640072) (lf 1925227) (lf 1925227)) (lf 3244363))) (node (node (node (lf 1188959098322862084) (lf 105562176487448) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96768164659336) (lf 1080962877085319220) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906463885) (lf 1144040763820064870) (lf 15906463885) (lf 15906463885)) (node (lf 2023669) (lf 972859988790198294) (lf 2023669) (lf 2023669))) (node (node (lf 10805715081) (lf 1053941275965161483) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333661712) (lf 900825490133614636) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122609976631447) (lf 1103469879702585366) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105599) (lf 1071964470836232254) (lf 2105599) (lf 2105599))) (node (node (lf 10330573015638421454868) (lf 128657491050507) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076626847213796245654) (lf 8486529193584326639668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913024035) (lf 1103490773510832196) (lf 6913024035) (lf 6913024035)) (lf 3309863)) (node (node (lf 2617548835) (lf 1116991671687872536) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1144034165005467712) (lf 13356277955) (lf 13356277955)) (node (lf 1071985919098699946) (lf 7453151215494289850380) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 1035927976698888216) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 8855473088855513284672) (lf 14161600707) (lf 14161600707)) (node (lf 16175177957) (lf 6272586616372495335436) (lf 16175177957) (lf 16175177957))) (node (node (lf 1138699) (lf 14630838296) (lf 1138699) (lf 1138699)) (node (lf 10994466657705893576714) (lf 1026920781068402742) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129755929673868) (lf 1144046261378203760) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023635) (lf 8781541974282720559126) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1116991671687872523) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 963880282963492908) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 134700241240086) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105585) (lf 1071965570347958342) (lf 2105585) (lf 2105585))) (node (node (lf 155033153003530) (lf 136354072682616) (lf 155033153003530) (lf 155033153003530)) (node (lf 136901614297269) (lf 8634112153373526245428) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772475619) (lf 1103503967784779846) (lf 15772475619) (lf 15772475619)) (lf 3375405))) (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 139651399532568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687883331) (lf 128657491820650) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438291503) (lf 7305631310497920057364) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11611021453) (lf 100066027552779) (lf 11611021453) (lf 11611021453)) (node (lf 11068262641749675245580) (lf 125357748617316) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 9372063010803357253738) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 1071957877122252832) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677893651) (lf 109964048785472) (lf 1677893651) (lf 1677893651)) (node (lf 3557187603) (lf 1144034163663290412) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066955) (lf 1103490771094913056) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 103914386186381) (lf 1117019159478976523) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581245) (lf 1035937877672640566) (lf 1581245) (lf 1581245)) (node (lf 7449927751) (lf 8781316786604770230280) (lf 7449927751) (lf 7449927751)) (lf 3506485))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 1144039658134208536) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486430125394151096454) (lf 1117024662405972080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411994799) (lf 972878684514615316) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302673) (lf 136349911933048) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 136354072854648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 1103500665089097736) (lf 14698569875) (lf 14698569875)) (node (lf 8121147481) (lf 999900283486847014) (lf 8121147481) (lf 8121147481))) (node (node (lf 47830836387863) (lf 117661166649355) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387137825643986964) (lf 8855256909476329340980) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 17114587355) (lf 1103490771497566246) (lf 17114587355) (lf 17114587355)) (lf 3326223)) (node (node (lf 4228112411) (lf 105563585773592) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672799) (lf 8486529194683838267446) (lf 69823216672799) (lf 69823216672799)) (node (lf 1108012517094375590) (lf 747672310303211528) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178821))) (node (node (node (lf 73735) (lf 9059893259) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 1035922482765021228) (lf 12416508069) (lf 12416508069)) (node (lf 12175328513094792527882) (lf 9150639020528540401750) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303419363505) (lf 7969741119849947774998) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288473613) (lf 819754097288069172) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 1144050655263965304) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 1103473178103300116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 108863999754302) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7896026205551422750854) (lf 1035945571099918422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578662) (lf 8486466143189543338036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17248805025) (lf 1103512762401538096) (lf 17248805025) (lf 17248805025)) (lf 3178785)) (node (node (lf 1297071879269629968) (lf 1116987273641295896) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1153027620096901296) (lf 1080973874617516096) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1630361895557480490) (lf 5534689831825006821388) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3260753)))) (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 963875879145439256) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 9150639008433912496192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676909) (lf 8191102043237306908684) (lf 15906676909) (lf 15906676909))) (node (node (lf 614411) (lf 126450682494987) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 1116992773615976502) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 9371981942711529554020) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 828753601639006240) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 109963377033227) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 1080973873275338796) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 134700241387542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 1071975465952673872) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 139652607598718) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 8855491096656953032756) (lf 12953526453) (lf 12953526453)) (node (lf 15772442787) (lf 134706147213392) (lf 15772442787) (lf 15772442787)) (lf 3522861))) (node (node (node (lf 1204363) (lf 3260783) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 1117010363385823256) (lf 15369281699) (lf 15369281699)) (node (lf 12027736550504384708614) (lf 1035953272043389028) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110621361574202983892762670) (lf 828753600833699860) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6346382602072256233604) (lf 13423050759) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 136352864895096) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1513271052884099088) (lf 1103464381204840456) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 17114800375) (lf 828753601907441700) (lf 17114800375) (lf 17114800375))) (node (node (lf 3556941829) (lf 1026926277217255488) (lf 3556941829) (lf 3556941829)) (node (lf 1482931) (lf 9150620983040286703660) (lf 1482931) (lf 1482931)) (node (lf 122060489244826) (lf 1103473179177041956) (lf 122060489244826) (lf 122060489244826)) (lf 3326217)) (node (node (lf 103914386137229) (lf 1117021358502264839) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 981902378725457974) (lf 12953559221) (lf 12953559221)) (node (lf 56631493189671) (lf 828744803935240200) (lf 56631493189671) (lf 56631493189671)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 1144040757645852696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125765) (lf 1035947775424774230) (lf 119310502125765) (lf 119310502125765)) (node (lf 9372026984762366017742) (lf 81369229672468) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1433739) (lf 819749693805658123) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 1080989265364385892) (lf 4228259887) (lf 4228259887)) (node (lf 679957) (lf 1103464381473275916) (lf 679957) (lf 679957)) (node (lf 9445854497302812229816) (lf 8191246172719034187814) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84023517438318590189256710) (lf 125357748445284) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 8486367063997741006900) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038111) (lf 1103512761730449446) (lf 14967038111) (lf 14967038111)) (lf 3277079)) (node (node (lf 6375858207) (lf 125354795368472) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 8855473083357955145782) (lf 1581121) (lf 1581121)) (node (lf 8121016421) (lf 792708306576998408) (lf 8121016421) (lf 8121016421)) (lf 3211591))) (node (node (node (lf 1122439) (lf 136348502523915) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 819754098697355316) (lf 12416508041) (lf 12416508041)) (node (lf 14698504387) (lf 1053967671760863332) (lf 14698504387) (lf 14698504387)) (node (lf 140753663525040) (lf 891813891356016662) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5435957257) (lf 109963242799115) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446959) (lf 8486313016404165951532) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748167) (lf 1103489670777962516) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061708850118878) (lf 972886383511928902) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 18143619768329) (lf 1117010364392734806) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957927) (lf 9371909858729212428340) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752388292768) (lf 134703731900490) (lf 140752388292768) (lf 140752388292768)) (lf 3326241)) (node (node (lf 12953329823) (lf 109963242799128) (lf 12953329823) (lf 12953329823)) (node (lf 9445602263833815416992) (lf 8855401031261475225664) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407411962027) (lf 6124985642184786214924) (lf 131407411962027) (lf 131407411962027)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3178857) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1116998268757737496) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 1026938376207237206) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826572574827) (lf 6493929535256949604372) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1663115) (lf 131950455947288) (lf 1663115) (lf 1663115)) (node (lf 15772016811) (lf 119859653607488) (lf 15772016811) (lf 15772016811)) (node (lf 6375989323) (lf 9150666049822886068324) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 792721500716531744) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 119858982379574) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 8855401020266358947884) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882073) (lf 1103478676064174106) (lf 66526426882073) (lf 66526426882073)) (lf 3318163)) (node (node (lf 10671579283) (lf 1080989262411497483) (lf 10671579283) (lf 10671579283)) (node (lf 1116998273120780468) (lf 9372026952319524274228) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1603336999258325028) (lf 5534689829625983565832) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260721))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 128657491050520) (lf 15369347237) (lf 15369347237)) (node (lf 127007083520195) (lf 1144039663100477540) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192090799) (lf 828755799856988180) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647185) (lf 14631010443) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 1035945572509204566) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 1103475376321282056) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 828759099599880230) (lf 17114783975) (lf 17114783975))) (node (node (lf 85771907383428) (lf 1080969472745799744) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388643) (lf 9372026947921477763116) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 134701180764196) (lf 1826911) (lf 1826911)) (lf 3260685)) (node (node (lf 846763051944411276) (lf 1117024658043895920) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 9150548930943806783542) (lf 12685058205) (lf 12685058205)) (node (lf 127008828350631) (lf 6125039683181291503624) (lf 127008828350631) (lf 127008828350631)) (lf 3309887))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 1144046255204073496) (lf 15503515811) (lf 15503515811)) (node (lf 118760746303684) (lf 8486529212276024311894) (lf 118760746303684) (lf 118760746303684)) (node (lf 9372026984762097385646) (lf 7305631311597431685142) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695879) (lf 119858310512647) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 1080990364876013670) (lf 7449468971) (lf 7449468971)) (node (lf 565269) (lf 1103478675124649996) (lf 565269) (lf 565269)) (node (lf 2105581) (lf 101166881570864) (lf 2105581) (lf 2105581))) (node (node (lf 100615985488019) (lf 131954818211952) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 963880283500363828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699612375) (lf 134702523875376) (lf 140202699612375) (lf 140202699612375)) (lf 3490073)) (node (node (lf 10671579287) (lf 136349911810072) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 9150639002936354357302) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 197920146899044) (lf 101164197216264) (lf 197920146899044) (lf 197920146899044)) (lf 3342663))) (node (node (node (lf 1122313) (lf 98965375057944) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 1026919681556774964) (lf 12416589961) (lf 12416589961)) (node (lf 8634058124478159274122) (lf 1053968771272491110) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811059) (lf 999900282413105174) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 1026919677798285323) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 981884785868062764) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311441649815) (lf 1103503964429336596) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204243271902) (lf 130854232637520) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 48930482233365) (lf 125358956118027) (lf 48930482233365) (lf 48930482233365)) (node (lf 828762948696850582) (lf 1080983769416859700) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6913040483) (lf 134706147819630) (lf 6913040483) (lf 6913040483)) (lf 3211559)) (node (node (lf 12953329809) (lf 1035926877187244056) (lf 12953329809) (lf 12953329809)) (node (lf 5033746499) (lf 1053962172457893952) (lf 5033746499) (lf 5033746499)) (node (lf 1071986469458690218) (lf 666609714825691148) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 126457259802648) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571875973) (lf 1117010368754810966) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324327) (lf 8781325800401094754324) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887652990688889487364) (lf 94568469331979) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 1080969474155085888) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 9150666050922397696102) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 891813892027105312) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 1080963975187660854) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 1035947772606201900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711885015) (lf 1103478676466827296) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 88521223397525) (lf 1144039658134208523) (lf 88521223397525) (lf 88521223397525)) (node (lf 12617924762) (lf 8855301946572114755638) (lf 12617924762) (lf 12617924762)) (node (lf 9003074083391570215076) (lf 828743704423596040) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375413))) (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 1035953265466703896) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173379) (lf 1144040762612105318) (lf 127007486173379) (lf 127007486173379)) (node (lf 140203907735759) (lf 882806691967041556) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 647215) (lf 126454307283046) (lf 647215) (lf 647215)) (node (lf 130303739076749) (lf 125358956576868) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 1103489669972656136) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 891813892429758502) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966516703364) (lf 1144019866924613639) (lf 98966516703364) (lf 98966516703364)) (node (lf 1482805) (lf 981884786404933684) (lf 1482805) (lf 1482805)) (node (lf 1576329145188204574) (lf 1103512761596231716) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3211535)) (node (node (lf 2214846487) (lf 1144050653854679160) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 1053962171786805302) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805189808295) (lf 828753600028393480) (lf 135805189808295) (lf 135805189808295)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 864785696924631084) (lf 127005875298467) (lf 127005875298467)) (node (lf 118760746303624) (lf 8855473100950141190230) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584210993) (lf 828753600967917590) (lf 7584210993) (lf 7584210993))) (node (node (lf 7600842271574581133446) (lf 1035922479140667403) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1117021360918298730) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 1103500665357533196) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941693) (lf 972874282441506864) (lf 1941693) (lf 1941693))) (node (node (lf 819742003734659206) (lf 119861129830486) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002857885867424645268) (lf 1053952276047937588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140202699579551) (lf 1103492971191943216) (lf 140202699579551) (lf 140202699579551)) (lf 3244315)) (node (node (lf 35736342749209) (lf 963864884028997656) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288670369) (lf 119860190773312) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076604459) (lf 1071931485487349768) (lf 61030076604459) (lf 61030076604459)) (lf 3342667))) (node (node (node (lf 1188963496839159814) (lf 13421969415) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 101166211170440) (lf 1116991674104348724) (lf 101166211170440) (lf 101166211170440)) (node (lf 15906414733) (lf 1080992568060018794) (lf 15906414733) (lf 15906414733)) (node (lf 2007267) (lf 1071939182068744214) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 1053941278180196404) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 981890283426283564) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 1103472078725873686) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067201) (lf 1071965570347876414) (lf 17249067201) (lf 17249067201))) (node (node (lf 10330573011789929414664) (lf 131956025982983) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107986675685179542) (lf 8634103146174271488052) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15504023779) (lf 134703328395332) (lf 15504023779) (lf 15504023779)) (lf 3326247)) (node (node (lf 2885984291) (lf 1144013269854748696) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 8634103152771341254720) (lf 13624713411) (lf 13624713411)) (node (lf 16175177963) (lf 666609716033650700) (lf 16175177963) (lf 16175177963)) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p34653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16622d0c6950b41167634a859c8b3f1a542cf43598d2e0d621afc69706bd0d5e34b83568d9b1a4c36646d18d261b42367c6930d9d0676049819c889301d4224444b80ea112a222c0750889414e3588f869e931a5c7a44f45880a3d1279dc0571e753c4e0398f12a0a31bf4370504f8c1a1b82826c17b03c9078e088813a80f3078c03c504b83a63eae0388faa830b022c0848184a093163401d5047855a41163d2878d90721e327e0c7070cdd3e6e03881d302bd1b2e29086b30d951ede16780f107a20bda3d9c11b07491e067e08780889b01d4226477d897e14ca3bcc6fb0de91d8e40387b687db1d8c3be43cd85b2071c7cd83cd0ef221143d943e587da1b641f24fa983963ea23efc7bb0fbd410e398875b90a61d6a820c10702d2053281fc07303a60dcc0af503d83a6037a81dc3fd084540e621e850ca06f129c2e55035977a2f042e68bbaa0631654645424d80d609323a1c06f206103063a180c0a067198c25750318a3a0212817c06b06c63ef2816c30501bd40ae18380dea0531f3439250278f8a1f0c1ec50258122025c2424fe19fc207a2801c3f720053ef67de80c0a0470b4c7cd47db90aa1f6a80dc09505be037a39ec06701821cf4429872500fa001c7ce4fbf862a037a3e8c0c11f7e053a3a0c0c10e7a1d0442988450e4a1f4480d842a88ef025c23b50218fc212b280fc07305c2037a03fc1e300fd40560e3808b2029407633084aea037002403e501987a22a4a80bc3631f51405608683631fa9027e01f809ea0271ca43c1501181da125438a500f891a019c1fb842ca01b019c216500b81f619ba3a3c7470181402637283cca00f030439e88530e4a01f2802c06702de053a801c5df08cd400639487e48e2b019c38a4fff8e7a03027fec31907d53e767ce824c907b215c41e867a9feb019c7fa4ffb8e521e527fcc0eb1fef019c03f4ff5808601e27f9c16f01d60b347d44ff180ce3eda7f7c3d105f53ea60338fc5100e1df41258015000e3ea27e2c0670e5a1d447e24fbd9f7a09423dac8310f693eb60608fad03d13ec600d80c11f621c423c2c8070f093fb617186589fd701c40ed84f502c11f2e42287ca8faf1eec3eb4763900e1d8a39fc73f01813ece0608fb303093cbe0608f2f09593fa606084b31e5f3cbc39e4fe785c619a27f2cfdd07b1078e7eb81e29fc71ca439a4287811a0a1a7f0c74d0ed53f7e3f587bb0e751ce63c288070e713f2604880fb05723f227eec7c11097213442547458e8a0302431c7f91016218a3f7c8570fdd3f6e0b483449f1f3e3c1a1483781f220da42cc85b10b23e4a38cc0f70e313f6642287789faf1dac394c8450e513f5603480c11f7e05527e9c3ff09113f4604482a5013d3f3e0298f508e6721543994f979f2e0be27e4c05b015d3ef67de87789f7307d41f7477580d63f2238cc09100a202ba38bc7d701821c643a3470f8eea1df438787170e4a1f547dc4fcd8e82030238ac0c10e7a1d0438787150e4a1f447dccfb900f93f2e42287d09f9308041264fc7835207e27e2c079000a05327e1c09b05ee1ccc7e0c8550f253eee7dd80c08e9b21143a64fbf8e9a3ef642287409f771d0c7a5814c8f331c5c3cc4fb9801210b241bc091035220da3a4c8530e913ede03c8f9581823e54392476190621d827d2cfa50ee93ed642987748ebb21543ae47cd90a61f327d9c75d1f63215439f4faf8ece07927d6cf950ecd3eae088815e8e9f1d3c418877a9f53053403c8fa78e923e9642987249e87025c7a14fa38e2e1df27d0c1f50ae13e7e42e882390ae208a7cec77d01821c5c3a24f9b8402092a7ccc2f71f2f03043c88f9590a61cf241bc059015d1c7638e88368f6314dc2b847218df618e437842138e421ec2108c21104261a42391c72310b13e4e34d86ea9f231b241a28f8f90921e8642b87a09f171a5c7c5471b90961c6c3e083d28e471c8c42386c89f1b0edc3704f8b865a0d627c4c6930e021b327c3c6930e021b2a7c2c69b0d913e0e105803a9f031a9c3754f7f8f7a1eae42d87aa8f471e8c1ea871b0f813df642c885b0f3d3dee1918344907f05241b44757907e19ea38fc71f0ead3de634986ca9eef07d42b94f758e361ebc1b447f390b61fca7b9c39f07420cec14d4f71909a1e8a184c31d0612037a7b7c0a503e606d27b6c21705ce0a6a7b5c14909d13da633f8f229ecf0b9414d4f658c0611cc2404f638df21b327b0c6a7077e0d9a7afc50309f6048a798c48f0cc63cc27aec0970942101423b4f5b8d2e0e3c1d783568da71c0c3694f59800e0004166824d05f21dd442987909eaf0eac1d14f5587621b827a9c075088e1af42224f5180de03f40424f4f80120014000848f09c210ac0a78f4d8fa63d2e418874e9e930ea419783569e8f02541d1420d81a2035c01d420b841608343484f4580ea12842224f43894611da7a0c6690cde0b8c25580de9e7f045c2644f31801200042158f31095d3cf638286d2896312342584f3b81fa01bc22a80848fff214c3ff4f39822204da79bc5230da53cd6080831e9e6712b4798c7cd1e5f214c3f04f2d85c6195a795c69704761682794c70b0dc13c9e30886811e4b0ee43704f2387661b82407c857101d3c8634086110dc13c7e2de8f129e3b1ba478dc8471e33216c42c4f178d3e145c3644f158d421b22789c20f05ca098a788c2f30551) (ReplayFast.packedGroup 6 0x44bc46051698112023488e5147a22626ac047808d0c0e18048a389a2a2cf02b40ca81b6a2cb1b0428751638d820dea8b0c70922bf0c64335515d8e1615aa8adc1010ad607547a051598e0e1b828abc7070ae544ee19183bf06d1223e89d8519111d45561d786e086b70cb41ad5153875e0d628a8c8210f0d453e4119103134245360ca914b88e614ca8a4c5370a5d451e4d085e58c2e17928a2c5810be9450e0fa83e8a28311cc296513f88de14b289ec585007544ee8898f85135544e6384831907dd44de20d8488a26b1f243f1513390921b22898c695209d44be2c080ad0db21b5c14985fb058a381c23882410462064401d512d8b0a160c01d51138dfa25ec2a39112a257023c04685e49f7f0aac46f430386063efa894c3ab0dc1449e0ca852ea24b190431f9123a23615c2890c64101bd447e34f86c91fbb3f741ea511b83e607b406f5113a226446c4bd511d85e60aaa88dc47322334454296511393421bcc34c86b90d5e25a44d385130d9221244119112a22f1e3c15651158d0e1bca889c08f011a179430986f4a2230a4c2fb510f85260e72886c2090535442e301860d13422644881c08f011a440a884c84b1049441e18583e6a20b023c04686070bfe26444d091038af2179a880c06b0faa3f2c7d18fcd0022093287fc08f0932202a87ec09101f2037a87dc6df090143e61fe844f08893f4e7e98476a1ef1ccc3e750f587ee43ce21690f1a05201f21e4c2cf07a20f22877c04521db03b403e50eb8b0e17d2874c2cf07a21d143b183c8a1cf40a403d50e582323e6a871c0930aa2151c06f8029033915562aa84bf0a5943862c38654a1bf19742d38628a1bb1a44105803b0b06090a86dc3d1038201e286cc1cb06c60532848c4bf0a8614b2844c3fd0a0642227e3c60121210ae608082b91f8d435e26f8154a1ab02b40da50d3808601f2847c657211e1952824c58f2091427e01b8115022e11343c1c5b30b721a421eec20105a60a243c18fd921a50ae61ee83df106e06a402c82b9213d434e1b19022881315342b544078812101c34850d18fae10aa7d9c08d05aa3eca867c137219b0edc1ab50cb9f4a0932864c3e307ba1b82863c63f0ddd43160fe8ff521873e9412550c18d0a1b3285fc32d06ad42f62298084a177129c22650b98922202a1edc3db0dc142de35c86fd0a9a1bca843c03f210d42d639787eb096542ce0ed815ea1630b8c18f86678c12199c37050af8c0617ea856cf7f07a542ae2c08598a07b01c481e50a98aee165a853c6ff0de142960868188a147071c0c450a18c121b8284fc137027e04541ab509d8cae195484dc5870bf542661f9842aa12f18d406f5095813a1ccc3b45093849a006421650918b0217ea847c5870b8d42362ff85faa11740042564fd79fae0792844c4a70889421e7ce807a857f0d0c3d087bf07a50af615f82bd0dc1421627281549f5f202c7d750838eba0622840c035048541fe098822d007541f61d681b2a0f717ec2c0858f048541e61fe844ca0ef1c943ad8188a0c341840fc50758aca3de2839c4db0b461132838c20b048541be394807ca0db03b4806506b8d2e1a4c1cb50698e261e7a833c5ab20cb0fcc21650638952037a830c3ad036d417e0d680aea0bb180c370505b8b5610c282cc03502360d641215057883618347b48598a0ab1ca47fb50418c0a0b0a80ac7c307a9100620184010d2140460e4880aa01b198424984aea00b1bf435c854d0ddd400e1b38fff8f561e7a7f9c0e700920a947984fef86fe05827e1c3551f7b017c09d4f9d8e4e3d1e399809c86ff1b041bc437786ee1a241bf4f378cc612d203fc06700fd3cc60448fc290b701ac7ce485780d63ef242ac08f20211c3e036870e879b01ac1e6485381de12b2426c2cf1fdd2116047900290870b6480a484181ea3cc241dc0931e8d20e60df9040906b06fc8024833837e3fca418c48f2019027e044809e90571a4c79b407d80ce01f203dc06700f5092e035824a8313022c0c4442f80da10ba216c06d0859026e044809a885701b4215443380da10ca218c06d0861061e0458186849f01ac127425380d6094a128c06b04a105560348154829f01a40a7415180d205420a9c06902a50536034814c88cb023c232409d81120272050c08901410a26046828888cf023c23346cb8d261b2a3abc84d0ead1fde42687f68f5f21343d74811909a20423c4c8570f11006e422801a9037211440d4773908a1dca405c8531ffd1c36429870c8fb3214c41547c590a61f623e1c7c50f851ea63e287a88f1f1f143c747598f8a1d623fcc80b0ff11fc640587f0904f20e441348139072204a389c85b0e25208642d88208f771eec41a481f8f76207a404c7bb10111fae3dd87ea900f201c419481d900e2072402c83110091ff641887fc8edb20c43b6432b90aa0caa388c8550e211f2642a87c88ee321543b8467b908619ea3cec8410cf51c4e41d867a86571e74195401b8e26006a388c71100351c36386801a80f303ac0338078a04701ac8114185837a06127b6c0951ed93d9e04a8f669ec71a4c7b146d38d261b4a79ec6931e79166e34a859a86b71a5c1ad435d8d2e0d7278fc0731e3d098e03982628537025414d444780ea111a0afc07102bd0596038816482cf01c40b3408580de0212057c091015d058e038816282c301c40b045998d2a)) (q (ReplayFast.packedGroup 6 0x4ade7eb807aa56b181c8fc52b38a7a20243a952b18fde13621edc3e107b54abe0d181f8a55b07f412552ab80ea01c434586850a1d4aa630c83bf23694a9e34786890a1d4a9634f86c8a547080442d477585a61dd2950c7710f254a7e30586e0a53b0cd41cf52558d76495294dc02d003a183421152538d82494a102c8490f423dea101c20504061c4a94cc7d31f963d2c7e6800f029d4a5e2bf859aa52b1a2c342850ca5270b6480b52918e12481a2e4c7a1069117162e486850b893a76736816f1d394a3e0098432a51b1a6c373528b88e617d2944c611015a1222943c1fd248d4a163048668a4b31adc92c528387ee1192940c38d24d143ce00c800721e549fe3038598a4e301c40379270a4fb1c943e6842aa1ef43dc04e51e18d6a0e2c8f0527b8c1e1b826f2c07500de117a15fc323057d378603a806f1bca16c46f052799ff60be293bc6af24ed43862e390e10b9149de37c8f78a4eb37640b88daea4e349b49388d9f00e201bc939c1691b5d49c6038926d00de36e2937c029003a04dc1db813aa4db49b40b781751c3149b6712816b1ca949ae129874f02a946468c881889d4b05bc752526980e601c435a833506f9499e1df8f8124cb0f4c931c7c310c9498600e802b0c1a184412149918772264292fc3ad032a06ca6d1c5ab1b4549763d08344a4b716ac70d525980ea01cc31c85c8a4af0ea4370520da41a21c292ac07300e2494e19a8380a4a3052448e4e9f80ea01c40378e6f1baa05bc74f524f80e601c4196837c9d4301c40378e731bae05bc750524d80ea01cc925c57f0b8d3d8e3578f62a4931cac3e9842b001201ea1e4c1c10791491e166885a8e1f1c3c12652458536490e19a924187560e7a91fc1d709ee058291ec1fd24770b6c1265239895a41be83787e4a46f014407b8084a46b12a422350c78df6431a919c6450b0e1702918c6bb0de148be057922d875a1b82804c1cf05ba4022915c1c5021a0552914c069039a1d12913c0f9034202ba912c4c124471034348522185a6094a90fc11d09fe059a90ec1cb02a915562358554a43742dc37e869f0d3231442a386f2a4333f4c242521787120fa290ac1610701484e1d389a2a42307dc2b8520f94ee04b44e7520d825a2282905c07102c200bc06f5209940e173c5025207874e1b82902c63924071adc37752018d821a427aac70b1ea91b3e35a838d0d9d47fe35d91c8a3fb12fc29691130a1d47ee1ca91e0a3f315fc2cc51f78dae11b424251f58c2a15ec2f051f38772184405682c2a3e3105c20f803aa3df0efc1ea509b812e025484d51ed8d624782865d0cb00f947ae3f984e88e431adc39051e9a2a20aa28f3c097012614c28f2c6b10d99478e1fb8fb0a3c31c1436651c58a3e47128efc0970122180c24251dd8c0e1b82827c6ff209d476e18c866ea3b308ec2cd51d78a3204b47c851d58c1240928e9c8510d91474640987a4a39f024404981b6a0731af481c51cd8c5a201c3a251cb812e024c2a38530907f1ab441f51c98dfe1bca87ac49521e9471e35091c69eeb3dd442f51c786d21b241098850a2ab1a5c8aa477d812e024c3be5179807e45e403d4f8d8d2e3e328e2c6b30d9d470e3ab885ea38318cc33651bf9f4e053210bc215042e1a428dec08d05961d12386c06b03fa1c328ddc13f08ed46e60478497101546de16c81cf1f9908960fe8224a36b1a8c37451b388f21b828d8c101235f075406f51ad80aa02128d5c7070c1219aa8d4c5d31875469e2e885cf1865216642c8846a34b174450f51a38dfa15aa8d0c51d0ad5467e25f9126a33b15e42cb519b9fba3c528c7c6b3231d439e873842aa33338040b98de6a32f03e46ff4e879d0e16a4731436d891e43c4218436586ca19cc1b651958b7a098a8c9c3fd090546463b08737013942960e290a4a31f147c8b9518d892612b28c5c03f013946267f1809aa30f18342cc51858bbe18aa8c1cf5d2303180c2fb517f820e04346f4517d867a00ea8bdc7110e4d45e63938733013d1f4603487d0a027404c143517780c600ea8bac6fd0ddd45ce3818f78a2e31afc348478185960bdc3c08286a2df12742d3842ca2db198417d516983ae04640b35147894e112a889c4a12225442e19683b706b10e1e35a83870d9d3cf62f189a7850a0e724d1c3350739264605681b8926b0e5479e48f984660d5a460c7050dc104fe25f852e827304fc010813890db185c37443ef87de23021c8c39107d10fbe43689a70d260eb41f788df8e061b821f7d16d13460eb4044808d0dae0fbc4c8860f228e237c414878f055621b44d382eb05e624d41ca83e687df184446f910b0dae45b44d183ad10da269c044808d10521e3c15682ab22d20884175893511f207d41c883eea2db0eb443689a722d71a4c38090a0a29f17fc3705113880a111a882c7010dc13efe33b85969343181c337497b90521e3c78849699ef21a142cd488f83ba15ba436c86d134225ec44789ab0a2625a24d5c4732121223e88989ab111e21247c2486d90da26442e989a30c12440c414878f01120234383866f05d60c3c7df488f92f6223c3838823220a21b44c888c1075a1b84340914ea25f0cbc1d1488f934621b42e9899090db223c42487891046451c34a886d0dc20eb4460486da22626ac047808d0e161c1c49a89a30bca26848b488df10da021c0458089011a) (ReplayFast.packedGroup 6 0x19baa05c6c91092203c3d0919d09ae0d22a02d405281629eaa02c46b280a1c1c9bf940f075a500c34186e0a81f1c1c04b88a114e2503633781ef0611501623194050e0e15ac9bf851103ba50349edc3ad032a4f6aa06ca81276229baa05c3ad032a14bc3409158a80b5014a04c5790e0e4dfc0ee88298cd219bc30982eb105145462bc919d08221224334866f0132184c17585e122a20abaa03c80d104217843098668a80b0cd453b9403875a50060ca839ea7ff1c049fa53fd9ece4cc2908c3a72522484434181ef0612037c9fc92faa7f707741ec53f985ce0e72815c31b20554fde35e843d0a114fd635a838d0d994fce35786eea7e3148c7c34829905217829f7c6130cd94fb617591aaa7d7184c9d353e984424f9e1918342a67f0eb499f52238816488a9f2d2970b8a09948d553e384364a5a9f0c3a722094f7e1d388c0a7bb066429753db8a5e1a0437053d9894a037a9ebc3a725394f0635f93309e4f12943344315a7820c54189c70906250c5604b83ab279e11bc14883151e4e1c1c9bf8f210a5e4f560cc81f8a7a747441a353c59682173c5a15027861e4f12414d02710514f46252866ca79f131c0cd852ea79b1aec37953cb8d7a17029cdd39b17254f2622b805708bd4f1e2528658a02b405443253c5846e0b0299cd3390de54f0e1918f8ea7830eac3839129277f1a0c1ce53bd8d721a429ddc6b10b954dee1d8937a8b93172436453b98ba62d829dbc38906ed4ed61d888c0a7671be49af53b1877e466a9d7c037004a04ea9d6c61f18d9237e34988dea757130401d4fe59fca1b229d4c7070ad54e9e35383bf0dd1480e37e9202a3eb1adc2e5440d881a0ffc2cc51098d3a44248fa53a58d161a1428453a3883647e29d0c57f0b814e7e1bd939d83ae04640ce539b877e2d129ccc57f27254d8e1859362a72f1a8c30c86e6a72b0a04158827ea7271ac42e053919ee20d229c7cb4b077e2cf29c6c6170c3e30ea9c5c12d13b14e26187866c8b931724424538780760cf49c2c4c30d214e0e09689c6a70303d47f451058d2644129bfc7070ae14df633e86e0a6c31bfc9b048c18d262302793c1950a5e1c1c793485990b21b229bdc30b058d4c169828c40a6f3148c2b55377883a1222102c2051e294dd641388610dd14dce20d845aa6e338f472586e51c910c5606280a7062a00ea189c31326a146d630c91b4a6df15c40e881f8a6db074406f536b8842122218ac3150912018c1635369846e16829b3caaf0ba62ab29b2c2370b354d8e11b82c6a6c31bd437986b726294d7e35786f2a6bb0c34163535b85ce195291cc0ef247141fe11c907e9f67071c7d9407f81de01fa82cc11120b13cc60738f30a5ef129497b524981de49228b6c0f522d946de03591b6a09b03ac8265359892215021b6c0ef06d9437e24e90dea1c70764871509f8952427a994c68d26514c3634f930ca6af18149764fd180923f42961c06b25854d560e48188a1af073486b51a98b9e46a29a9c0e90139459e1d69166a6a31824337534f81d2421a143c2d5050d2136078884c908b125442252f9891a4be2969c1d925a54b9607d92e4a583011c960534d83a6058291fc119247d46561749194a6970efc7c0483980d220e204fc0e3013d4d261d3839e90571c0c415532d8dfe48c2902c32f265945163009144a38b1c0c8e24f6d8df648122f7c5ef1ed94d1e02d8242a68b09dc8d553438b621c3a9a0c1950a614cfe0ca852f0d1e0e8a99ec4ab05ce037a99dc4a709e643e299cc68907394cde11082aca66b17944cf53338d9a3de42e185c1094e13cc87c82670b39445e8818221222e20a2998c33506f123f647786d711fa18244818611119a0bcc4759331120e18342e988f6a6630e5441548fd8112023499889030c1617fc30388cd11fa23dc88188290f1e0aaa998d3310c1a23da998c6d70b9a174c47783ef120e1ac4997c5231ef14cb61d4839ca6571ae48535329873e0e941d58f6ca0bf03e482f53279016004c2155109a2121b22879d0f3049d4c9634685c6a6471604300859aa64305bc949531f81da1c3a98ec68f06f94c6e7d3807aa1b705d402090daa6330cbc1d4839ea62f0a7c3db5315894a0b9c2f886528e1f43cc387522184024882989c557027d4c4637e86f2a61f017c09e530d8a2612e4275530b8d521a7c3528ca2a6131b0435f8448a60f4c1461f861518894c1630c861718714c0e8d28a24987b17342e98c3ca34f30d48d38c2ea6031d3c0a952ff83fa0b6412552fd8b1600ea97dc7090cd94be61fa8464a5ef17c48dd4f67841e3d9a97ac04f0b2a104a979c6030b1a11c42fa529f87721c1c94f52f1804a4894977c32d0275194610382628c9f193c06e8650a5db0a4c16052eb9c72367c1398e2ca5d30b3c07a92e78cc63fa2972c2b325c7017405752e181d2123c28a92df9e66426296ec7e5095944d689a84aca5b73d540fc523b8b6248ea96cc1bd03114b5e39a8773044d4b56340867d0a1d1c8e39186e6a5a714a40ce52d1850e1e148de52cf89921a42966c1cd09ca053a112c2a503fa0b347f98fd1079e1cd43b98fd9044a092c19f8361072d4b2e17983d8a59309c42cd52c7835a1b82962c1cb252501e60df8078a58702341008710a583039404e52bf8c12166a95ec07500e61af42e352bb80de00a400e8697027632b295cc3631065))) (q (q (ReplayFast.packedGroup 6 0xe0c7b394cd0d825182a71c617291e3e7c2f154e19fbe12b2a6fc6fb0c7219a2a6ec1a509055366a6c8c84a81704cc11c835ca5a30b2c9684b1b8d422c6a8e8d40b09a2134c8e854db86460d1aa6cc6fb29af182491650a18df64282a6ac3230af2534e25c9068a80f0efc30b9406a7e70d149f984e8a9a30bb4a67c0c1100a14f2a66c33528224cc21a3c57909721c4c406879f233a135c1a3526585e64992a65c3ad289d41a6356906927cd5326356832320d1531e191812d0689531659193e917814b2611092c8a9870c8c3568756a9830cf41cf508180be4202a5fc39523d9148635985211f0d52f69a58f7d27cd51ce1109472a6eb4dd4a5dc5790bc552e61799266a84b0884a1282aca96f1e3c40a54b5832a4c62a59c47d036952c61ca83e8a0c701d483154af87263d8aa56c27308b552ae203844ca95306cc0da94a780b204ea78ecf1d0d914cce2bf9332a94b04740b154a38d6e1bc29dec4c1277952862608690a93f06941ae5459875a0cbc41d9459240952761ca9138a93701740db54998c2e4e9aa4bc38d0da152563518c18a9270bc417680c0a9230b7c1ce548f8c2e1a9c373548d8c7e19a2a3dc6bd28f5522e21e845ea913095c2e354878412511aa42c57f0b394f2e21e93caa90714dc37954818d7e51eaa3fc607252d51f630385a0a8f710f42e354798d724722a3bc05704f945c634a857f22e151d611e85a0a8e7411c1a1547188361662a37cf5d0a114dae30680a926d551b619186a106cd51ae0378073050150be066942e804f024c0139454a8d345f41ce54678056086414a80dea8b35164a285465888a17127d4ce751d8a376476c8e471dd20b641b1816b01da3ea2a31c69b0d421a745e95461a7ae06340b08376a8bf16142cc545d8af618542f1545b8b8e170412d8654a8b3035414d545787d209c41f55455873e0e8404a917ca8a7024c04a83a0a8a30eb48be803b289f06441cf543f875a4a740c883ad253a50fc0c68160a2fb0cec8be544d8b0a0862a21c3a1073e02543449442a89732941798b32a8930bcc1e9544785be0a6aa22c23d0b39510e37f8f730742510617386f0a87f0cd435d9411070150f61ce85ef0d2150ee34d8f90a8731a5419d85850d213cf62bd861f1e7907c60f883eaa86f1afc12e857f0b8550d693286e8a867171c2e1943189521112a17c0d91ee54e8e30693a2a85b1a54306922ca8574e9c1df9264a8531ad419a9215875a0e741cf8f67031a064490a5427875a1e2c3e083d903ba0e740dc828501320aaaa12d3910f15508e1d6878b134e3c42a10c71908b54ff69fe9212a7e71e843fa53618df24fca99cc3a726c21bfc99c541f98fe2fdc5908c6f177e50761798221057d506e0af850ea833214478a5417964a4fa45e1541584da1712a09cbc317f60efc64454119ece0e72a06c3231f215026346839ca80b04947bd53c78b0a08bc2cd53c38d7a1a428e8d1d123394f060789286a6bf1a4c19a86b50d214b267b893e6a3b71c248ed5165a2ca1492917c5e11f3e4a328a8c335074944ce1109115877e0afa793c2eb27f50c5630491150e0e0c549bf8f2708ee3f4c01280f920be48bc9138683073d44561878fc096370c8c41e913295f709749e049e995f62c6c0a489e895ab03e40574aab8a22117a534c67d0cfe1702533cfe7278d0c56304831494bf20743ea438b866a484c35a838b1ece0de2414c6d726f11de60cc91150a5d0c5641486fb27b64f3c18a809714ce297c5558a690df61de430993db279a3db4231935f15060c8c56a8ad90af61aaca024ad586461a84a02857b155129a637d93db14e5299e41486fb27b64f347b6831514ce29ec5348acd15aa2a2c110857727ce1e94409878d0b2e10449e14a678ef2184c37d93db279a118c9648f6d281215e42f0882510223db437d915126be299a8a8c22122a1299e53385cf14d950265658a870af61aac19194058bc220947b88757099e0d12964c46314ee15e42f0882510963db437d856b0a224b249af8a7ea7ab0c8c3558712a78b0c6c33752c99e2a4f1289ec5a10b36108489e521186320f9a8e8d1d1069120a618a8829280a025c9e78a5f0d2a4a44383856b26fe48449ea92c90a493f9e7f3866ea80f49949d34fed9fda19baa02c3ad27c30654297936f8d1e0e7a52fc41b14be16641d681950d1a0e7a964c70726de19bc29786870d164b2436653d5a7aa04fa908c1010cdd43763598f78953b1acc7c34a5f883612242cc87190d1a4dcc03a8695083612242cc85a10d161a1402d90dc90530c54414870727b65024a02940714be08849088adf27c22a72908c70708c615e490854098e0e118ca06940915be4de4555540f81b207e2a06c70715a24de45534a5f94da4f8452f540794fe4f845385405a80a0eb49ed91050e12300aa02ca9927c22b429e1d35109120bac04c82ae9f7f15e419186a727ce1e943cf88130e2613348ce4ae1825a2722414c315280a20a4383856b27b614445708a69159a1a6c11086c91092203c3d083490686135c7df48bb844222769e18f14905350142358315012e20a4383937f27b622ec2bc8707012e118c44e82212423501c8a8489d8e0e2274a068a5e91774dfc3838a99117648427c7c3231f1e1b22414c4630e0e15ac9bf851103ba4f6ca0785791051503e569869b0d9221443e183d905d6) (ReplayFast.packedGroup 6 0x2cfc48a822113022ebc8e846418e0e3c5442487a127d223cc3204c878d7642dc90a4641a9ae182433e8641299131fe383869729ad26062a686218d724492234c38b08d2500c4c08621164631fc5bb822123a21a6c64350a58a3a53aa5dbc9a729752606a0184690716188490d8b2318fe53f45bb46218ba60e2a234c38b2806532c1d6883b08d22edc2e98c8718fe26044bf8b2313061a6c2bc8a390d9221244118f3d185231e43108bc1070a53c4311d4f306ad188634d86c910a21f0c42387f30f563c6442493b1077e4d2c9d3907503c2077c311862129261d144028fa30a7a12e40a4883d261a0d94194923aa0eb0efc1e9479d8a6e12e47b544698f3a4f4ca6583ad10761b142e9921b1782260478a88470fe628e4614952518a212e40a484e90a6e11a41cf4bb78ba62fe23ced0b7287d0e2e1c586830f3a2bfe38394d68f3b0e2c57f879d176e508ca8f4bfd8a3a15ca5dbc79d28460cd41978b79216e1fe65fd8b2517863214a09941c8f3b0cd4197868306421a3c1d68bfd03ea1c2c370879d0ff2410c6408c89176e2c946298221068d410e1d68195296614ca3fcd529190215e45928c5317860884a69479d8e162e445b68b490af212e4356879d0ff23e844fe85371ed52ff619a832f06421a3c83a91331d162ff42bc8c809d170cd4197833d0d1e0eb40ca91270a66152404b846f02ce3dcc06a917d072e52a401e80a90aca384477a8e751d164d4c82190a4a2672d545c88b9516da2d245cc85790c2e12e43529526a0eb54a46408b790af22ff662984b9282d2c2600f813b239d2bfe3818689287a1c0c1d68b0915fe2ff4341870329ae0cd48999075177f2fdc6418bbf077e507a899c335065e1a3c5a88b6917262d145ba84b9224e14dca7d89f8984f0bcc8994bfd8d121a3ca94932f184d2bfe38183ad15fe2c260fa94b095ff1a0c38194d7066a0cbc58490750af253545fe9511162a2bdc57f8b23164e12e4a615511844230b47df8ba297fb54445fe54d596f654445ac4b09866a0cbc34795292a162c245ac82211746535460a55298a8e449aa61d4c30c2e217c9d35527a3864e9a83ac703075a237c344868f032a449c299847d20ea06d2a92c6fd0a9a4682204c6fd0811508e2a1919e87170e2c8c79422aa472cd41108b94a847508ca01951f8e1607d42b9851d1855508ea018c812806508c38386091f1a3c34615951b875a1474a8d9156a847500c59290b72806547c9c8cbfb280632145bc822116f228eca11812d272154861d6839eaa3f2c94a1492258d821a5ca6583ad1076261c1c2835906ae0e7ca7981a5244a1004241542997f63224a098bc3190a1a9ca14551d8e0e18242b98f8d1e1a546e0d0839eaa1f1a9ca30c3bf285150f628f8f78a7e30e4c8e251e98a46455a1c8c6b527e10e2ea1e838b072207d4a0191e926fe50bc2b084ab22bf1c2c304915ea85f0eb40c6942ea3d3500c640839128063224a01870b03ea0eb45928c53190a1a9430b946116f208841a383231786484c14283eb29760bac8f45461a806314c25c870b28c228ec5e181492a12536e35288630dcd0e461c8940319010e461d6883b07221c1c3048f8d28063c3430480a50e0e0eb44c3839f031a06847a0937e87230e44a01897b875a2fec5928c850c2e536c5bc8221073a0a144bd94baa9b7314c3528b2517f6532c1d6942928260e7c1ce818d1ece05841c28376a853185c1799434976f1a943538bb69e1b1824242831518ef128c7e94391a80632221c5cc7703ea0e2ca019505184e07d4a828c2d03ea541438183ad1746305458486a707222d6411094da98ef0eb4a01916b2a1e50a46138c7f1e1a1864a868c76a853543c1d6940322d65444a148c28aa33049426c5429875a45aca88861717be2c24179942b28522e8aa8bc3bf202a4e9aa88cf0d0c3e185ca868c789e1b1c0c9bc950503aa158425384ab0946122c29195111e1a3c3c78480f52a2b0fdc25684652a271f6c3f155118e06148c9bc950503aa07cc2b080dd09560c7c771550f875a500c8b58c83185a2ff66438b2717fa0bcc381852326f254140ea81f30ac20374255831f1dc6185463e950d8d624cbaa84c5371f414cbe381932eaa0b1c0c2918572a9b3032c2b0543daa12500ca1e867d0d6e53642e68c7aa87b500c62984b9190215e437e94cb075a20eca1f941716f21a5c1cf950528795426a0194cb075a20ec349839f2a0a0eb437e86930d5e50f29e9c3ad031a0e7a234c6fd075a54242b8856b033e446c292835d29e6105423493d2a99344942a880df014a4862320c6410de1505e5e194c9282d542e2919276a24b1bf489286eeaa130e7417386f4aa0f0e3c1f4543da87a1bc2a82c18d0dfa0eb434384c9005a100420593d3288351041ce53d38dfa120c0d080a50ae2154406f44d189a2134c9e95503977e22ec59053d384424f4c8ce55018cc63e5aa7fc6bd0d224bf62c492fca913162ca4454fd84424742a7dc6a502924d2c431c86309d1216634d8858a4230e2490854f995ee2c5425c8b1aa9ef18248ed52118e124842834c221064641a2a7ac6bb299951ce1919472975f1a7c3508baea9e708b411c803aa9e31afc12e8589086e171aa77c39f033e0d62a76c43b0b8d53ae21e8456a9d3182424454e78f121efaa30c32f29960eb4a3054e5898216249e15461a426)) (q (ReplayFast.packedGroup 6 0x181c34a9496aa37024c04b8532aa23056c94a550782b60df2a81c37b04ce0e02a7cc497250553be78e93f0a9c70c1c31e91aaa9b31a1c3448122a9ab181c2109474a9a70c1c31b91aa804f0eb401354cb8d7e0974a195139876607d489c4dad82ea05a46d654c986ee09942cd868d0d0a0deaa62c75d0e4d3c3634d8f0c8b7716ec34854c3876607d40dc54b38a6e15baa58c6bf0b8d52860dc81b502263ef2a4fc06102754c2e36094a0964f4c2c5935205a40a19b2939c543027d49b69368db924e6367aa4bc3ad22b14e1635e93849b4b025c6d252019e3a4802a32c5c5282e3d12605c1931815480625f9200a8b3505ca32545785be0b8c2fb544b83ae05829a9c0630b3138a602593529c3b0cbc1ac4db583ae04640af4da587fe00ea3dccdb51c5236940b78e1c8c5718ac3dd87b89cb3053c007880a9b77041c0a74db59b7636d40ba8e589b7705a40b58dba8f471e8c1a1543f818e5362786d30b1e1950f60ae837ca853129c223418b831606cc0e98122a2771a9c89d5427865a48027f7c46f09013be67f783769dd33ba477c86e51df53ffe9f38fff2275063e0c7852ea83f1afc78e8690a8270474348540b9db23ac414f8ed4a7e31b049c253918b361a341ab53798b361a342c1858506ba4d96098803aa44b0cc4199803a9e3b0cdc78e521986e21a42902c0c90196196278ec33900752bce34d8f1c8e471a6c3914815902a2bca899c6c109860ce434850dd815a1212821c7af10bd3dde08a81170d213a2e35885c698ef0ce41bc4c538b0218149b24c0b898e14ba5dfc54f02ba143a593c69d18c5283e1d694ee902b144c28c8a0e870f0e2c1c384d18a2211a63858f76870f0e2c28883ad09a20cd459f951d09a20e2c1c38519167e20521c3c4d108d20e2c59f8387164a1b045934387871613441c384690d822cfc19a9391164f1444a4b44698716134459f8469164e320428985d318c911a61c5878f08d12366253845e88d313441c58b270a22236419a8469167f0cd4a014b278716144436784d0870f1444a5a8387164e320259cca250a2a307a593c511164e52d41c3833524492c9e28894b511b20e1c19a8468960b295428a8c6895e72fc428a8a16870f1c0c1c348d9875a0cd441d86fd134648c417388d889a30e2c28883ad09a21c1c30494d70ae615ac3419403073e06844efcc7709091346268838b0f1e508c28c88158ba628e2406c02f16111fe6289851913bd1e3e28985190ba628b2268c38b208648643c78e8b0af2134459c8b05166a2bcc57c83bf06461a9c436885d099620f2268c4d128461fe45bc44d198a63a2c1d68195073e0c8426891328f1f1e3c1c59043243220544068b0c902b1c0c28890dd102a502c38183ad265e4de43448537073a0a142bc8b23164e538c57b4815a8061a24997940a8f1f1c0c1c5851121ba4864821838b0f1e4814406d32f0d12500c5df8b748f1f1c0c28893f10f1e500ca888b588f1f1c0c1d6932f2a0a4de434486b103da14dca909403034215842518483073a10441428b3f04424674406881510421e3c3d494bb0552531417986170c2a302a59fc57916ee2cfca718b7aa7e31a247bc52198716486437e8511081215ac2a38c52a40b481451052198716144493b50438716410ca09921927e22c44a09838b24324fc4a118c8128260e2c90c93f1284650a2a0bc6bd0b8548662889218a817277428a8b06a40b145460d504387161444a09921920864fc42b68537240a2f5c6078ca72896499a902d42328522c92821d219065e0eb4821835906ba09d4a0b9205052a502ca2c843508bd486619783ad243215cc2b686d7285e0e7c0ca856101ba128ca0b949f0909486619783ad03da410c1cf835d032a0684a0b80dd0ac215ac36b9218a82f4434902541387161444204941296332c6428a89e6a8270e2c19794030a2249dc629cc530a2a28ea859c50d216614229e9c69b0d3e31aa90bc69b0d422f6a5c4c5cf0ba62e2290ac1950a65410e1d68ffd833e0e7a367c7030d9d3c363518c609d172f5c6078ca7077e2ccc5c88bd7194a50746074c87843609e25aacb5504422c1246cc8d919071bf42b585730aa2446a58fc3fd089125ee2bc85e08f630a048d6827a88d325ec644438b88d21c2c3d8868329ae11a438583ad0f621a0c3708335065e1a3c0fa838b20862c7a590c4b918a11ec623494f70f612bfe38581f5075a3ff246cc02b05351ec62348aff28060e2c59094031906236445d87b099071c2c0fa83ad242d2fde1c7913895ff11a438581f5075a515c7ad46418e1607d41d6950688d311a43418aff08d20cd4197838b0c822c7e3d88b1f1643174c5914b1f8442227446cc5d317811ec62e98b768c8311a41c586c528463a2a234c64108d20e2c3d88c7f280618245fb8c8316421a6c3838b7504421b242e4884b024a19bc17594268f63190423483ad10760e2ca018c870e0e0eb459388d90d361b24424884710463c643048f3d0f622c7a643c38b08d21904a018c7f075a20ec643869b29fa1a6c36488f30c121c1c1d68849108e208c78c8f3d16e61ec63348fe70c2618ec946911b0f61321e7868b7b04424744616869f2a363152575c43d0a3a11724c0c1dd0f611906234838b280631fc64386412a062dd2320cc8718fe4f4ca0183ad107615e43208aeb11b22604a7c46418c82) (q (ReplayFast.packedGroup 6 0x42328ecc60d23b1593611d947ea6c7183c9b155abab564d2a84ec3a710753c963088f24a05300fc81495b0916f44bc45b4e9b8d121a342e04e6ba13a17e2584ce9b02de39aa45bc8b7005e0eb458448b7812a024c1d2868f2a3622da8f1c49523c5592e3039290ac9318342cd56478c1a4a5a76ec26f0b8d3ae675c85ab1db94c963449324ac8b207c3bf5643853e37cab20cded0b2a37e2b1fc70327e958f637c93f4ac771f5cad751078762441ab1cc095012658de1d383a0a25f025404983a9225d574e35b85872ba558d63048484ac671c0c366513d8c1a44f2b18d113090958be23585450a593f1e04a80971f8d58b61da8233058158ae1598718a96f0abca5b8596ac53118c4bd55e18d261a5caf08b94ac4f03f48d656258a3a588e2a1856aac431b5436d866eac3f173c525561d8d2a1a5c5becb8916fa17445c0561b8d2a1a5c5ad85cf16b9586608381cd029d585e34b8879025a239ab0ac0ef01da3582b09d01f0b85584625184ab0be957e60ca93d6abeb57d4afc81f32bed583e0fa856ea7df4fbc37355f78daa57dc06f560d83fa0b34126560b81ce3372b04c48f0959581e3e687c69e673cccab45605892248e29eac57727a943de07490f72ad157960e58dbaa49303bc92445098daa1b6c3348fe72bca19f43408f4101be12a428456038b9e2aa2b00c057207557fe06d86d50db63d02afec38906f157ee040841d08c157e633e868103aa074c28555f78a964682afac6d50ae557ce28886950a32456caf58a3f2be3174452155ef93fa088452255ed93ae04b453f55eb8ba6173c28c8a4aabd3020c22f55e78d061b7441d55e58cfa1a0403880750a19456e36a86db22b5578ea978668a2b73f048ad91569453146451455e1825a2952aefc6bf0701577634b9256abb713cc7a2440b8816149c23b55d984ba575632185872ba9575e175827aabab1adc2e14217842e0a6aae9c6430b814d86307859aa6671be49999360a9df53bc01d552f895654baae8c4732681573e35c855f0de557363038668ab9707641cf52c788fe4b1aae4c6df0369571e17b8ff4ab8b174c56548638d4a218c37555c38c2e178aae0c493203956fe30685a0ab7b0e1485f55bb8c6243aa773c6dd0365318677385ab1d7529366308515149956e616c8250ab6f0b342d59594ab6b1af4a4491c3007556ce2f8829aa68712749a155b181c601f2ad7c1c101e61d1aad6c64f0ca612ac379557f871255faad5d26323dd4b5e02482a525ae039a3cbc1e70eda1e5a93ad27502f605bc73a55a9821a053a7fdc7eb09590bde7fd82f6ab4f16ac38755a587ee125421655a3807e01ea70bc6a10d3e2e826d6c1db02c9367670b8dad1b3956863cc884c9c0f02340458e068f0307fc14f878087bb37dc6f38def07ba37c27f0c1bf1fc20532acfc1691be93e6604682cb053e3e62acec0f303c9512e08c944aab37014c09d55998942101422655978b5248f43bf881f0ba95656880842d2b27004c00c885aaac31804ab0559180d201ac1b5558f8dbe19ba00dc74d003612f46dd558d8a8e14baac5c11102c55626096925ca4f303b493c807c8b2712e458d859311394a36946904306d54306031824286af0e4c11d958906ae1b7c36c90c10b355626344868d0d9a1b5c2cd43d78f860f5aac3c3a906b9561611d857f06ae1b7c2cd51c38b1211042e34b19a3861baa3fcc7f91631200629e81890eba2002460c6031181560e2c385c2aaf70ebcabd558188ea14b2abfc25d04f555f61c18f8aaaf70e0c85f546f9e8651baabcc0631b493ffe3538ffea63f0b3498f4f758d4e3dd47c05577875a0e7c34183a1012a48b430186111ee555d686481f8a03b03d480e500780ce401aab9c0f505f212bcab8c7eb0f3555be020810901d653160c494c500f555b60e684df1b7555ae04a82e501bd55a624a83f7085542160e69084a6b717c49ad4e1782ea05bc70b55618b0217da643c2eb190d3e3e35095611f1d559e395807aaacb1f2c20951118b0e4442ab1c6892805558610d827caabf16ac7624ea592560efc4894ddb9cee3a946ed555d88fa06daaadc687224d17a606b80d50bd2194a99cc609267155663098722aaaf20f43d6836aaaab109c2148fb09cff01d403980711cfe39842d88e7aaaa31ae403a8071097e5542aa9c3b706b955462ab850ea49f1afc1c2924eaa9f01d40398ebf09ca3b1aa38c5810c0251c2aa6c07300e21a34342837caa97010c91c5549891e48e2aa3c49b0a7d45ee8bd807ca6e701d40379372aa8b01d403980710d7e52c43468380aa870eac8874e8b8afe01d40398e8aaa8301d403985c4aa7b44441499408a2231814888536387624d8a8b6c2d122d94d5e0b4953c97ef0ebc5fb4fa18e163e827e8c3ab26ad039e0738fd09c3b0ea470e553f82224d32112c0e304493eee0348fbaa1d30704874529980d24a62999c6b1266554f60df8dbaa493011403d50e782de49247a58835002e0014873431180aa3e0a180c3110602037aa96c6fd2a5954ee029808491f30ed447c55398d6e1934378553784b6170a2ccc599278e47c2a9ac3b50dc154ce2a98570aa63184489451218c7e4482a97c2e3236154b62a38570aa570e9c1f44fed9fda19a28ecc57f23b1511619c83370d7e49342bf94f123e2511478e55279c8e37640b58e74aa3f036406d8654aa3b) (ReplayFast.packedGroup 6 0x9bc13b8de91bde37cc045806b07a203c4b55876703cd5a46700919902f6074c6f5568d89ca10c2b3cc16f2b8f0f346ca4fc5ac8637ca78fd6432cf238146ca80eb1bee06ec06c8df31e3e0d847e283c98ec60f2278fcd951bee0f4416780eb2cfa37b402195c7053a0a7c6f8820f1e3e3c4c14d8dfb0b4617c487a8dfcacf336540758df72c8637cc32f884d0f2a59f43948ff51bd9590e1358df4ac83197c17d52a18aca040a923c4a90899435e080903c87eb12341fa84669ea309b43cd8df287bb00541e6c26f1be9005607e8def2d9e0f347008f3b002a37ec22990d71ea246b46f88025007a37b4b2082012c8500561e68e010aca380c79d8df92d9e37bc45b80fd0b560fcc24d842d0faa3f2c7d187e50eea37c417380151bce40f42528dff1bfa5a446f980f50cc612c200acdef0b560f347008f3b1bf20fcc2b28e03093610b43ea8fa30fa63d2c00a824f86c637da00ac24f002a42121e6cdff2da25b3c6f788b701fa01bc9238dfb0952435c6f882d304024a8406f903d03aa07446f38e031bee37a41ee84df06c65b1c1e685dd0b461b8c32c52a1ad9e37bc1718df301ea198cb3c820105a637e46f69641009e0a7cb4692a1044d590e91a85a30eea1ddc3b88df5044e09dcb2156cfad9e5b4679d8e0100ae03f404284511bfe491c6fd56cf9bde3814b6896792d9d5b4632f9692ad9f37b4b20959694bf297c2ec56cd87ea4bd286bc4a901fa01bc04a82e71bee037c81e82d903aa07446f38e031bd20d8c8bf90d70ea23e8c95696b0a1af48ac86b84db1c02114c7a8802528615b2e1728df1011a0b846f982e91c0a01a416480dd01b203d424986610e8e1cfc3dd875d0c5218b42ef86e30dca37f470185610a52460e6f4917f031120be7028661092603d42d182c901ba136c21e882f1bce01a40e596c91bde0b942db8df1237a201c314862d0bbe1b946fe8e030a86460ab64c1cb00d20d8c9358fcd1faa3f6400a8252a4d7003c008926a905f110441756c784a65b163a7922aad8719849c056c1ad7a07a2a09c11b28253e967d2807cad7f3334246848f092237f46fd8e032ce65662b5ec16f2d77057c6f3569b89b61394b4d56b98a06380ab5bc4911fd15ad60bd8ff6ad6737d41338decad6359e46f656af802e00640a7874f049939663f287e10e9a3962879c5ab21e55ab603780ff01bd5aae0e082cf10155aa604682d51f99149e05b80bd091e123424884931bf637f47018e05012e5664a9785271be55a9e7d28250a2ef10048bb56a59bea0dcc6f356a383b60582b50c5ab08595a7e0219696ad3b010c87a569b82ce379ab4cc4931c095a5e077807cad2b0b3c6fb5689ad1210b2923c8b701fa01bc247806d2d2e004c00c83f71bfa5a64b4a84a5248e16ac6f782e901be06ec6fb92e92d25491e07e806f091e10c426d84e109ba379c70181d32896482ca978de905d237cc6fb81c71bde03d49235697ad2e5a66702879b2d255a5e07e848f2d2a10b421585ab09b6138426e8def1bce380c17481d30956482ab4acfcb0fca123c81996939be65a4613b8df4a06703d4819568f8b560932b46c29f05f15a2e1b98df4ad13297c2ea5687a95637eab42c4a308154a8e04692a2ad0716c424e8fcb1fb210b400c923aad0314a47ae567f892637fab31c5a92196598ab3cc2751be9437e40387e88b6737fc2d182cd2196333439e848f092612446fd8e051c06149c6f58df72572379c0ed85030b663d12865c0030022432a293c5a303aa129c03a85bd1bde0b3445b90df01be37fc07e8d95283e37f42939678a83f023c246873c8a4f03f46ca85bd1bde168c0ea8ccd1bee16cc6f3852706c637e4adc901d9f4a43ba2d9c437087a22dc2d985a300ea40741b095b91f6a1c9403e803d02c20474a0f5679894e075403a88b721be037c07e8d950b7a37bc16695db1e8a140c80b8df6a1bf16f46f785a305ce37c43ba877f0fd63cdc6ff45279bce16f46f78075116e54bc6f982cd1bfe03d46fb81cb1bee16f46f7933b03aa333429390171b2a015c07e908988a20212293d0890b6601d41ff8097083a10f480e941f023a149c264501d82ce487c08d8782a02f379c8cc90168f37169c247879b085a3f2c80e479b891e1e6c80ec7e520391e6e00c80090cc20b4407a879b05f20a742d3848f0e523f6403e824d1b2a37bc1348ded053e37c47b385dd21be1f643f0901c8f37123cb3c879aacf737cc16880f5268637bcb3d967d84ce37d2b3dcdf3091e03d46f6804300fa1cbcb3cc7eb203959de2478dfea6b304646f481c71bed20be16e8493088a111c26d85030b46380c37281cf0c5a4d64402882eaceb1edc3cbc3d103821e5ab16c60b061e58b2b39c4fb0a020842751c651050536e67518db902e63952709c17302f205ec709567187560e72283c5070d2159be0ae95cf8d82142a52dc9c3025a296a74ec6fb2b9d374e74e8dd2acdb42d403e506f81de41bc258566b87e645bab34c1bf09c2054ab33c48f0965431e2a890c6accb13dc0b58d04a2f3038c8bc413d80c204f2b31c2db0e795986800807aacbf597c2d485ab1b11597e6a785a71a8d59767ef84aea30b0ffc21142d785ae4612ac1c6312b05596e3e892992cb3005c215565793a204b453c5655a7162a029ddc587277552563529494aca701840f1565184ba0a02b27c097012a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7e7a580032acd1eceb218dee8f0312347028dfd0b7a17b498d41558e9a3f640aa90732441141e131844d06c2136c91543ed86c6092a1e6d415020a00dc6668119023604746f4808b079a4d643c08e0505c60ba46f98def2b6601ac1f687b31bf65a74701850723751ece1e687811c0a0ba46f782e71be20804a0a968f023237a49ac810521061dda1f6c3cd0f0238141748def05ce37c41008df7023237a4a0a85a32d2a0fb41264781879a1e046f9811905be1eca3c0d3551bde1e046ca8067023237a41e68df705ca37c4ad9810504b63d7c7d94781879a4d546f782e51be237dc1ee8deb07a256cc3c082691bd94d56ad99359023237a404593551c06127cb318d950b5256ccb4156b1ab6616c4b41d2872d61598e9ac9662a6ab59fc03595b326b204646f4808b282a1d143cc8df726aa36541ee8deb0cbe21329aad35900d604646f4808b282a3f341e680dd006e4d54b418dfaa6ab140c22685a30e794d0e1ee93431b2946ee6fe849701821d849aa43cd9bee04646f481c7079a1d84b3c4507a48e46ec28356b7acee37eab4ec503248d0f36b4e9691023237a40e383cd1bde01ac045811d0236505466680c12d6e380c6ff848f091a37ec6fe85030f065662b5bc4911bfd5a76b48969c9ebf046c08c849f093a12647018dfb1bfa3d7cacc569d9c0a0f346f7806b023259fc6f481c70116505406087612d2b071cb3cc10503110f36b4583ccacd336542d38714879b047408d8035199a098c1e68dfb27e316dc2df8690879b333408e811b006a098c2dd8e05023237a4a0a84252cd20f346ca96912cf2072470184a31bfa37fc9f8967aad233fec6ff5679999a16ec1e68d951c0a12742d1808b0e2959a6666811d023600d413185bb1c0a59a46ca8f511bfd59a60178029002a037c0708ccd023a046c01a82630b76381424e85a3023237a404594150e2a00bc014801501be07240de8e031bd6465c8d8967aab7342140a681551c06138470085652cf237aaa0ad6692c864c029f8cdfb04c609942d194151bda5a746ca45ed806e00d48ca85bd0bda0ce49f89246a643180c8754f4d82aa3d34ab4531b8636194a980d6951be516ee2da85baa37712942f691baa533073c6fb521f83865ada108c58b0c2600e401a8015199a4a646f38167243e110c35e843d0422516294cc5a32532095c6f75299a3263fec0fd80310056005416d9299011a023c6f88dfd05be08242508ded2d5a037c6ca81011bd609340b78fb50e4a3fd294cc2db09263fec0fd885aa327072c6fb517f8b4616f44188dfaa1b309946f6502f89260b747e64fe19ff63cda78fc4a9002a0b8c45b96ac9d3b03ac0bd807a90874a6421540b9817210148c940b9894e0f746f59429088a136c2818de7017237bc2de8e05116e210c6ff8e5989263962421c01505920b444214e59837e01a47fd865d1cb212ca421d6ad1be502e61ee8deb094e11142818de7037e136ca1485a31bee0d8c98095b8802b37fc7fd80150922380c05c93211b2902e66ff8015091a37f42488e03108637ec05c8e0108a6576a05ccf1f1bde37fc00a84911c0637dc0ed8de706c607546f581d922fe3fec0b8931b1fc100566fb8dff1ff63a7486c8d95017200546f588431bf63c7c6f7806b0376036c06382d901821db48178de7263607a4b48845309ee1114b64c02501094c6e1e89692a05f3c7c6f78dff1ff602e40dd82d9205d460e0b88e00817337fc7fd88431bf63c7c6f780db011e022c05c8dfd1bd210140eb81d91bce37dc70196c909b6137c22284531c01436600a8deb1bfe3fec78f8def2306022c001800f1bd2075c6f38df702de4c6c86c51839bfe3fec74e8f1f1bde06ec833873c802b37fc7fd8e9d1e3e37bc0dd801503a236546f48df701160b6439e4ffb81de03cc8c14e9d8b46210c6fd8f1f1bde036c06c85a91c0a3a747fd8dfeacd337bc833c2d91bed3a76046808f1be237f4acc93150be23a7432c48439bfe210c6f381d31bd603cc24781d71bd2022c7fdc1bb1e3e37bc0358df705b23cba421cdff091e3c7c6f7806b03763fec70088431bd603ccb3484e51c0607646fb8de922fe0b641b1808b1f9a3eec7e58fd902de3654b6b845520ce37e2b6bcf1f1bde031c8d696d6acd337dc6ff88431bd6123c0798f1f1bde0b642d596c8908737fc2478f1f1bde00540e881d51b2a37a47018df701de13944214ffb9bfe123c78f8def09c23fec6f5801503a236546f48df701de210a7fdcdff091e03ccb348ffb0ea559a60b88f1f1bde093cb3456d7a5fe37b2b6acfa71fed5b1e8db8df6acc70b6cb3153219e3e37bc0dd81db03aa379c6fb93211bd53c7e0dd8f1f1bd60f740e881d51b2a37a47018df7011637d413582671be637b407682cf00865b446ff4f1fab8e3c7c0dd816f1bce37d40eb81db04d637dc6f48e031be6022c6ff806709224ba278fcfc51e3e56ce07880ed230737ac1ee8d949e3f5b5c0dd80d91bea09bc1338d951bda019cb6a96c70e5a380c3cc8df7059e46e46fe8f1f1bce074c6f583d1262e1edcb208df1053a381410795b29e3f37d413796d70eb63c7c6f581bb03a607448c18de6adaf1c94b6a95c6ac830b44b2056d59f8a03b47fb56d381de5b462489006ad9f1d4c3eb8430ad8f076c0ea8de71e3e37aab48ce012d2236540dd83dd1bd605c46f38df503ae) (ReplayFast.packedGroup 6 0x51c42b8dee83d307a40a38def016e37eca0a85b110ae02dc6fd81471bde16c430981551c06093c6f48037005200bc00a808d011e0fbc6f88dfd094614a423b80df287e17cc8fa41e9828e37bc0aa8e03049e37a405b8dfb006e005406e81e9011a023c6f88dfd05ce14a423b8e050ac217cc2d891f507dd07a60a38def079a379c03494151f9a3f640f48e0505ce408c6f841e9816e37eca0a85b104a1051e0aa8e03028e0b946f882e91c0a0234a0a82e11be656cc1e68de700d237dc0e587470fbe16ec40587670e8a1d8c7e6874d01ba041400a84331bd60f440f487d1106a567c1378d9483d3072c26d85610dc607a40a483ca8b77093c6f480b71bf614a44228dfc88670f346f381551c0602dc6fd843309c21594700443387ba36540a382e11be656cc1e68de71bee072c1728df1011a05547019415020a1f442b29198828f093c6f48121023e0f346f39415020a00d46669691028e10cc70285bb0e7e098c1b091931fa910ce6ff87531b2a02dc6fd96432cf5051e6ff81551c0602dc6fd83cd1bce13847008433028e38143a98d9502de1c520a3c3cd1bce10cc0a381492d2202dc6fd8069282a041439f80c11e9656e2219cdff2d22093c6f48121023e0f346f39415020a00d466684331b2a0f746f581bf0ea638142dd873f04c60d847dd4753816e3d446fd4433816e37ec1e68de709c238046ff81551c065a44a0a8105006a1d4c2198973837e1c523a9c003211601ea219c0691f761d1c7f883610fae002413185a310610556b488df720e602dc6fd8105079a379c0aa90850ea61f5c3a68f5f1bde0734272824f1bd2047c0349415006a3f54b5480131be210cc17285a30e7e098c702837b22c61aec3728972a0e7055405b8dfb020a0f346f390850ea61f5c7af8def039a1394a0a826b1be610acad980131fa905567af8def079a379c0e680b71bf61394a0a83612c8637cc6fa95b304de099c6ca8ded008601f43978155200e1f5c2d1928e9ebf5a447af473f849e37a401b808d011e37c439f8dfc9ebf0f346f381cd016e37ec27294151e3f16ac129473f894a17c40cd847684a74404ac98432849f37dc1278df304a637bc1e68de706c61cfa127cf1f1c0a094c6f783cd1bce071404580b71bf650540828029005e005417196911ebe037cb5681011b2a37ac6ff816f091e093c7dd4f5f9e3e38141e68de7038a022c05b8dfb00d2505424584a509561d1c6fe8e030fae0fdc272842a9cb317c423b473fab66396439f4f1fad2202dc6fd849d04a637bc2d883cd1bce07140458069282a1d143a38fa30fae3c7c7af8df32d6248ec6ca8019000e10cc0a48fb69ebf0f346f382531bde37d405b8dfb093a0714a0a808b00d21d147d185b104e248f46f64f1f816e37ec24e83cd1bce0714a0a808b04a637bc2d8885684a75a4472c83cd1bce071404580b71bf650541298e051bea09bcb34425381160f346f381c5282a01a41298e5901823d2c05b8dfb020a00d4174826306c256e272cc0b72d6d1cfe05b8dfb079a379c04581c5020a50547ea84e11c021394701806921d21c562b28dea84a702dc6fd96772d22168c1e68de7038a022c05b8dfb282a37d413787151b2902e61df862c816f0f346f3806904a6333405c80b71bde39646f481c5282a022cb48873f0eba59e272cc11f02424fc239ed0cb0e79102e6ff84911c05094e2458dff091a37f42058def016f02dc1e6824f1bcd02e66ff83cd1bce464c05c41518cc642d205cc03702a2113405c8e0309e60f341298d9523323fec26d8de7020a1e06b6a814e84a700dc0a8844d088e136c1e68de7282a04141ee90731bd606fc72c814f1c0a1d4c78f87eb1fc237ca05ccffb006e054422383cd1bce14dc0e68491017236541ee84530ad902e601b8151089a136c1e68de7282a041405c814f1ebe1f4205cc03702a2111c05b8361079a379c8cc844f1bf2011405c8155a82a3c4c6f8808d200d054605b8361079a379c01a80dd04c602e61278dee816f02dc2538e03079a379c24581cd1bfe3feca0a84a11bfa023c03487470fd612a4702865d096502de6ff8037016e111c2d18445079a379ca0a8ffb0f02380c2798e01017236548ca8151233237cc3a88f4b02aa3e8c3958def00f6001c12940b987ba02e40b88deaa32b00dc05b84450f02380c27983cd02a23d2c8cc872b0bd91e067fd8037016e111c2d184450986136c1e68de7282a041466681cd09223f54045926b1bd237bc08f93f0816f0f348dd8f4b0e564c6c6ca80b71bde05546f985ed2332113c8778df88bdb56cc7fb440b879a00d466684930922381470191950bda0ce4b40840b024505560178015199a0554170901f2cfe1e046ff40b7a63636548dd8f4b0e561d447d19415245648846f980b702a94c6e8dd87530fd637fc7f08df302aa3c7cb4c5221a82a488403e522ba1da4886003824aa37746ec6fb4151879a379c08284db09e646640a851bb879a379ca0a8105006e00a40e5921d029a136c22685a320e636548cc816f21f237ac6fc8dff0a4e01147fd8155230637cc6f786630b7a401c8d5825d1241460e8658856a0e70f7422991831bd505561e68de700d25054082803720e60b8416f8def1bee37c40e5808d02aa5a447e65073879a379ca0a8105005200bc00a80df2d5a03840808d951bd605bc0df814d1f76)) (q (ReplayFast.packedGroup 6 0x10ba105c0b7002a057c1ee8d951be607a46f781fb09b6001407080c5018602dc66683610d82084470184fd0b6601f46f6804505ca082c8bb8df884230b341ee8d95000a126c10081c31bd6465cb4b922b001243443bf4201800a038478f41e9800a0f7405b8df5207e040a002c00503d2464c6f341e983d207ee05b801502c107a66fb800503f637ec0e581cf0e8900166ff8253042200146f782cd07ba3654ad980b7002a07a46fc80450866401c39280111f6a092c1b083711bed07a61008df1012a094c0fd8dfb00ea08440028def059a0f746ca95b300ce00541fe81e91f9a023c6fe84a101be0b9c70282890b46432a144c0051bde16a41f741e9840237c404a8dff03f637ec03a8211002a11340f4844701be11146fb82e7105d07a622681fb1bf612846fe808f03d211242d1840b1bed07a626d8df7042200146f782cd2b660f746ca806704a607ec6fd84a11bfa023c3a38809094e380c25481e91c0908066ff825303f637ec10880051bde0b341ee8d952b66019c0468201254646f47e685a30f0a1ca42198df907fa113488992351bfa38142ef8288889b0f746ca8211000a37bc6ff8729086637e40fd8dfb089e13e2219c0452d2d102e1298211000a37bc16695b3016e005442b836106e30d8cb5d42e5816e00540af83711be9094e10880051bde0b34ad983dd1b2a094c1728403886637da172c40b03f637ec2798dff07ba365405e81fb1bf608440028def091a37f424c959884a707ec6fd80b7002a0584281840a83f737fc10880051bde0b341ee8d952b66123cad3416780ce202c7e690070e821c947ec80071fee0524125400584220bac1ee8d95000a0ba47028dff02ce59ec6fd416782ce001410882e51be20b24ad983dd1b2a094c12d8ded222607ea0b3c00505d238141088dff0cc2124c1728df1011a37dc16480cf00e656cc1ee8d95016e00541298ded040e1e6c6fd84031c06054c2d1843d04c2059c6f381cb2d95100e1ee8d9500ce02dc0e796d1101600f43f0873e84a7010c14f81ff202601f20fdc20704220f746ca800505ca37c41748e05059203740678073016e37f42ef825321de37e4031803b07fa100c6fd85fd0b4e096c61c40059bfe01cc10882eb07ba365400a88b701be11342838dfb0f3638140fd84ab094a098c7018dfd06c24a64b5284e51e9a55a400287d70e5e5a5a226c3dd1b2a084405b80150ea637ec2de84a70942110c7028e031bfa09740b3870f08991d4e2d1848b07ba3654108879b1c0a12946fe900f1f961f94819470f839a379a108c2111be510feb5e8dea84231ecc10888b7002a16a42d58e051bf60f2e171906284bf010c7d2421184220f746ca80731bde01d46fd96911bee0b64b3b870e84231d4c70283dd1b2a00543e882111bde171416d8763203637c4b4887751bee1dec3da83cb1bce072c1b1967f230508463e887531c0a22dc00a901f042237ec6ff8ffb106a4362108c48b016e10fc6ff8845007a083412f8210908b0f746ca8dff0cba3fecb3647d18fa21eca41ac3dd1b2a010c24580b7002a43d403e8dfd0e4a128c3e68e0308625a34b52969a8fa31d4c70283dd1b2a005416d8763203637c4b4887751bee1dec7da87b50e4a1f446fd849d0e1d1f461ee8d951fee01f402283cb1bf246641fe844f088d1d8e16d83dd1b2a122cb48870f1bf6129c2508dff1c0637f494c941e8ea722dc1ee8d95002a0b8c6ff80df1ff6122c25484a5095637ec6fe8e03201e023c7e590f5008637b413296c71bdd1d16b5c8de68e7f00ec20284b11bf91c561688fcc87bb5a4c1ee8dfe8be70b3424785ab20661f947e58fd921250f761ee8deb0cc63f846fb95a10fd117b625282e32d5916ee247906483f738142558e0303f601b47fd848b040e083c6f68df1053e4a6496845079be612846fe84a71c0612a470292992b8e1136033808f05a2122cb614153ac8617cc70084a700e6019c00a8ccd1be616ec22685032ce6379c8cc85ed0e4a1ca43a487150a0e37a4049815301bd1c567fd82e505d237dc6f88e050396023481745bb87fa37e402284050b7637f22f9d33b09e637e4acc80451bfa590c6f985bb8cc641ba16bc16f2d49054e2dd8511016e00546f98df502a646641b9815e82a7099c6f6872d0f3202dc6fb81531bce0dcc81f82d7038237aa0a9c7251bee099c6f6872d0f321d240658ccd03960b5c1b0837506de054c26d84e12d0d0b5e07080c905ae098c78996bf1be2465c98b8dea8b775acc2d9c0430a83038403e44f9859a56cc05b80150e523f647fb922b23320d840af4499859a56cc2d1941f0b6637f2219cde70396405a1e6c16102be13c427c9218879702dc00a816102be140c1b090091c050b5e0338f130ca237c46f6808d05aa010c7db4253802a01ccab58df10e5a1e6439287d900ce22dc06f901f05d237cc7028df72b66197c24c90ff2c820f0c16b424f838646e20f4c6e50a8105569498dee828f1db4b6040b7816e37ecb3b969103d2051c6f780b71bf60f346f3941502aa37ac0df8f1e82ab02dc6fd81471bde00bc014824f1c0a0554701952f1be60f746ca85ab263d093e05b8dfb028e37bc2d8969103d20f346f3941504a606fc9a18dea83d35a4405b8dfb079a379c2708e0102aa380c4b98df7016e37ec1e68de709b6051c6f7836303d2381439f85ab282a) (q (ReplayFast.packedGroup 6 0x1e26cac1752add333627a8dac98fb1a3419c833723e249fa637c701271131560809574987b1adc2a8864b0ddd305620d95be975f1bfc1f483e72a5e1bc24c7c407088925d60118035026d25ce064940e90af00d401c913d08452156099813125f92116ae48488906b1c2c903482f8c2e52ea3efc6b70de51f66b4b848f24f91f460da805903651ed687895688f67023c8f1479b822e4eaa3c2c11303391dfe08981d103391dee20384488ecb1c1c8a747638d2e489434847618a92063a3a9c6032515163e2c7824c8e2f59ac24e87168ea3181414983ab05891d1630491588e7f31d49d68c6e8e2b18cc37845998b324f1c89691f128e91c3e9f38f7d274d18e631891108c6f18dc84b45ef876a48941ae45278bde149c34c86fd0de117f621e825d0b8911062c484410b81149e29385ef8d36263c34e8c7d0d422f1434f8c55131a1a6412e91c3185a10f428e94890b8e4f24a88803a8b670eac16043c98c220f222a0c3b5046656f2293c69f0d3a150490d86390a4d150634f869d0a4e1a642e985b30a82154c98845b3a49a25d22a0c64b0c9a174c45b869f0d32037c2d985410a9a313460a86950afe511412e85df8d22577c08e81608b671a845d78ba3087a1474af445418dfa448c2a08c4d274630522a0c6fd23422a92293cc4f2a4a3092283c12d14f913fe04b807305d24f6227cc097094646ba24cc6d70dbe0f9a232ce731c8a05ac6eb444d8cba197c770443f8e160e9c13683e68867549c2198e1902f236ba219c17302da367a217c70b08170ecc8a14403970e17445c743dda4ea36e2153c2a7208a0d0a1e4c6972a690dd61b484df1f010dc60f081df093e53421b7cf85077e214457987c30c264fb41e942e588de10dc20742d78af22c6a144c3232b12212478b42538c0a0a4c2fd424d88e642ba108c6d70901083e30890dc84171a3434283788403183c11b929683f712440e7880a83d304e4936416781e21c520aac3b307d5054e02990bc829b183446f4147892203a40c487650ec21f7c39b84650012027205cc0f3217102de1d7957c807b469c8d48c3d188d005602e8da4801f193c32b84a50bf500160078def2c860f7400280b6801f37d40078dff07ba365405f80152a9637b200ac00f059a09c46f94005801e00140809300801f07a400280e1018a0f746ca800f2cee37ec01e91970a4e124400a8e031bde13cc201403d87ba00f405bc103000900f600780bd03d2379c00280e107ba36540808dff1bd600540b78def252637da00ad6771bf60f746ca84910926380c70285bd02a500461979586801f07a46f3800501c20f746ca8df70396003c6f981011bd605bc0aa8fc5001f001407083dd1b2a019c0f48de71bee072c0078fcd1fb2202c39280111bde0d8c915401182ce07a46f38df703960f746ca8067000a0384007880b0e4a00446fc8015007a010c6f68207000a032406280c307ba365405b82630b4600ec6d283fd1bfa21546fd401583d2379c6fb81cb07ba3654033800501c2003c4058725041500461ee8d95008a0052007c1671bee07a46f38005018a02dc046808f000600446f88dfd001e37b410495791bf200543928fb507da59f46f74015800a03841ee8d95016e0054219807b232e10fa007c2eb07ba086c13e80051bee059c0a38deb232e0f746ca808d1be2004c00182eb03d2379c0708f130b46003c0b9866300fa1c9439687cd0fb21e6440e917f05f6176470291ab0c5a4ec4490400f8b460f746ca8013001e07a46f381cb000a03847fa814d0e4a1cb43e687d90f3245fc702865f017245b20a3c3dd1b2a07a46f381cb000a038405b801502de0f447fa81470e55059e6fb81671bde07ec1008df9016e02346f8820f011e37f400280c52af237b4007800306c207a46f381cb01c2032c1ee8d952c86040c0a6919904161c943a4921d09b643e46fd90850aca380a105c3dd1b2a1504002414d829a3e9c7fa420183f6003c001836103d2379c0e5800501c20f746ca82011be604046f5816f237e01ea100c1fb001e0d840f48de7039600141ee8d950402465c6f5816f029a0f243a84201800a03840a883dd086636520fdc1e91bce072c00280e107ba3654033880b0e4a37fc0fd84331bf107ee0f48de703960f746ca800501c2031406180b7199a37d41b7837503f637b4021900683f7081c8bb416783d2379c6fb81cb000a03841ee8d9525260d840f48de71bee072c00280e101960f746ca919902de37ac8cb81011be607ec1008df921f237ec0b380030022430c8764201808a10cc803872500223ed412541fb83d2091492941e9800a03841ee8d9500ce02dc00a81fb09b607a40808deb04021f34126820b2d7a05ec16b8e011bde13dc6fb8dfb03820b64993420b849a08047da800503d207ec07083dd1b2a333410583610d8208446f7830d204637c419a825305b638142f7869121e613fc6fd4253842237bc1058361000a07a40fd86c101c20f746ca90c51bda09c4998424d9bfe07ec24784912d7237ea108d68b0417005405b815e840307a43d98725000a07a40808deb1bfe07ec26d80e107ba3654b5a8e0109ee13d46fd8e03091e070c833820083d307ec1058dfb0a06380c27b83dd1b2a37cc0f48def000a038427c87e51bfe1244256420b9be607a46f782cd03f6136c10587250f9a3ed42d5824d0032) (ReplayFast.packedGroup 6 0x15cc0ea856a9c4341cc2fd413da61e04f42cf4dcf8cba197c6e7478182e61e023f4cf130bed1f561d58293208114ae0cd84c70245093e04a933c816b3914724824f016a1f5403b84511c7e14ac07a87e91c4207f497547e99c7222dc03b92eb0b2a1fa472582e30952435a710c24f1c92391405a87d50a5603d471c88b708a238fc2298e4700ee386426f92eb0b2a1fa472582e309525ab40e88e3d1c420d8cb6283ec8fd31974acb452b8faa124425687e50f963f643f084511c7e01ac2958e39059a198cab9829d1c4a388472180890fd20012721c06b03f638f2712c08b202114ae248806b1c4a390c71081c90a55390e71280fd00ea12440e88fa31c6e09cc80d8e2d09425b347214fa380d60b4c811880b06c207348728e189c4b0234044808b1c6e001471082b30fd3014491347d59b3e03bc248806b095a1f843ea9239000614ae295880a8fab073c71e40b59c8a124472080b51b3e03bc3ea8e39059a569a3eac0ef092212b403587e50fc61f847e587db20b6136c2728e19269a00bc08c8e210116072440582c905b6435c72584a529f2390a05ace411c8a12443f487d51f963e8c3f284ad016a03d471c8e4104e638b40fe968e8fd312443f4424f8a56093a3f4c7e91c7e16ac2dd47e988aa391c26e905a8a570b6471e424f9c8a39242488e2501e612b43f087ff0fd2201c3f28fcb038601ac127880b1c8614ac72585a90cba4dc4316452b811638840468e370026392471281c31c8a1244675852b2d423902295c5f11eba14ac29e84db2b320e6c3c1424f891a03cc12790209eb30b340768f5924f144061d3839c9e373c5478d93a6a1ff12fc28545078a0e2752879c4c7026d3c3e24996c29dbf3c3c32f8edea1e3328c65485cd193543be8be839e966b2cbc59a85cd165143a6378952f0de53fbe20a8feea1cf02341658fcc8c2b374430a50dd8dfe055286cc70721a319bc24280fb2171432e1499560a18b0e1488550c3a02a46d285ec6890d1a170a85cc48525c6120285ac5470fbd37ce6f983d4a1570c3c36c89a08ce719cc92e50978c8643aa846c56b0ae614dc8465093861e2682846c1dd2b5542162a7966e9b2f05c46cb50798db2563a839c64721d541be03a845f124d08d6115823500753ab60ee94b29d334ee45b14e979d323a5c32f8eac9d33198c32e8e98a0cf184c175866aa0cb09bc1c042d585b20b5475a5063892648e25dcc6a10d362ee27b9d4531ee52dfe0de8b7e9b2b06f46ca43ed85b20fb20f8c3b303e1416630391daa08b183489b438b8b220e2a81fc495250529ee33f8a7a9ebf18447af5027891e426238ac6fb0e29110635e84408bdb025c2f650178c121202809c0e32b45403e01f95b09ff71af48e14ff5894a4d6a2f4c6090bd13c360b6956c80671b8c78640278066009a593c6c5164d30f637e8c3c8eff067c3bf4ff18c0242aa7f0c5ff2b75381e0448e069fab1b04978431180de0c427e2c3b726f13eee19d9466941f0cbc507407f82f601fa7d3c02120b1009e00f8026977f1a5ca134b278d362c9a59cc6c1177d286650c8b389f4b0e9ca2147798df652322adc55b0ef13e0e30790269e9b181c9f24ea3a56636ea5c9c3a728a92e467518280971f12848898f4509de4fc4a2c4b8780be3e0a5bfc0e503c92dd60e295a896d30b9c2f8910c96bf1a1c98e4b51839e1b948e64b458c0e18ec21d93e494f71a14346877a93f3183420d848091ff069c24248fb87122eba447c69523b91fde230907908bd13b60929166851729ec5af828b111e54145c8428b911e2e44145853703ea27e45a888fb0d321ad435786b30d622d145c9939b16d22e1c9a5814910be3dd43d787f70cf20d942d584ec91f70a2c2b2888f22e62e42447cf4d1f4a2e3a201c4ab0ca90a2e5af888f0e062e447a6828b14f60e1c5bf93a308050e1e2c8838685173e9c44786d711f623fc20e841514f62dd486e8c0b08d600eca4f899122360a2c17f91f29f4f4a2453d4f5f88364da2578c25d276d223e7a68b8f1f4e223c288869314f648b4a16861107162dfa447c88f16a2583c53d488f93f23d7c5c98f4d171e223c5788b911ef21ad43588b45170e1864a8b4af1971e1a6c20185d316fe080457882f30a323f927d3cb911f4b2d7c20185d327462dfa7c0c69524f53dfe09592389ebf3d349d987df08062e423fdc4eb03021d643fd4f4d8c123d3438388fb11fe3f043348fe71ebe2dd42b8810101be1294298852d0d02432495786e09efb0ba41404f5f9e9a29ec0f6937e9e9b1c1c30486691ebe2e4429b86131e9a14447be854716e93df63918b929e9b182438388fb11fe3d327afc7070d26535c53d4f5181f6277a7a6ce730ae51e5e07887969d4f3c4c1ce4dd19ba2327c30f8ca49ba3185c30c8c9c8c2b328c6548615194d2c265848dd09cf33a9c73c816f1bb93be677c815e8ab315640c74f1f8a3228c22fdc5fb0bea0b9c32b4ee18e16455250cc5190a262862739d5e30cdd381603084229c070e1409c4e018a1a04448594dff848a575a6fec14906d537ee1228f609bf30a6410c4df78d6a58ca6face8f1cbe05bc6df4df39efe0d9a6f8c60324592ebe5d791c8849b0934345914a8e2f01b438b4def8416170a6f6d049211937ae27a944a8f2f1e5c4264de98ba6312a6f3d49f0911375e24790e69b7306fc0f2407982de)))) (q (q (ReplayFast.packedGroup 6 0x1bc22e483980e601bc6f08dc88e9b211c4288f190f860f6417593ee8e1b0ee416044e78e0e2682232c5d3129d0fe6345868700ea01cc2e34279877202b4097c611058d02d637e94a2805b02d40168029003a21d470e832f075204dca0088868253144c88f40b5805a09e4495887d016a04a4097812500e601c423285110a3a2264442869f254a12e442887c307f214dc273874d0e1a553c72f470d80f61cac3b6886700ea01c438680bd09360794737886b07a91d3607580ed1fc91c3603d872b0e521db48db83d50b63070c0f244e780ea01c40378daf09ca37521fcc511254a21443e188470fe61a7c433807300de139c27485b107aa0f4c0df80f103ca1dac3b387290e9a01ec41c8dbf113a2c6c1fc870c8b63219c039807100de01940e5886b06ee36fcaa788790aca0eec7478ec301d6123c7d7446580ea01c444c8465110a4a5495e888d11d216c2435c07300e20d8c1bb88788b6301d4039955f1ddd1196038806f0d3e144c73a8dd908ca06fc07592b688cb01cc038806f1fca0bac7d440b5867e00b413c8029003a02d423285b1110a04ec2898e468b6324ac016889888cb09e401680b5069f01d40389295067e01d40398029003a04ec7208e2f257a16ac44640b5867e01cc014801d027621c44438e2f016a159492f402d84f224ac03a807100de00a400e802d027610cc93685650a3a0d3c482896f025a108e70c8e4109ca39221a7c07100de0074014813b086649b42b2807308460d3c09680b51c5d0d3e0388073069d108e038806f003a00a409d84650866147428880750d423c5442488470f421fcca6388f1097205242748e6f1b5e386424d8f7e869f0ddc473402d869e108c038806f07ba09e4039802d1bb616c41bb851d0a22453c2a386c912be211c48a861d897205248f545b1884601bc0388029003a49c409b926f10fa2c24039807106ee0f5c1df82d312290f5e4c682d3865e5002016c34f005200742119271026e01c403785370c3a24bc9bf83d7161200b4169912713190b4e038806f084621f430e853726fe0f5c5848ea1125e3a941df886b05a6247a016c07100de0f74288914f0d9221243f79271024a035c06a802d005212dc26484d9082216c47b286548b631a2c3438e9f00e201cc0378df500ea172c73c86e50b6226a2497c4230a6e1bf42b8461d884601c403783dd0a3a09e21a7c42324e23d241a7892b0052007409b9403130d0b4e74f848f00e201cc0378df500ca139429d8daf1caa03ac25687e30fc21f6c405903f0c3a0b4c7388e791fea39a2211c0d3018a283c0fc4279925609e421148d386c6466a211c93700e201bc014801d110204dc1ee85252846252a13cc2791256256c43e80d3018a22040fc81dd0a320f5c4868f151266214447687c30d2e0edc21188d325961d144ab442388224a221ebc07300e20dda13cc92f125609e41eb807100e62d7c4ad8075005a007444084230a3224ec775492f925609e41eb888100e201cc5af807500de24bc219893b8aca4592497c0d3018a24ac13c83d703f200a400e81ab027608ec85f43d7926e5534038807316be01bc014888107ba0f5ca4f8bbf0a490f5e038806f1ba509e6038806f125e253c49d827907ba220213cc92b12b6243443e81dd00e201bc44084330d4201cc014801d0276146413c86c91cea3b14428836307ad09e6039806f05d608ec13c493b927624ac06980c503f21594292919f129524ee49b81251256256c48686a110fa144436488490fde01c403784d9129612e44a29551110225741df8b08926f01c4037926d110124ce35086c910921e84039806f06460d0c6438fe4925f1644486807300e200b400e84231d7a39b41b18ee4925749a4495492d80ea01cc30986190c2e25449dd8952925720ac43e892b1ec601d4039890d12ba253c1df8e8b125924ae7b1807500e624ac486895d12ae0efc38086cd0d6224b6630895092573d8c32d89270b9a2542493c0d701aa01d403986b121c123a603a806f155521f6493887d128223a449b9259126624ac49685cf125d24b69b9892691d321f44a0892711d224aea85893a91d31744499887d12821adc03a80730ba6492c49748ab8ea61a2c8a0487d91d221f4769893b0d361b244238f19125623a443e8ed3127622ac29b892d0ba224cc43e865b0dc6035c06a807500e65504aad908e92574e5c49586e69da7196c371892701ae035403a80732a1a148c49986570c323c242d58ed29257184caa0893291d314448c146cb8e061b2a43ec9371156464c49d869b20de24ac474851710f923a6837892b232624ec36488490fde249c03a806f10fa12e463f88e9025a465e22d919588221362837c92700de14748375193924e01bc291906ea30701bc837517f80c2526a8b9c293074145b61cd8690a2ab0e9ca298baea29f1a7c3508912a28707847f280ed030544de7a29144a217106c8c350e58c261c3a86fc1491ffd435e34a9439270d41ce01b8029218a41fcade505b8db61b543344ee38cba198c771504181264db2806c6d50ad5210e02583f30b76581c2094013acb6004c4214e098112023c704462dad9e053a24ed00d21be18b2218c49d086118b624982d10cc218b25dcc69f17713f7e24684ad1fbe026a811c60b1f81404698594ee9f471bf4a9c4e4b8d22390e26384c5007538fe30884889c7b) (ReplayFast.packedGroup 6 0x35e06a80d307f20f5c232851100ea01c40378db303fa14744b392a50d3e12e442387f309d2126c06b41fd81a60fe41eb84650a2206043ac8851024f1474952896681af01c403780751b66035443e81e103be565416c8db081ab01d4038806f01aa16ac6d940d590fa03540f0802d00ea01c4014817501ae010c2d58e1b1f86397206bc07d0e4e1dc4069802d00ea01c4014801d0b9e16ac70d813b067e3f0c72e81fd0451035606984650a221a74364884f0e3e01d4038817d030201042d586a91cad034e23283f9005a0f5c06a80d71132034c0958127025a24141c289230d5621bc03a807300e201bc032851d12de12e40a482491cc636ac2138e6501de45ec2be83292aad0926016846507ae0fe406a80d71132034c0968905070a248c28e896f029212e443e812b024e0924355851100ea01c42148e570ff61aa62b28e812c0a3a12214c46507ae0fe42d580d4849321bc03a807300e201bc032817502d207840ef8db31b56091c124851d2aaa25ba06bc3f90a46119206ac5231349034e1fc84650a46034c1fc8465005a01d4039806f0052007444c851d12de03540b7814912460e1409d8da31b3503561fc846501a614744b784b90d5203140ee83d70a2200b406b80d500e200a400e84290fda1fcc274853726fe15c44db86fd137e195c30c89871c3e04ec1a6940288530fe4232851d12de12e448040d387f21194288807500de1474291889912de12e40698923029205f43aa87ef232d034e23280d30aca00b42b483f90a460314014801d070a04ec4c383ad032a4f6caae934081a70fe423285230a3a25bc44c802d00ea01cc014801d01a6248c1c2813b1c4616ac71340d380ea01cc03888ca818b0fe4232851d07f211940628523118d031643888b307ae22fc06980c503f200b403a807300e23c5c4238927241a10a41c288a5119705244654927916621c478b88490fde119425c83f912031444434c07500de465a214c87110fa077c0f084b90d5221a4016807500e601c403780650256049c906817502d20e146d98dab114a10a4213820304923ec2474c23b0b9e2222465ce530b56395a1fcc8b107f21a5c1db8745005a0f5c4a883f90726256c2e8895687f30f5c016895108ca0fe41cb80710a4a1b044a5854323f90fe6476888100520074940890d02760c8ca63812d0f3e1eac1fc8149231e25121fcc6ab00ea01c492d836a87af00b403a807307ae171430983f912b64a0435883930b8e23b4345890d10fa2204465895d116254a44a548cb86461a9c1df93a710ba217ca8b87a10f5e3f6c1b443f980e601d401683d7264a11941fc85231362161ca588397130e0ea4a0088c687f3119429183d7005a232c2ee807300ea171499280d701aa26641fc924b22e21adc1cb964d0ca9232e465883907ae1194288852312de0fe446388e9005a55141cb48e9897222643fa924f12461ab40a484e90a6e449c4c348cb907201cc03a83d7264a1194288806f101e1fbc291889912de12e422d8411233a136410d8125025a2414aa988c69073147423243d787ae1194288807500e61714309883924b2232c95e92ab0a6e1c8c28e895c919701cc03a85c50c2625c457995451d4920e6288887d11961adc9268839129e14744b048cb80e601d42e2861301ae035484786bf0d7a244c78d89709073144441c85d30a3a25b241cc8e9128a257495e854d25550f5e23283d70d6e493492c95451072219e48f88969073144495288470fe61a7c98885370a8e12e4274814912290f5e03980750b8a184c232851110fa4a944238f190d3e55141fc83d71e361b9c29b8915224e22921ebc02d0d8a0e5c1d483d711951d3622d84b923291196433807500de1d3441c86b7249a240422f846512ad247e2e9888892031d34433883924ee24aa41cc07500de249c41c845f12b520e6016892701aa01d403985c501ae423c35f83970d7a195448089bb112e25b428b883892031af448089198a26146444249019072174c4ce886b84764c8a41cc07500de117c474474d8e9a20e2433c74d00ea01bc433925908be2542433c74d10d6219c3a68de512b622044a8851911d301cc03a85c50c2621f478d9545121921ae82988399bca25423a6c74d24ee20e4433cde512b920e63a688390e023de435a86b310fa01d403980711bca22044868945077e052473085ab1cf520e63a6927710d6168c43e80d701aa195c4338889133a26549408919077e430c41c8e7e90cf1d34433838d0059219e474874d24ee00b41c980d50b46035c32b887d00ea17344dd8901123e1a8c19183bf1be616a443348e98e9a49dc06a85a301ae195c03a807300e201bc496883911d23a1c0bd85ab1b5524b62e68896907305c40b788388e9b1d34495cde512b5221e038806f1c2636a40b68d9890d701d4037886b110d23a603a807300e2399c2d58e82910f1d34016887d12b6220493b839325022574476890d077e221c4ab8701153a181c4b489450436437a443c95d0b46035c06a807500e6196c49686571d96219e2d58efe8e9b173c3a685d1110d1d366f2869d0e9a2124364851911011d362e787a10e9a219c440894f0c0e1684795821b11da04b41a4474d8e9a3794440474d8d3a21f428c86c90e0e379494d894b275215cc29b854703ba1d344ae488780ea01bc4ab899510d7106c22e486780ea)) (q (ReplayFast.packedGroup 6 0x109a032c3f9005a0c2c039806f003a00ac34b8695048601941ef827e80cb0fe4016812901a60ecc0dc847b0d2a0c64039807100de4edc032807500f20ca4433889880f3338c69183632c2d01d600e869707f200b4185802b0d2a090c1e7807300de347465a8d2f008601e2032c07500e601c403780651a1a33f46708d0b195e341c047849501d601040ba81c11f6e0b6468041298252035e44080d312b6108c01681f500e201bc014801d24e20f74092813b0a22149419584db1d3e243478a8849109e252c3f7871f0a8607f406b40d3805a00a400e83d701a60e3c1c1834f11310e0e01680d307060fe418c8897075e08ec48f43af805a034c1c783af0052007409b835e87070f5c014801d01a600b41c7834f826e00b4038806f22a610cc93885650705034e069888107f200b443a83d7241a15f41a783e107be2ff2069c3f9005a0074014813507ae01c4037920d0afa10cc25d83df01a515f628e88b087af1aa4039801d005215f409a83d700de17a413f43d78d52231c2be871b2a9a00b403983f9063201d4a5883d68e37221434f871a8d53231c2be802d0712453c354871b90f2246443a8323241a3e42354c8c7005a0e242be88a511660a2445045e987f200b4185801d005609c4121926124e21a54864457d805a0e3c2be832f22a515f6014801d026d12ee016807100de10cc1ef87b8884f090c13f423f847e183c9c843f9884e0fe2232c6031dc10fe623283f9005a15f4a35838911ce1a8425d88470fe6379443a802d0e161a84288851d11e212e40a488a12a1213a22bec57d005a51ac1c48029003a04ec01688a5122a16960fa925e8afb0fe4232807300de37942888f8e897701d40378aab0d91119625d8465133112ee9b983f888cb0fe4213802d00ea01cc0378029003a00ac2c8845b04fa430409d88c703ea2642213c02d00e601bc1c782808657553419543f992b60fe4211c02d07120e3c440890d11da0a244a2894b284622c21fcc02d11621c2c1d98fb887af226444b85d111190e0e03a8071254d0cae016807300e20e0c5af8bbe865305bc0b48cac83fb051473b81c302f9035e016807100de00a400e81fd1c92035c6ed41fd893607f2124c14906464fca06bc1f5026d03564a2807500e201bc014801d027623b449b8433025a159421140d39c26365c44340c5a596539c788402d805a119428883d707f2031406986c501aa223434e86c91092208c06b8397066a495444d85cf11120eb4a388f3d1121050e10d932281af050c09280d6828703540a1888501a6119428883d7111a1a7436488490fde0fe403a806f0e99050e41c83f881af03141d683d701aa2234069832f11d20d7206ac0c507f2119428e80d703ba03544af94b50052007409d925e81ab034c25c84650a220f5c1fc851d065221243f780d501ae05a4434412980ea01bc22d40d781aa09240a1814901a61a7c01684650a220f5c43e83f90a3a0ca442887c3109e1c7c42487ef108e035c25c8129025a12ec213857d04060fb43bb832b0b4a20f22bec3d707f2119428e887d0a22034c7ee8328897721f4232851101a6035c1eb83f90a3a0ca442388490fde213c38f88510f86092406a8149025204b4479802d01a61b141cb8b3f018904a634f812903050926232851107ae034c1fc851d065221243d080c5049223c4096834512be092e1909402825304a425c82d904061364125901d07b110a67da872521d9109e4b3838524a10ca636492a50d3a259a124c0d701aa034c2328511005a21f41c288d31225077e247842a81af119406a83f90a3a034c1eb807500e601bc0ef81dd02de370c06b853709ca4dfc4b385d112d9035e037807301aa077c0b7846502d2366c9378dc7257621f40f080d7049201cc03783d708ca372c2b186e11b8a17a46e680751b8612b43f28fcb065216ec8d98dc0865301cc03a806f0b4e370a124c07300ea01bca8a8dc283bf119406a80d7018a00b4039802903be0924194816b084e3a4c7118fc32a963a32213c0730aca3b4471981a9024e383a194c07300de36dc2b28dca8493119406a80d707f2147406983d70a22073427289670d3a1b2442487ef03fa049409688f1002208ec2e7896083fb14f44018fcb213210ac25d84d883bf01d4039806f1d9a370c748816b1c6206a47068127807e48e206bc07500e601bc06b848f0922370c767816f0aca3a4206bc07500e601bc6e38ecd02de126c74985651da1035603a807300e2035473180d7091e399206bc07300e201bc06a8dab005a21f409381e1005205d470a8fc31cb6010c03e872f0fd6034c06b8e650ba212ca093c0d308ca144406b869d0d92213c38f807300e201bc06a8dab00ea077c73140d780e601c403780d51b5601d473184650a22035c093884f0e3e077e732817d091e010491c40d787ae01cc038806f01aa36ac03a8e6310fa034c1fc84650a2200b4014801d03c2077c0ba8e150a3a3f0c09d89671cb60e14952869f0972010c48e884700fa1eac3f9872506ca13a43ff83bf2a8d035606983f907ae119428880d501ae14744b392a50d3e12e442387f3261a126c274412787ae034c1fc84650a22049a06bc0d501ae07f41eb887d01a60fe423285110a3a259c952869f108e1fcc986931f1fc907f643e80d307f20f5c232851103c2077c39e851d05b20b344b3871b2549) (q (ReplayFast.packedGroup 6 0x348c6868c870ba2348c43e8c6c9b2f151c9884d23990e348c62c8c8b116e31c452185171e2e21243f78d9717020cb41db90c520e60e1409f8125098a12e426c8d99882211bca6e85329b2f326478b884910461fbc28b84b92b1204b419084d9075a3cf42088f651921348e2e88b3f18d93436638887d8dfa21f2643c25d0d7e321a683cb3f18e9321e19a83ad19074a74a25838098fb1afc196838518df09741bc464b8c9a192c06f4a9d870a2a72630cf8510a21f0c5798bbf8cbe0f4a5d7c38915f52a767a482390a820ea434b8335116e1afc12e837d1f4e04fc4898407296102de19680b7153a04441be4b9384ba520254ec88d2af5256e1d5953c89a309e4107928900c64612232c4bb09a211942e98aad12b6508c614438f871e38741978f5b045a08e434b8b8710aa1aa2232ca9d08ca174c1c38aac970f1e6c9e144c189822432354c32f074e3d6c1c78239073e38742d2c113026d134655384bb0c8e16942688f848b4b21243d08ba50d521694a028b5a953b0cbc1c788f892a71c2c6f845a58b4a308a354caa7184607d4268942324be1494ac589528afb1c2c41c44bb89764d9c55344bb953a191c2be86a90ba612ec5af8f850a26508c60e4b5f908e3c641d6934b0a6e4f8254ec6470afa2a745f04b098c262aae10d870e953b0efc6198c232846305c2898f1b10b2185c29b95d11861283e3189160937f150c87f49b783ba26da4ddc3b921a926de29b937e93630c2c4d4c70b03ea05522bec57d1749191e3108c371bd23122322c6450c8e037a4d2c6452466128487545cb8b9643aa18ec31d0cd92676ad686f0933300ac1bb499585fe0c3406f498d81920ba4042827c930f03bc87a497183a605924b7c0cb01b607e2180c18d060115762ae80de92db2d8c4f7851716ad0926356824892cf26447938278858b0ee4162427b84fe259c13d49698b7a09f24b3c0ff010925861718f7c92bf25d41ae495dac72239e18b88e692b73a642e98c1d17520a245114957955e144c55140d78a8e035a4a9cc17174a28740a4838f1ce92546304824fa752248c2b940d58df6035200ec01d049d253e00e9040929700747254945803a390a4a0c01d22a924ee00e9010926f007486b4933803a2e1a497c01d21d108d600e8234925b00745c9492b803a43ba493c01d175d248e00e8e72923f0074815491d803a37b248cc01d18f917be00e85ee89f3007427c4857803a215a3cdc01d0f35245600e91229227007497e490d803a53fa42ac01d10a91d8e00e87628c6f007431b4015803a0052482c01d22ed240600e957891f70074afb48f3803a44b2478c01d2be923b600e938691d30074aff48e7803a40b2469c01d2b69232e00e9468918f00748ad48bf803a57ca180c01d060122ce00e912091630074a974599803a1662452c01d28a1228600e8fc4913700746d24899803a480244bc01d2449224600e8f1c911b0074a794889803a45f2443c01d28a9221600e913c90cf007480d4803803a46c2181c01d06051ffe00e90fc8ecb007488d4739803a41fa184c01d06111c5600e8f4081bf007406f403b803a00ea310c8851006219c31087150e7229cc34986fb154612e4304953129be2984554857720d22a9443e8a828e731abc28f8f868e2b1abc34987ff0e2a14447c34715875a4a7c3b2838a8c43219c31086fb154a03562a3856b1eda4f3406a462190ce188444283ad101a221c1d687450e7219f438a8386910f00742a3956322492216433888187521a5c3a24621954e219c3108c2290fb151c9e648798c224142438c6931071219e4388867154a151c9d948758b1a4ef2438c8670d261be441c87fe869f151c1a7486fa8960dea433d0b71006219c9b348698a8e4502433c8030dfa0eb441c86830cfa20eca208525003a320a41cd5311be20e1a401caa70fff308ca94868f28051fee9ff8ba08c43151c31087ed8a4a4ea22e5cf450b95188600e91cb0a8e188233dc4b90d5a19ea311c6bb0c451ee630996288ee31eb441f474d815e00947a147398c121bec056820f061e4f448e08fd28e3718449da46d3861609e2354c5d31851188e00e88fa8bd3017482f42c58c2202b4162457d9752174c5d544bb97ce174c5f444338c1631ba213c5371f41108e1d5917287f3028c24243e18526502412943db975a22ec58943d78d1e48521d7d45701f60c7a1c1cf4527410d5e00e8e432b0200ea1a7d34127b617ac99f432b803a4122143c547234507fe321911083fb151c8ba413f803a188a094c01d045a53cc2c68e4a81af472433e8687074e14b499c905081ab149435c813f1b6a47f2069c01d267e449c1488e4280f31834244407583a2067c0fc4073835204e2038c049054607fc04d8739050d01be00e813326c901963838668805b04440b0402ba826058200ec02d00560e54032801d005647144a240658056148c03240298a4624d200ec029003901960158935005900a6015852300c90076016802b00520074037888100e249c409b91ed12a244e41ab89570b9a253a038c02d03ea22c2037c4db01aa2202032c6d3005700740168029005604ec1c7842f01a500ae037802b00ca04a401680d307660fe40dc847f07b501be015802d07f20c649388899112e247c094841b01ad00ae01683f907be387409480d7083600b41fc83df061601cc037801d0056) (ReplayFast.packedGroup 6 0x51fc30387070cde3f2439c92b500c61b042bf85c10d2a22dc44c8fd321b122e634a858122651bce18483ea8c8f22dc01d88f3083249fa1e0c5372ab1013e45b83c10e0e013c35d90c70c8e04fe35d85530de5013e1e0804f027e1c1c45c8a31064218243098511136e296c68349b7980a1c8c29b93db17e5013e09f83c1064e22e40278ab5136d28a62898a28936f2c9c3838a3106424d44304896d21b2184c28882eb08e62fcc4db8ad2942722c42b5413f8782013c09f8bdf153a1c1c3048a131f1a0c842888b270b9e31f46318a4f0bfa2e3263ec70726a20bac5188613136f3f944db872294270f0419085110c121c1c027813f17be2a742e788b914262fb42fe8f8d169d2f7e1e08327009e2ad44408bde98ab14642898a2a97bf2c9c2e783210c1225b486c851108e6595c6d98b72956b0f0409f8a9d8a3a0c8209fc13f186e22e45f083c114b7296c533c5110641296e7c28981908e3c6434d870714624d4430982eb0dce26047f2413f87821b1409f89cb8a4a0c8209fc04f0b9e30fc34d88b71396296c5ae8385065a0edc839813f184a11bc8484a5b809e0f0419085cf0a22370450f49cb809e580a4b6c7071462182453390d892a30c3c7e843258e0e0c9245cc3c110330e9c9084559897e15623f6c709093219aa2e0c63b0886170231ec7090c7618f418481f101bd1ee6a4f959b08c11ece907822114b51d36304874d21b11ce62ff86310cd1098635f837906f609840ab920a8e430a441604517a8964c6223bc60921b1028e242852d01462512192c6091ea24d42027c3c1009e097445b83250c760cd410b95df02ba247a192ca3107810c8645b870712a1085e3839350816f018ca3b404f87821b1405b804f06422a745a5896d07821c84190804f153a2d5c95288470fe62d94192869b0e0e097410b91ab05d615c40ee8fe4842f1a6c5ab83c10d7e560c31e87b3066a348caef944b1ee60e9436e8216864b097429b87230c2617142538324868314b45ef4321809e1b1450c804f07821c8405b825d06422ac41a086130b8a0c94253896f26fd0d061e087230a6e1b143f6432187821c1c190863b25090c861e08721009e0c9430988b70c7a1d941e087070d8a149419094b30e450c9612e86bf217a170c2e2867f131d0c865138d070bfa3082027ca9d009e0c84289851913e10c8602783c10e420c9c54e825d064a2a041e086bf2b060a2c3838f85109229dc411860906410c961e086bf04ba560c3908a9d064e013c63e838b1709013e192804e864f0c3c81143258782097428b88b729c6144439c88c70e0e18249a891571c7a3152027c4770d360f0463e804f1396370455a404f878211dc63e804e86434a143dc90d8809f3e1442387f310921fbc34d83c10d7e0974ac185a30cb612e41a085fd2b1204b445e85d511720c8419383250b92136440c95df009e1c440a083f309d50d0625c8f8510921a6c4e989cf0af236cc41e834123a131f612e851729c61c1c45b89150a6e1c8c5fbc61314631824032447787821c8423b85131e3d1ce63b2915688ef0f0412e85170e42538ca788707116e1ce448a84770102020c44880df03b6577a39ccabd0d3e2b4c9c58db288ef0f0412e85170e42538c38388b7122a11dc62e8a311b82149c2a48647923e4d4223bc3c1116e538c12e85170eca1afc54e869f254a211c3f987b308ee408c7e0962104fa1b7c838805b294111de45b94e304ba145c3b291570e0e2454a7886bf2b06247c0ed87610702182423b8683264a456499d90fa8a2f18ec21d85c4816f097435f88b707120c64189957f2ca2015405b85172c4e2fdc12140b780aa0e2412e86bf29e202dc1218517866e0de222ec79505f10f0636283c10a2e117401e85cf0ba62b5c28e85d30b9e22dc2048a4b1942146434d8dc1171258741968385076e431486690730e723f548488c7888bb1b1428b83c10ba611743238a230d361b1428c8dc118fa3a6228bc3c10b9e174c6438ad7190e0f046d78b89070a0cb42e985cf18be292c78b88490fde145c45b83b7218a4334839813f024a04cc11684b918f213644a28d989b5f0f042e98c870b9e317c6d78a4a990f0f042e98c87145a14646db4dc383ba40543744db78ba628b463e8b6b1b6e37060968db29b6f486c9e94db38d9236c62e48f911092165433c92b0990f0f042e98c871b622a7453e4db18ba627546d7c5170bfb12e4096869f254a21243f785fd0b9136ae8ff84ab265936a619a939f27ad17f62ca84d8878317f41e08ace9a1b056c1c043c18bfa0f04a118c708bfb17f42e883c11596508c63645fd878217f45539423184517f61e0845d8a3a42dc21e86c1116e0974a788b930bfa52242c39511274a00ec201808105c61174031827c87830f046868ace878317441e08d0d159536960fb8389062e0f921e0c3c12bb21afc7d1825d1b471bf419a93cd0702154ca258161074a00d49224d9b9e6a15ca1e0cbaf0782366a691c3351a460e026cdcd0d1569348ea259240878334341e08abe8f671afc25b868b0d1e52c41c08425028213aa1e1c6bf1a450f0612e86bf1a1a2a7454c8a770972144c34f833f254a483c4248847109e17247c887ef10461fcc38f867706420c9c19284d911722b4c4e78411009e31848a18f6507820f0c56683810c2e17840a087b32619348e1718dee9a1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x537ca7b804f14ce056c5378a8106de29c20adc04f02b6227435087b32819056e5438a8b1522297434d94fc81ab082c06a815b0d8a00f411d86c701aa082c69146c7916e1834adf8421114103560ad820b0d8e31fc06a46c7809e0ed4305962d04660c3c78982c7246e09f234fc69f0d422eca0adc20b009e1b140ad86c708ca341c34a860f046e348c1dc827905d60c2c4c685d118822f9c8288c49271a50aa4c6c20b009e1b14232860f1a460ee468386a10d2a30ec61c8be3131a414461f46c7864e056e0ad820b0d8a1b1c28c8c868d8f299c0adc20b0d8e586c0ad8b5d0b9e2d6c3038c2fa92e29ca363c20b0d8e341c3628205025a321a363c20b009e03541d6838b0e0e223c6188ba5185e15ec363820481ab082c3628aa501aa25b2691caa90ba22ab2683c04f174e17445d44bb18e0e22dc51893510c7e24545cec553123d2e1e37e90b49637486c90b4a5b8d2a2606306883492af1a5430690508417255c105823b130126361df907524c621b24abc20b16361b140278b870afe22dc5528957230e296c21084bf13192e1e5398a831492227258dc57f116e183452d9297156a0eb40c894c09493086cb2349cb8d2a183433c498d8d7a24da4c0d647041524663cf87ab1ec10a1e29282868417013c362820b08c91d3e1df937485af12e416b420b84161b144e545b597622f345ce898125490e3e37e83c8841718841058697071e0eac02786c5116e1194305832f04660c3cb168011058e0a4402c9237170e09f42da91aa8417082c5b28a27009e2eb4268c6a107b70c8c8eb420b931a0e3c02783db0d8a1194187860b062613445068b4b025a082a1edc04f0d8a119418783da8d8f133c58d44d19e36184c383866a87b71344541438f87b622dc1c7804f0d8a220425d463d85a62fca1edc04f0c7a2d943638a27025a0f6c1028bcc87b70f6c363c6c7186e3114a7e8b1287b7013c1ed463d809e1b142328a67009e1b1423285a312322d6c31e874e9233013c7c288490f420e2c5398a8327d229823a7c04f0d360df41918f9112321d3c9d883bf02d2471a31ec3190c7a26a453b463d809e0df4191870906321a6c45b8f91241e05540f5863d22bd263602786c514ce11923a7cf85108e1eac78c88490f42136c191889d068a24649d3934b22763d840e68dbb0e9e48f248cca9928462fca1beca8728462eea105c3232875055e08896a2816f160c52d404f82ae1aec0278695116e02dc2c0860126463fc49e3820b06721a4408e950284171a5448c40b782ae1aec1be8a49009e082c05b86fd0de22674173833522a21676a259502816f013c60a804f02ae082c524837d0dfa1aec98886f1133a0b8c12c898d004202dcb51859c990f4c0c5114c7d81960c7a614d0ab1f05082e37e813f0d7622dc863820a97bf0b8c1404a5b8832461a524c157009e1aec12e837d14924e8c34e4a49809e15fc8c34a359eee04da34ec57f24960ff4a19459d8b3a168434686d70d760e0412c899c86fb42dc0ab420b923e26820adcb610ba22d720abc04f04163fc40ad815706fa106c52d437d9852082a0abc04f04163fc4991823b02ae056c20d8b608417082c027815b06fa0e14196823b2b0a305452d437d82b6082c2e8837d14f22cfc5b9415b82b6013c51a869d2646086c5248b2717bd29260278a490d3b28d434e85d102b6013c1be8c55164e04b42e4821b182a309459f8aa8946b1a7451a8c29009e3fc4991823d0c024f1c20d85d1116e30945548473128a4852614c04f149316047f8815b0d7e097492583fd2746532a51ac69d0ba20df4527869d06fa013c8d2841b0ba2013c45b8a490c2e28d44e8860d13f2461c2cc84630aea302c29b922e8d3b056c0ab804f27a6082c991821b0d3a2f7e0968b938a32172234ec20b009e3fc420d81571445082e1be815b009e1a7460a89f9083656648c3845b04d209d4105469d82ae30a459f8aac8cf31c2c7914655928a14b21bec15b02ae013c34a857f04ba50dc19a837c82b7013c0ab86550cf21a740ad8a5b8ba2013c52d8b5c968b08ecade4a5b870a08ec7a4469d809e055c33c815b16c22ab41c2832d0476433233cca5b0a32296c34e85d1009e055c32a867902b630fa33cc12d0d363e14a1d85c9109219e410d87ef1725296e02781570caa1a74362930302b714740ad49bf8c1e3d5234ec04f02ae22dc34e851914b5056e36088b70c1a177c2cc815b137d296e5118a3913aa18342a18c0b0b311a760ab804f0caa296c34e8b4504362f7c09685c897bf28e4a1189d4968b013c0ab865514b62d1428c869d0d9221243f7812d1f2219e45c9c4d9082256fa5a2cc151445296e63c942315ad246619a89048cab1b0434a88b70afe0974a1b8b9324963fec221913312322ad43008a5b0ca92ad611e822f0075296e1719485016e263248cc8b711334a5c9e3823d0075177e20d89f91fe23d7422b4117822e527a1bec6bf2a3e177a0abc04f0c0e0df47e08065116e166401b89190e0e3f9c0ab8899248e106ca56947c91331c1c303851d098622e40ad95cf0a963fb20abc31b0c0e166435f947f168a0974138815701bd191e28e948a8b8315242b8437d809e1c1c849804f2a3a1704323415782ae0df2323c607278e1c1c45b8a3126a253544b6831b0c8e4c8c31b827102ae53222e0c6bf256a15fc12e84192866) (ReplayFast.packedGroup 6 0x22dc32086a10d92211c3f983b7025615f430b8f1b0c7915f606a8c750afa31742f3c51d152115f6350815b0972052498684e9084a14dc893934108d6293a095d5250a7604ac3ce8c4c87b30d7407685d3159a0d7407686a10d9221443e186a90ba62a641ec8ad30ab3185c78d43d98ba62a6455f86fd2a5a0f240ee92cb14c90dc6076835d02b617442e989d1296a31b21aec0d52746035455c83db116e106c7af89f90c1a461c2cc868b0d0a160c1ae851d16a251ba1aecab907b61a5430680d50cf2305410d86a101da174402788b715ae315444e828b15de2d3ca308b8c86670efc63042e58dae1b6416042d79932173c65040ed85ca2b740ad80d5009e03b416b880f0d7a10f40c08a3885af0b5c06a815b01da54940278b1b15ba14641998b4717922f6c0968db11f090cce16b88b701aa056c17280ed0a3a2b742688a5d0d7a10f485293c9291210545bb8b5100750b5e06a815b05ca03b4a92851d009e2c6c56e83b708d20b5c50a8a0914a2290c4078a570d7a10f41ec83bf0666184c4d3937485af056c45b80d505ca03b428e8add009e0b5c1ae8a6685af22dc06a82e501da1474234804f15ba0b5c1aec6bd087a42943239489082a0d7413a835885af056c28c80d52a4a29e416b85cf284631e216bcc911916326430f8f1a85131af421e81818a861562076cadd02b6013c545818101da28245288a43145a0b5c4fd40ed8302056c5458add05ca0dc42be82891e2a13444818b7701da2d7c5cb457d82b60b9456e818106e22a2c0278b1b1f4214dc26886c916d6187442343719516013c5a38bc90bfa2ed2144c28916a506060ad82e5030252d451c418182b60b9456e8a8b009e06045e48bb509720dc45cf8f17109221443f787c3071608cc94489670822546229dc54702550dc634b857c830303540ad8a8b05ca22dc78a88490fde208c0c082332512083c1628411083a105423182850bde049426c86750972179c632418182b60b9456e8a8b1e2a211c78c8641009e2c6c42887c31092208c4d680ed0302168c29d8b1718d62fbc4b591ef077e41d47c983710dd114ee0ad8f151092208c4d688510f86211c3f98f190972052427584e900da126c1c58c010baa326440d83bf20ea1ba49d8853b02cd06060ad8a8b1e2a212441183b70fda32440ad8c8b0c763262076cf15108e1fcc0278b1b116e1bf4076812b0a6e151c5908f6b18a104ae61e86fd2406193448a40ed9e2a21443e1884f0e3e211c3f9804f163629e448984b9029213ac2748537093615c40ee8fe502fa0f540c082cf0256073c0769006935b26b4881899696a3064c9394add85ca035445b841b230e4dac2c2858311492b5e37e841b230e255c9b590450d161a3447981ad034e06bc2b88dad02450a261448bee9597044c09d42e585ca0f6c55cc0d5150308ec60a4a799802173c603491398b2173c62f480fac3e290a172c04f02b62c6c53c86c91092211c40787f307b60cbc1d480d502b622dc5628add159e27442bc8a81043608b411c839f0b2e25140cd8411111a244c1724a8182b6013c54689d507b60cbc1d480d500220e7c0cd813700a60184323845b157210940a4930c94f314644ea43db87b62b2c54085d114f12b2e06a93a307b62a042e98a7695030f6c0ad8a7c93a32a042e895c48a970a4410c43db81aa013c1ed854b0ba2174c5448acb0d42305410d9657172627422a5c15b009e2c6c06a8a81182a086c2838b9313a90f6e1ed84c3a74603521edc04f07b6174c90784c3040a2a1a261c3db0ba6056c06a88b70a2228a4a7586470d7a10f420a80570106522401d952509864fdc286854b0a86153c9ce945b01be096c99485c487b7056c0278b1b07b52a4625f854327ed2a2e289851914592a0656b85cf159d299e0278bc90b9e2f3a1edc04f07b529765c48b8087b72a341ed89d4949f1a1c345945a936f1654acb48d3887a234a4b6c1910075056e193815a912f066444b85310d1e572a44bc1990a6508fe1da823e8b6b0eac01b80211196221c146819701bd0df640e85d482b7056c2da837c8fdb173c62a838a8b6b1bec3048fe717610df60ad86fb116e182486c935111021de45ce831482b7056c34a87ed0c0e525a0adc15b06fa225c0ad837d0f361fb402794630d9221243d0838b148e531c4408b8486fb299c3f68aff009e0e2c38386091462184c4db838b06de0df42da4897912e173c450c519148d225e28c8a4e8fdb056c4b6479b809e2f342e78bd28ca31224acc94208a570cf4295463b865e3cf2220c31905060a0432882e90fd9056e0ad8707116e28c49a8863b285e247a1acc441047208b41ac474d81524dda2acc559097e302ca0d435d876e0ccc1ae81330f363802199c68f066642ca220c3b7219a0d7c099889687b31af421e948907b2171413383b7116e110474d806f06b90d661db806f112e0d621ecc3b7116e110474d806f06b1056e06a93a31142056c06a804f116e1824a6f8a3121b20c8428e8fc10c2618ec231851117720bac18d891f0d9221443e18a5d07b207749bf85490e9a3f4a52ec6c91092208c52e8c0512f6304252ec7230a6e4dfc0e893188b8307bc2e0449d81ea12724c6c49f16a125a619783a91e92257e886839c91431aa40ad43318662257a0adc0d52746056a3d9c96908b5082e51883210c26144478d415b8c12)) (q (ReplayFast.packedGroup 6 0x2b8c0908a3a832f3bf46ef8f031e020134b0241818d9221243c489cd055a29ac090cb9302ea373a081cda11c9e3944726804520c503161af86970b0e0cbc1a68011047244bc1168b510a2e099c138827504360ea419983930c8206043fc881508be118421b843b111a04842e193212302536423d8285052e065c06f810303ba0314260418186be1a5c2c3832f069a004411c912f045a2d4428b827104ea0ea4199845f086e2234295812103022b12090c78302420e7a1a6c35306be0d341aa85870666180c84d8be3149a01ba1a9c35f066612ec0408352897712ec030835f06a70d4c1a68b9e89770ccc25d845a8f1f1e3c51444c195162c1225dc333086e2bac4b58f6506be0d4c1a683550c821a5c79f93f104fa2e744b4433386be0e4c199803c876f12ac2b0433389760d7c199896b01aa0e4ca5a8c2a866712ec5c78333076e473c06a835f07261a5c1978011045a08e41cf9403114a06442608a19071631ca199c4bb0c822e3c1af8393069a04c409983b70d2e03547fe83330ada311c5f48c4b17562c4429b94b886670354288852507160ccc6394b8f89760d7c1c9864108ca311c5f48c4b17562c441799267185614dcae84aef98062f2c527c3bf1935293612b8df892d70cbcaa144bb86be0e4c557864106be0e4c25d46a98d52325a4b4c785073d258631b896a91f3015c9e2808486bf0ea41af4435a8ae0c7a1eec0d5158d0d7e4408bb10d2e0f74897832f1c3a0d641af882b086a1b0c91184010e7f53741cf443597620d7c8978359086a14745c7435f87ba0cbc7a48e1d17622e5c7fe823b11f21a5c4b08969280603241af803d0e0620e450e864f0e7e39e24b0c32f176244bc1ac88f912c24bca1abc54306ad25861ee864112c10f765d88bd3149e44bc1978f491c3a0d6447c95852b163ff452680d512d2032412d93f90b8a10dc50c8525235a0e2c1ee8a44949b2f4c5278bb1065e561470e8ffd225e0d645e78be32b16149457783dd149a0d7a602c0830c892f8e20a860308e21202527c703149d2f4e5d88697225e0cbc7a48e1d06b208e409884c0979f065426284750a65258632b835f12c1261e02189868caf03240658656881f16242074b9185c60c7a4b0c9610cae31f45c846318c62019216bc2d721e12ef63018488976b173452a4bb1865e38745d3cf4904722e7e09b8113073d2e7606c80c7063d2e5e6da839e97273a5475586611d512e3e20a84568d53326c30b8c9285af0b5c2e885d3191d16362c686a89713145455d46a988e242ba1afd1ad010a014c1af46418c821aa25afc5ff0cdd2d469c284c100752c869eb8b17a8960dda540cf45090529765408a5c82e73b140b98e5e95df11945124ae195c216a42d58ef095c33afc2d38ec8801f003c2fb4add81ca3eb256bceaf1c160a8c75a4ad381aa2b7a566c037004a04da55cc697225e0cbc4a542b18562521a540d30715012a665d385cd17492a4630892da95034e346244a79812e120a532cef10b563b2252ed3051889293e35883930d992936a1f856c8efb18845b2455b8dfa1df435b8c3d2882156c06f4a07882238fa4d3c3a912ad0da6077807a82970ef40a5836892d7247c33649678186033c18f490d8e0e424a481d59908b11c8601c830f046a182c1d58720864b0c9438a48f1959606d2287c7830a1d23a67a1831491971a1c98848bfa512226c10747d987e61f6244ecfdb2275157e1d5860f0d2a41422aec55f0ab922165708a72901325cc3ff453f901214fa42bc3bf107d062e0b181650236062a2dac04f241114ee8e5853a878700bc2da431d8c120c72170c2e107851196362846481a7479c0694801876e41ca31dc0310c751fbe07996088a9703cc2a547ed81d6375a3cec0b711091df63448d9687c30eac1f040d1819603423a0c621186d04fe37e813e8d3f022c70443758d4a0dd2087c06d0e81006e087801a880b10145c745938a26164a112c03f044919d61688f0e8c8f0724400463d80623eea31dc02310ad1876166922a8bfb03c4b5540b9838602e22f7c0f12ce9051e0e481468b331474478457d98aa29322acc8b7117d152e0e181e681a3034447444c3a8a6232a213c611014e4d72207c40f0d0e171a10cc25704310f6e3b281b2849f18248ea824e86e316249de435d8a263082199c77d097e2432169c5110ae50a2676e845a849708dc185828283033b8c76f415b832a497ca548115073d04ae12b854a81db410c43640d581aa03b42e8815b0256013c45b824b07b606045a18a07025a14645de8c150c1a086c2cc85c916a21a7a125c0d51502056a0c0c4c302b703b4027812b0ba617445e388b7140a056c0c083db168204b45dd853b179a092ca1d4181809e03b42e9812b150e0edc1698bba82b71464502412b825606041ed835d01da17442e9815b01aa013c514833305121562095c18102b603b42e985d106ba0ccc1ed88b702562904519853b148e185c78d8723084e2842095c6a101da1b2442387f307b60d742e980d5116e1344145812b170a185c78d8723084e2d32199cb7d09a228fa0c0c37106660d7407685d301aa013c514843d0d7a0f640c085598a3228ca1ecc519139d0cce1b880ed06ba1a842e980d5116e0f6432086c9108e1fcc2ac8bff148204ac1998c948ab3174c45b86410afa2844519853b0ab2291a2bec0d50ba6) (q (ReplayFast.packedGroup 6 0x19220bc5cf0ba62df453388bb165908ce0278232881f17fc5074259966e22ec5ed42538d7647fc207932d0712192412c82531331103e1c4825d15e231dcb51440796d62d1c7b589fa87bb1bf4a9943a980621c82095c58b02550e4e38585c0863b1c2418e4261867209821c7d0b71b45006e034801a870b0b744c6433b81e6487a095c33b02550dc632180b486030a4c1f0963712b612941804359ac7610aa1abc3ad13450d3644d865486970cd4641429581d23f7a12ac2551bf10a1e19a83a724263d9c1ab425387121a14346834d133908e635d8926845b107c20b88a48433155ca3c41fd83ee18da0c0c47304a504c623987530cae42e2097c5ff0c6103160e68ea28103161c2e5406f9fe20352008c12f065e00441c286bf18dd004604094af0d2e04bc1978081018a0dc489781310b3a0604008885500de086414a854d187a1bf448a4181a25e0cbc1d4944f111904c604080c5262602040628697065e12fc0978db50d6e40142a6850e818b0cbc06294030d2e04bc04086b7065e060489780c510aa1a4409883dd09921a5c197812f0d6e488c1d4873e818b02040c080c5025e1adc4ba8acd075244bc0fe8547050e4f3c2ad803b111a020ca96806102021eca062c32f075206044ba812f0d2e020435b8acd1e7e1a442c3838f0189060609780810d6e0cbc1d4912f0d2e38740088517045a099c1cf81810b3a06444468905080e488c2074181802208e4116912f025e2ae42c48436825f04bc0c083931bed060609783931ec60202097c1810d2e44bc1d4832f025e15045a295bd045a08e41a5893b089a200419585a4869722041d4812f2b7a08e41c28f8b168a1504197912f03021a5c226880106b20d2c2d286031be20cac979847117c617ec255852523ee06a42b6444d875204bc1c28f8b065e2e9a097c3a90d2e0204850812f0b7e16dc040412f81020ea434b8879065e11342df8181025e16961c3940318e5113604083a90d2e21e404086fd0c8204bc19783a90b8a11341cf85470b4a018402c84832a5a11ac4b986530de917160c080810a2e2b1c0088239045a44bc21b89450a8e44fa2dfc9a7010116dea9286208b3b0604563457b91f209f2289c023015d12ee46c87f688eb030c042445f894a1bba226c975018910de008852b1119100e99180d487bb100496743b58d7e0974ac1435f827e22ca1abcb17073d0cc6198964e86a700ec23a891c86a3144c60e434d8d7609641bc434b8d7653d494e88750b3906060278180866712ac2fd43318d16546a11dc903090108ce5e485d1178d065e3198a30830304bc06a41338a8e232c434412f8d2e02041d4860320a104a60b883d48207161c9e540c5873e03143c2408191020202062c0d905360e72051c5ff00c9020604080a304761b1a051c0810476004419783a9014601845cf40a3818a0cbc1d48ea70752020411d833100220cbc0518f2b0c1e0e7c2d28053020503168ec8080814721ac040c0810c82031406a835f072618540948133050a028c6528c9f192e304c5ec8ca90d461d3a051c35f0726020416b864106be0e4c1998081018a04a40998291050a08cc008912f01aa18540978181032e028c1a583bf151d0d2e351937515bd065e5e88c9d0d4e1d3a0c0cc93191a2f2c2bd94991f3e570a099c32f2ce104be06a8c090b9a300a094c0d5030204a41c38ae28253060406a83870b9a2b62090c5370c2622aa062c33302520314090412982420cbc1d4912f066604a45f1806e82530a641ce412186be02041c98121025227445634129802208e4116835f07520cbc5cb912f07261a5c295812906ae1b0a090c32f07522e7c0308059177902060908233066644bc1978011025e0204051c06f015a105471f4081824208cc008832f076a0ccc051839f0b4a0204030845a825f162c09540a3824208cc008835f076a1a5c051826b0b7e16dc51a8059025d028e199843b024208cc00880a30102020c1e1813681470d7c1c983330146048411983b5065e0044897967101aa09f44ca82b32b962b1c71f841d21e64f72090c35f02420d2c1a8826706aa028c1998393225e0e7c6da895f27f2171421b888d0a5606441ee41218c820d7c1c980a303020ccc09081330a220e2a0c0c0d50d522bbc64b8b291796326c6019265274d04ce1d4832f00223ff4a088133010606042e293f9080615b20c0d12f0022215419783a9086e10ec037856d2b9618f2099c64107520cbc0088ffd026244bc09988d304fa2e7422f856d296a10ec2b0412181460ea4197941100220ccc4ba839f0b4a0204081c27d288e0e72051c333069a028c062d12f002208b411c8be31149028e4b5835f0d2e161c197834d002244bc116826704360ea41c983330c060314288905d0ac6040c1ce82851fea084424290b90146113c04c85c70d322b1c36488490f122afc2e98180820703141af83930d2e161c197834d002208e4897822d16a20ea482e85630ad2144428b826704e209d410d85dd0666168c2e285c30ea646042278699050a2ef404c80af01c2040c56386c910921e240908197139a060474b8d9d02ea198c6f14197958a0b742268dcf0dca127c020862f00fa1ca441641218242369c71d8e351c564ae470f412190921e240908181855a29aa090c2dd089a373c0e786e5093e1cf415689e91c29040e08181970302) (ReplayFast.packedGroup 6 0x9141a181050f4a1e7c3c687ab05520d9c1b582f50cbe0f1c3c08ddc81030e2c30282010cb60fec60f838b08ca1afc12e808087f70e2c23a8c170b4a3084358858700222d5ca5f93930b862f747a2825d21d63f845d08605183a309c583438b8716035460f438b983600445ab85a3297e2f742d28c210b6e305c2bc838b183a185c2e082232c7e2e8419186a7077e5264076937510ba1dd43d08823107a1ddc7bd897b07f6042c96145c18b4a3084a5f8bdd00222d5c38785bfac7e2e821c5c5b7182e169461094bf00222d5c9ff843320a62c1c2888221071516de2d28c21297e2f743588c1b00222d5c2bf8201286e170c5838ba1048a0c8c1df8f6101da1eb460e87a10b6e4f9a1c5c38b154516de10d822128fe305a1c5c5b70c0e0e2c60b45b797422f7406a9115183e0bac380866a81db1a9c07683668b4b4ccc3104475a26e4e62120c01f08e908c6120823100750e9644483a48b3b0b34956425384a6527a2c6d5890ee1162e27b81628b13013c032405b8e0e0eb4447855700c6016ca74455ba46a19a22abc2090022090a2a9c44d151d0606301818102610d3e37e834e889b0eb4239914d2ba2225c345844c8aa30eb48284545844215122a6c221215115160088b48893311a4a8992f886bb0d746254469891a214a225c7490f9a139424d965925991126022807b249203ac749443f83aa4eca205c44b0892032cb64424b8d6a1b4211cc12d16d907a61c48b2103d208e41348c1504d24c8c13691e107120f3c91b93631ece149450c8ed528163b647588e1105960124798423983d208e44e58138847307a41c4823904961c2c82b84c8847347841c485251432391c02791e10a4a11a4af641e987122c84385838903d2102c09c41e9871210fc027870b0712441c217825d04724784af68d9f09320c641328e2d05ae15142a680db03de3cb40f481db26e1153602188e71c8a122c91c4499871233ac24c88348a8b57bc4f343798d0e0de22a0c4ab206d14ee01a80210485145e75f849b1d8d0ce636083388a1f096494445078dfa27e4306841b0992255c05b90450e9a3fc482f952d1e8615c2264d3a313f2183420d8650893b180433c447180b62b5222fc57f016e532a21ac33510de0e7a20fc5ff0c6e19a2143d3fd0d820a1a19cc3392a0d105e30180cb08da42e21bcc68f06f10ea65ca85cd17150d7e19a954286b70ea401d432d8c064504239833284a70cb4867835a847308e409fc6dd0e1642dc9968dab027e36941af825301bd103e02f8242814b182405289de880f02ac20e8e3e864300fc93c41b981b2036c32c4065825e019405681b901aa0c3c3ea406583720354301812f0b221c1c8ea85cf064228c4a6980650e7214443098635122a14dc391879b166222ec20f428f83da07cc1474393a0023fda147c6030db206b4242809708da258212cc0ad077226441c981b48373105c06a91df037204bc2c8825903da07cc3c795eb0b0e19149e5425981aa477c0dc85110b2215b43c7854f2bd6161c9e58c05291506e609781b9015a0ee400880d523be0964a50875084b307b4107846d0eca265414791f28373105c06a8603025e06e42398f65090a107404882590a76103c9a043af8486082483d41b986121b14008839701aa180c09791df04b2168c2c381b91dea57ec1d781ed03e6191421a810326423bec76c846d093a0dc42b08ee8875f04bc06a8be30ae61b640fe41b981aa09642c391df025e06e40f681f30c8a4c848c0846d052e1d920dcc12f075a096418480d523be04bc5f186c500220e5c30185910372122405481fc83730044301841d08aa0ebc47881b8875f161c00883af080e0a0a12cc01104b1113630184850bea42bc052801c882f1644232440f8c0611cc2a28549090a029406f8e210d160cac0c9914a86670ccc2fa44078b0e0ebc9a3825705010c26008820a84b3164420b420b825e0c240978aff025e1c2c0fa85d30b22119458d8bfd1f421e3c29b820b16d61b2425c88470fe6101a105c12f0b2211947d0853707660354301870b03ea2ff43c785d304164df47b4841704b21c8c309842f135209ac2e143c189f2117a1c9c113293d0c0618087d486df0444a54420b825e3e842a8855312ba082a184c0ad0c2207d41d994a126f5082e0fa90dc83fb0c2445241f79b6a057c19e9520825f004406a812f03ee04cc1b881fc83ef04bc0fb85d3158907de0fb812f0ba6035423983e1041629f457285d306de4c84309870f044229aa1b7c59113a1082e09785d3151907de09785d303ee2a7a097c0d5032e035409785cf03ee0e4c544836f04162e321c9c5cf15350dbe1908511040a0dbcb2a431d87560a4c3a8858d0156130a090d3a702424d2a184c299098507de00881f683fb174c2e78c7883ef174c06a81f706260ec414e8603079e1c2c37081390a0e33cc1858ce901ea0bf4ab884b483ef07f40fb80d483fb03542e785d3081e03542e981fd158a1c2c06a831916bd07f630188350cfe1a040fe89ab22821d4c54583c083ef1c2c1d3905d0cfa1a0c3019349220251048e486f121c617c40fb848509024b941f541fd874e1d1434091d50e120c241c9962f03fa1bca146c28d01bd0c261c991d50c120c7497d90b908d60c221f0c47307c107f60f781fc886f00dc0ce440f95b6103c572441f8bfe00445c680658c66)))) (q (q (ReplayFast.packedGroup 6 0x3a3c07e81271b7d020e6df803f2c0a3b0a006c0891d863b1c24880c90bae136c2f187c50172019c000800d1b7e03fc75b80831d820a54233829d054a0a842ee8eaf221a3ad2041c0671b7e020c7a245e39d86038481045d79d8e070c0448ec30922038479781dd00ce36fc041894309ee15b20abcdf502ea13d40ab8e2e8b974b0471743339d1e36fc6fa81751f5638ba196c4730c060cb419986810a6223fc82e44c78d560efc30c94348847065421141938326131c8a545c18436100a2dfc2f322290dfe05b8ab50f390d3e48f9078824725bc4b9894f207a048a118c3ab1f010836448837e81a70ee406990d50126264408982370f39034e62980d3007200dc01288be81a7034c307936b204a22240c8924081a702b4307848526d640940698231041a0a4416240d38772183c34a8fd30dc2159c069403395b200cc63d85c11812500c59f868f17a254a41df8ca2806731ec0198707064e11342df40338b82302464f85cb165e0bcc1e987bd1e320d3c6518c7b089a508c64e803310d90d3e37e85bf069e31ea2e5c3ad0b961bf4790952918f5172e6518c7b075a1704604844d032a508c6e890d50066370a2e0c5c115b11716308874d117d17064d885c086a7066c1a945c195b2170438585be893b1a5424e45c1889a31ea2dfd42d070e32322dbd20f00ca57b22d9d09b0c89003e32782e91e26003a2d2d38f16c911d6305870c88831ebc1b28149068510265ae85cd16b50ea61d48b8287f71bf491843e780222d8a1dac6c5009e0c241cb439d8bba119a105cbd904162f2214bc335213a00441c48297085e07a436090911b510e2e30190b8852f1c2c90983a7066a427431188191fea17ac1c482970bba0fa41f3831709f20e241b092071aee35d46b88d690cba0b7424f90090dca18aa1a8c3b30d2a413a177c21b1bfd0aa61778c47009e119406a932304361a543008ba9155a25644aa867917ce0aa428883510a32102462483bf002208dc5b08b0f06461c3ca5e91150f46127c16881c305e23eba154c2ef188e013c23280d52646086c5d486a10d9221243d093e705510bbe556870305de21c461942ef85de288a17ac601240d0bbe154870305ea471404082ef18920e2c9fa8ba8871714540968323029256243aa87ad02fa44ec0ee952b17cd0bd61c682f50687463c04042f585ea0bbc6248ba900222d845118149072a2f9c89d8fff0426086c432932314ba4e9a17ad647231e00445b08ba904364f9c3cf87ab06460bbc6248081297e288c42b8be685df0aa4b1e8ba90d5e1be493b8511144604b48c780810972520c12442a980222d82040c3b505522f741778c170d2a592c551808105522f7438282ef285a305a040cc1d183e02042e88c1885530bbc60b82a905ea30841778c170102306460e85d1183e1be4a168aa285eb0bbc60b808118320bd430c82a918390bd617a870f1742013c60f86b5066a0bbc60b83430b024d7c34a894926463fc4a81823d045e100408e803a86870bd43878ba10686013c60f86b50dc60bbc60b80810c9e4fd41c686d9299a08dc759434385ea1c3c5d0839d05ea1c3c3fd42f5810252541778c1704360bd41a186e9286a2174411838b183a4afc99185750bc6306a1c5c2eb01023064179945d160e306c30783ab25d90d0e1778c170d2a0d0c583860f07560e2c3a28c1c8717020460c85d111be307a1a1c38b077e2e8410d82ef182e020460c829d07f6110460e85d10685110699192bf1ece1a141a543fb8db24fd41cec04f183d0bd6040949505de305c14282f5286a0e2e1df8ba1066a0e741d68aa285eb0a1410d82eb053e2c1c30785b285df0bbc60d8081183216443108c210c3e0bd4583822101aa307c1c58ba10e1e17345ee8c1d074e0e548fd84410632527434480fd1d4e1ec217ac2f517ba020460c85cd0626307217ac2ef1836020460c85910c42308430f94950aee0bd45d08323274e0d9e42e87a1107a133c7bd42f58102306417a808106ce30621c5c0811832035460f8367a7fe0d9a177c08118320bbc17ac5cf183d0bbe2c8862118420bbc5ee82f50bfe4ffc3808ba1077e0e2c58382210e1e419c15f438b92a22c2421942f581020d9c60c42ef810230641778c1f05ea0d9e2e68c1c85eb1a4c2ff929085df02042e78c1881030e2c04094bf17b902061c585bf06ce307417a86211842305c04086130b46251c4a182ef076b00445ab42efa74e21943e1885f0f5e21743d083bf0e1e0c8c7bd913b07a60f5410e82231ec23f6c0df9357020e0bbc3a596af0e210e2e17a8367183a305c2e98c1e86cf0c9c17a86211842305c0408613160e00445ab822106ce2e843878bdd061252fc60f4367809e0d0eb1f8c1e85eb117c17a85910b46175c1008b070552307417a8c1f297e2f745d0857f0b46592440f872f102e3ed4179801116ae086c9f391150f4a30843c68f631e220abc13a826704e21dd48078dbc85eb2e8434a80810c260044b238b5704360354321860118421c3c41a8bdc8553181c34a9497154502061c58081183a3f847a28f4d07f6307c60b8065010230741da838a81030fec60f80810ba6305a040d43700222d5c5d08323010221243d08a49068502061c595610b0e0fec60f808100222d5c583914517423d149d086b718420a641918e17050a3e142018ff128ca086c13382691202) (ReplayFast.packedGroup 6 0x1ffc04140bd823613dc9a640839c16000c0418ec6801b5384714400381c20e6c747811500063af40068dbf08023f5c22440158eda0792006c0031d7a0e6c74781151d86038407f80f71d6e382c71487370eda3aec1e881e68007000c1cd8e8f1d86038400a8dbf01fe03dc75b8e0b001a3b1499d84551d7e01b424780c306b238bc0d88047017a026c39882951d75030e1cd80151b7e0034762845501fe3adc7478ebb07ca4062006c00d002a36fc1cd8e8f022a3b0cace876f0fd6047c06183fd0fde3afa08fcec3001a0e6c74781152b3a1da439980150bc636fa08ac1c11d75030e07b8e0b00061a2434780c31a8601240238eaf1c5e0454188400d87363a3c00680030d1a1a240638d4302e200ac72f401587363a3c03b84010962397c0df8015065e3b1200ac39b1d1e12c472f81bf00ee100403380031d86038499d8ebf091e077c07d8eb71ff21ca48738eb5042a0544047808b1d823a2408f801482a33aec03b839b1d1e4cec75f81df01f63adc761848f0802019c2fe872502a112c6006800302365a8a200c39b001a000c3468689018e350c0158df48737032c06480c70ffe382c07e8dbf1d864d3c06380fd1b7e0034001868d0d12350c015856502e502f6001868d0d121a3c6a182a10801003676184db001a3af405e839b1b7e4924392872b0f9a1d243e2876d204e3afc27985031d8a397c5ba8ebb1d1257940e58e2f209a3a3c3bf852925f23b021cdc0bd001a3af407080f701fa0e6c7058e8f1d7e140c72f84b10e6e1db46dc44b19c523b0a05ec0bd01fa3a3c1cd8ebf09e6140c76281711cbd0e6e0068ebd01ee382c0258ec309b6409c3e787330bc502f626d800d1d7a3b0c6df80bd1d7e01143ec40bd89e6140c0b9400d89b63b0c00680bf017a123c75f933b0a063b1472f84b11b7e05cc1cd44b187fa000c061805711110e6e001868d0d121a3c76180e10196031c06480c31a8636fc1cd8e8f0ffe200c7058eb7007e198c3c09279021a0a847448401a2da3ad21cdcdbf065f0544395876d209905467fc8dbe80ff0184197813a801b000c06580c901863aec03f8e0b001a3a3c07e88031d6e0b3c0a881c703963a2472f83351b6905466df803f01120384803400d9d76136c00180e103ba07040068dbf01fe015c75b83e5059e054476284f309ea3afc72f801302d238bc1acc011022a527a0a8c00d1b7e03fc75b83d1059e070403f8e0b0112136c0018ec3018e030c0a8817702e238bc72f85031f563afc448806d07e20d620a8c08910f62b72006c1c100fe382c04480031d860384033803f001a3b140bd8e9d0e4a1cac405876d05aa2dfc1cd8e8880ff3b0c07b80fb01f236fc75b8e8f07a20704006807f1d89003627985b91d7d000e12984fb1b7e054476280031d86031c0068ebd080205cc0bc92e11c5e3afc281802c8803003475e80c30196000c06484b11d1e200c75b84fb1b7e3b0c80991790e4a1cbc14e82a505421f143f58eaf1d6a41b48868ec90bba17c41fa8ec0801b030c0658003019212c474788031d6e13ec6df8ec30802404c8bc872f053a0a9415087eb1d5e3ad4836910d1d9217c400684fd891a3b02200c0c30196000c06484b11d1e200c27d8dbf02a23b1476180c71a8605cc0bc8e2f005a044428284fd080224cc2e544b189f636fc01f81511d8a3a743938733096113ee07b8e0b1d8613ec75e80ff1d6e0384714873b0fd63cda27dc5eb1d7e03fc75b80031d86032c6a183fd08a250a422284fb0f06198c2fa45eb9d86123c07e8e8f01ee382c0a88ec5018e1fbc3f287e31f961ccc9608e2f0bc6002421584db09c200b472f45e381ee382c258c0e10139054676181511d7e01b424784b11c16178c2f58eba8beb46ac15445eb81fa3a3c07f8eb701123b0c07082cf03824b9a2f1c4b11c16054475f8dbf1d86123c070908b201d175e26d90268b973adc75781271fc6039a0efce0b1b7e3b0c24781de8963000c07b80f91b7e3a3c0ab8ff91d86054475f848f01c21cbc3f584b1095d16e626d84f50fda397a258c0fb1d6e198c761429587a217f41f2892882af3a3c0ab8dbe82a30544129c5d71c1505466a180cb00064cec2798ec301c2054475b810101fe36fc14a918d1d92094cacc94ab1d821bb4258865b1e59094e04c80031a861e0c1298482852b3a3c3f287e30e521ccc14a85ca84a72ef4b42415180063b0c04c8d43019613cc175866302a2114c9504151a28e263c15485b92355003676180e102a2403a001cec700063afc2eb8e0b001a3a3c041c0fd01050036044806d1d86124407085e304a636fc07f800d1d6d094e761849103bf038496e803f00ee077476180c70186350c7e5872920263a746fa817506663b147178111005a136c36084f1204e077c75e83f100c224cc12945e3817240822ebc0fb01ee0a02093cdbf2d3e3aba001cec7024e000a233c729201d0a56747803f00ee031c14a9012824f3b0c24880c7024e1f943f187290e66003475b80fb020203fc7058e8f1b7e4b0401f90131c5e0a5674e8df51d8a13dc016400d859e3aea001cec31d8e12440068e0b01ee03e40938dbf00ce3a3c761849101c21f840018e2502f637d4744923f1d89049e76180e10959000e03387e50fc21ca405c800300f500367618ec709220384044800d1cbe01a40e68f2e801b3b0c7638491001a)) (q (ReplayFast.packedGroup 6 0xaec8584037801a48dc03f8e8f105600440d48e2f03423b1401b9273025a14645bc403780fe3a3c0e98165001a01fc747923703523b1441580111c5e006475f8d4308ae013c96385671d8e137411c4019801a01fc7478019246e114422980111d7a3b1403984d51c5d0066006807f1d1e00dc717805903523ce4006807f1d1e00dc71788370c220a740d48dbf00323af402280ef00ce000c6a18e5f02e615947638491039a4b6c0e88e891d76022c02a8eb7059e540202ac2b305aa5b4a01bcdbf00323af4077807f1d1e05ac0bc8e5f1d8a13dc9a6803700aa56649238ec11d924be4a89918c80ab01fc7478dbf02d6397c0e981791d8a13dc0b280191d7a4d3402a80030876098202acf4509323b0200cc00d00fe3a3c0018d4307fa0064717816b02f2397c76281d309ee113c99d816528960de4a188f45261214d4764804f0cba30ac7c482a880330ff40d4883708fe4b6c0e98173089e381411f8138801b350c0068ebd00aa397c03a80cd01b601c46df817302d638bc030801907fa113c87c8e051ea6111c277857f0ec63ddca4f40199c1601fc747807503a23a240ea8ec700e2015472f8dbf02d638bc0868ebb003203340d8806901d202246a180bd01ce06ac0f58fb30cce2e749ca8eb481cf4c6409c407180fe3a3c03a8ebb03aa3b1c02a8e5f00d200640068ebd1c1603a404480031e76015c13980851d8a0044757845102da137c75f80bd1c5e045c09c804901b603a40c790f700e23b0475a83ff1cb101d602a8e5f0032003475e8e0b00fe3a3c03a8ec502e605b46df8e2f1f9e114475d8ebf09c222dc0d8806901d202240e580e71d8e22c47648ae1205e3f2c21840e79d7e03a404480bd0bda3ccc76040bd9d922b8432e838480eb003475e80551cbe382c03f8e8f0006055c6df816b1c5e018405e81f900ea06ac2b28e891d8e04340a38ec107fe221a05ec003001a3af402a8e5f02ae36fc0b58e2f085e031a02ac05500fe3a3c0e98161005e0594a25953f000600440f4906080ab015403f8e8f03a636d40af80370042000c0fb892d03f1015645b8e0b001a3af400c80551c5e011c19c84db00fe3a3c0e98ef9066e039c1fe80bd041a3b1402b81791b7d039e45b80031d7e43dc760889b00ae36fc1b68ae1013f0b8c252903c80ab003475e80112ca5006675b800305021ec400c8e5f00fe3a3c0068ebd1e763b142288ebf09c2123c3318e0b1082014a00cce0b001a3af4008828100061ec400c8e2f008e114475f848f1d6e198c029c0e9003f597404e401980ae078a006ce0b0822003400c8a791b7e012c03f8e8f036248e200cc00d1b7e3adc70584670e6a1f743f2809f01ce570414e82a11d5e3b2475a820916d20b9c14d8ec10bba0fd2006ce0b0096003400f802100aa014c7578e2f0b2a05dc0f38eb701ce4b5c39a80192ac9079e0f38ebf08a6077e26a8ec482ef1654025807f1d1e000c3d881b103be1dcc3e5817725e9079e025807f1d1e10941f9884308262b843e388b10f9a3b1c81384e509b6054e9a68e5e801b000c0428e0b01d2054c1398eaf0b2a0034764865d231a1f947e5881b2cd6176c75f851908a63b12006c07f1d1e22dc001808502a606c470582731d5e00342ca80110096350c45881df0ee61f2c97a96cd07e200641f98ec1044e08a475f8ad7025a114c97b8e2f213e1ee20efc0e925b906c624984911d9222c4763400d916e01fc747800303a200342458493132a247c4738b911d910036074800c82ef0064096822882a7382c75b866301d212d43f187331c5102e609c8e2e80ff02e472f81691c5e01fc6df8053000605c47628ec302a63afc00880f315963a24086848f037e054405c8e5f02d238bc03f8dbf000605c476281571d7a3b0c0a98ebf07e603cc24782731d5e44d497a41519d6e198c25790830fc502e60a8807f1b7e02e40d88ec28173054408c807f1b7e3b140bb80b91c5d06c6079944b09b6000c91f81571bd63afc75e851725bd054603f8dbf02a238bc0bb81631d8906be75f8ec915c245bc32e8a5e82c7000c0b18021010a114c75f806d1d86123c0798037005e00d40ab8ebd1d1238bc08481bd001a382c75d808b25d23ecc75b8eb5114a58aa0b1c00302ae3af47448e2f021206f404581dd1fd606bc2298ec31d7e145c07988b700da0034705805100221d0c0b0816303d23aec9748fb31d6e3ad4159937f173906be71781dd246e00440d8888482af115402b827b04e61ec20a8c07f023f36fc07bc11101730044acd407f80ee07740ba8e2f1bea01fc05c80c7802204e205cc01102220774a4f94a7108901fe03b81dd00fe05d47178df50222075c77c407f866a02e4705807703ba05ec762815702ea38bc6fa81112b16162c26d8ebf0a2e031c03f8ebc818f0fcc814842a81731a34344807703ba05ec76281571d8e070c0ba8e2f1bea044407580671a86016405c81d71d12031cac5858b146a145c75f84db01163aec02c80910006350c0d780f7042a00ec1f8842b1f963f3416782dd1d6e3b24159842f216103de75f8eb51f665aa400b8fcb0855031e02c811125dd02e602c8df502224bbc19940838e523fe2001c25300063b1c0418e8f1d8612440708089095a1f8c3f087e70e661db42a5809d0002012401f80b91d5e36fc1398eb705da0282061d4e10139020e06380c90196) (q (ReplayFast.packedGroup 6 0xc04f92d300420f0c057409f9d86015474780f3001a027a059cec300aa3a3c079800d0946027e76385b101863af4023800d0ed61d9c3948177249236fc04f8ebf08a63d1204fc767001a030c75e876b0e5249246df8fcb1d8e015474780470026409c0ab844b02c6397a02ac0c31d7a025c00680031d86053c02a8dbf24921c943ad805d013e3afc25080b301be253c0dd81891d1102ce001800d012e3b0c0a78055013e3afc25095990166397c0618ebd1b7e492439480d91d8636fc077806700063aec0e582810362219cb548eb48167074c0b2811f2079027e00680c31d7a01546df92490e5e1fac39287cd0e5203bc033814f008e16ec04f8e5f013a074c744808b020e07240594107891e025c0018fcd0592037c2528ec90c36599a04fc047029e017400680c31d7a01546df92490e4a1d2496680b280bb004c7178105020e054a02ac01f1c16030c75e80470006014404284531d7e0fcc247805d00aa10b457081871d761d2404f8eb701ea198c1679573053a489c74481c702a1027e04b800d0006027c4588e5f259a3b1a0c3c3f3002638bc02687c70fc24bd42098eaf0b9a09ccb3380f51d6d03a60748ebc829f030c75e800d02ee1c94924814f1b7d05de26d80c31d7a011c3e68749204e3afc27981771d8d053e26d801f1c16030c75e8047246e114c75f80e980ba409a061c47b017b007c70540b38aca3b1a04ec1192699015e00981df1c5d011e00f8e0b1d8a004c717847b0125007e0098e2f008e003400f80b31b7d007e76180bd013a007c02b80c308a2444c154847920764a5c13986631d6d030e7618ebf091e03a40098e2f008e030a04ec0131c5e011c7618ec101d2027439d87eb091a12b205ecec31d7a00349a78dbf002638bc023809909aa3b140a78ebf08a602f4540414f9c521cd43e58fcb030e0fcc2dd85cd082501560098e2f020e042472f8e89247e512c2eb8ebe803f004c717801f1d8a0154049c4d51d79015632d8ec3002638bc02380551d82123402940558cb63b0c0098e2f008e0154763849100a501560c78ec3000601547478093029e36fa02ac18f000613e402a8dbf08a2538c889418f8cb63b0c0098e2f008e063a00fc65b1d86004c7178047003e02f40c7cebf030f123c02940bd81d2004c717804709e63b1c0bb8f470e95007e05e865b1d8603a40098e2f008e061c75f84531e8a3b04246801e830f3b0c247865b002638bc023805282ef004c717800d09b613dcb0c8e5e82e7579475d416d8e0247920abc4db09ca512c72f413d80ae000c04241278006049c09e814f80ae422209ec12707fa3b0c0098e2f001a36fc02080ef027a111406d848b2cc2053a09ecec31b7e03bc0098e2f00820034001844f00f61c94395872f116e1d243b687eb027a053c245849301be2f7c764414f916e000c25990330cba3adc1e58ec8827b3b140098e2f026e3b1c2b68f0d03a6397a09bc00d03b6075472f8db91d1d049e75e801309ae38ba08fc2e10501045e91b8e0a81cf4924800846881c7129cacc96810a5257542b040cd811e123479740bb802638bc0ef8ebc80bf04e409b805f1e91004e063800d1d86004c70581a91d1e069474481bd01e607943b4875d030d020e0f280830ed502e623d806189fa12b2009c0130179015601f80ba802702e475e800d0006055c76280cd1d860184747819f1f9e3a242288ebf116e123c07b8e5f09c2071408680131e9e18b416490f715c201543b240619d8602e475e80cd0006055c7628099001a07742b986d9036a018475f848f002e03dc72f4017837e36e427080170ecd01862288060817302e4066c0e91d8502f60068dbf269e3b0a05cc0b91cbe047c02580bb801a02ca05cc04b001a02ec0cf80b88177012c74481c5021a464205cce8f212a36e2059d01301c63e7200bc7cd0e9210ac00b814e812703cc006908680ff03cc006839280eb36fc006905480e30c8c48c8f7a80c3018481d8093022623cc1fe860d00e2069444c963080e3018481d860d002204f202ec3f30f9e3f2c3e487e525ea3abc1398eb701ea198cb334045806e57c452240378b9e2ed2006c00d1d85006600881e902c9003601b80191d7e123c006807f1d1e000c6a1807503f201c40228dbf01660174001803700fe3a3c03a81f9008a02cc05d870b079e350c0068071053a4b6c15e82bb1d6e0bdc0934075806e003403f8e8f03a60ddc03a92370e3220ac7af80110b6e02e203ac07f1d1e074c72f8037001a36fc0b9816b0ad238bc41b83c90271011601b80191d7e123c006807f1d1e000c6a181ef00e236fc077804500bb20dc56a8e2f004201740b584ad1d7a397c3f283f302c23f2c26d842a808b350c001807f1d1e003401b81ef00e236fc077870b079e006475f848f00da0af496d8eaf056e0aec022407195221c6202ac4a51d81011675b8f991d6900de006807f1d1e06a471780371b7e010400c95491d7d00de006807f1d1e06a471781a11d12042400c8ebf091e011401b8e5f02da3b142b28ec709ca191a022c00d00fe3a3c0d08019008a0f8c1829576808b3a3c75f848f00da3adc0d08e890116198c75d81c7059e4e0201bc07f1d1e074c0068051035238bc0d08e89021206b400c8ebf091e000c6a1803702ae1d0c2b285691d7a059476386e107e6013c0e481af008a3adc07a8150808b) (ReplayFast.packedGroup 6 0xcb40c0409d93de543429189f7013a27d43068c15083608ec13a882a813b00dc2e689fa812b025428f87032c4627ca04bc3ad11bd025601b89fb010b02144fe4037812e025401b89fc812f01d44fa409593e601842e9804681230a5c18440858ba2174c4f789f7274627d203dd3530b3501d603d80852a5a0f749bf91d500ea181c3838324810b5474048947f00ea181c3838095010a2434a6a80ae812b024403d870726fe01d4303947f090a128c7f6409180f64dfc03a8607012201844ef40918c0e1c1c7e4866e80f71c1c30380950cde040403d8075056215940088c292a3a024204ac6070e0e4ea48ea89228127099c34e4091862a42e203dc7072b9a139c82c810128fe01d403d81b92a3a07e203dc6070b361a1438391d5125d01d638389a1061e024408086950b021c1c82e8fc724fe5354ae6828f0832107c03a81d100f502462c087071f8e4dfc273830f24fe5354ae6831b0832107ca8e81d900ea01ee2f883a480c31c1c02ec06100f60172045d3bf0dc101ee3048473066209342c785f906a606641fc863680eb1824868405d80ba1824030807500f611da03ac19500ea525a042c0fb240901fe2a28bca80f7182403095dd062a14a403a86e108d6025c2a4834e80eb1b7434183a280c30184239860900ea0e6429486e10d2e0c5203ac60900c211cc235809500ea152448f821680eb14bc18a868124ad0186304848500ba1824030922d2172182403086e101f641e2030c609090a1a0490a805d0c12402c85c405d8c120eac02e8061112e1c1c1878075058e0b04053801d0cd901d6030860907561c1c3708075056a121203ac6832ce1018602e83ab0c1214a403a80610dc101d6341924080c30c3c030846f012e182411a806d87560b1c17280ab052200ea030c05d08d6025c1d5833d2b960c0c10b405d80ba4f3c8f3852d098a58d4055835a80bb0f84008831480af065430b882f12f60a1423183d707450156ac594a5031501460238b76809b1a544df404781aa11cc02389f90551011e2c48b808073016408981a5026900de01b93ff13d500de3048a310d2621dc01b89ff20a218fc1a7843f07b900de8c789f10d5a085c1758a310c26005418c89ec805f00e40128242803f2df41d44019951a18645444015877e50d2009d3e90d4e0c8c3cf87130f561c3c88a8fff297a3d8416d82f1039a138c24f94ce801b03241719612800700340018dbf002638bc0208ec301de01ec39787eb008e0182001c003002a114409e40158176000c00a8e8f008e114c79d92370905000e0018ebf008e3b040098e2f001a3b0cab487d70e5e00646df804106d100660238ec100063afcab487d30ffa1f3c3ed83f7092a003400c8ec50a360e7406a4019802a3a3c0018ebf1d863cec0744003803e136c00a8e8f006e074c0098003269a00bc08e811b0032048a00fc4db002a3a3c01b80131c5e00340268dbf0082007c02e809d1d1215947638ec3039203bca62401f9d8a136c00a8e8f006e074c00f81650496286200fcebf1d8a1374763804d002a3a3c6a18567003e014422c404d89b60054747803703a6011c0018165289605841bc8021010a20ac299804c80a34b1c705404d801a013c51d40379d7e00547478e5f009a139401b404d9cbe011c7608ebf2ad2004c717800d0fa63d2c0b940379d8e13842b28ec4802f1dac0f24015802e3b0c0238ec1092e070c00680f3095a00543f34017808e3b0400b848d1d85005e0268ec91d76070401b8ec51d8e011c760808f002638bc00180171b7e01040758e9d00aa1cac16a876d026e007200bc0131c5e3b1c0268ec900063aec028806d00ea0b5400e81db1cbe00dc762800d003e135470580171d7a015c75f406d806e3b140098e2f00da3afc00f8e0b00ae024a03acebb0382011c760808f001a3eba026c04d017901560338054809b3aec16e81c1006e3b140238ec1011e004c717804d1b7e019c02080eb00ab3e5474e404d80aa3af475d82dd00ae3afc0368ec3008e3b0404780f3009a56ba02bc451246d015601b805680a303cc761404d8fd602e201bc00d002638bc76380371b7e0104075807b0e5e1fac392875b00a23afc761801f1c1601d472f81bf00aa013203acec7003e382c76180511d7e00340098e2f006e36fc02080eb00f61c9439787eb03b60454026c091008e3b0424a83f70f9a10b4036808f0006202c16480df09563b2430d84ae806f013401b813c809b3af401b80471d82014475f8495002638bc0068ec301e6039c2568dbf0fc61ccc9608116806f004c71780751d7a01340238ec100a23afc1fb8495001a148c76180f3095a1f947e587cb0b76104c80b803680eb011c76080511d7e0fdc24a806d002638bc006800308aa3b0c6df80f3008201ec03a87250ebe1f342168ae11d760704b548eb5003a01560ec81851d1101462798126808f02f476180c31d7a011c006800300aa05dc39292491b7e01443a140559d860154747809f1d8e12440458ebf01e6011c7a284ad08a601fc6df409f81163afc02a8e8f008e004c71795db013e114c7448d951b7d027e27981d901c5022e02a8e8f1d86003404f8e89011606f4059810700060b2475d82dd05aa0b3c7648eb70be20acc289829a820f004c02a809f20f902ce247806d01e63eba04fc09f08fa011c6a180b3034e158c37040b38166))))) (q (q (q (ReplayFast.packedGroup 6 0x267a0c7c823011a51741f7860d0c824f8c3d087890342063c46741a181120234156409f813e25f40a6811b1185027e0a6809f113e046c46d418fa7ce233204fc14d0612063c4248789011a0224156821b029a0c2404f844d1179027e32d85812c8e027a0c7ca5b12ed027e385805d013d06160a6804f030a242c0a68089011a063c46881771262047c3c585c10559063e0a680d50316314c498418b80ca05320c3c04f0299060600888cc82ef02240469472829b05340c088a72c7e05da0c0c14d0022228c0c088ad030e227c044808d0316063c0c9d04727cd063e17988c5044201d445e418b829a061c44f80111146022404682ab0f163dc4a638872831300444844187875605dc30888de82ef23240a6c14d131205dc3c38821029a023c046805d138201844dc85e5089a26ca0bbc14d030e238c0c0893d0112023488e89b900ea266c99b8176830f05341d58989015a021c0ca8f6f13761a7c70381ed08d60a320c2c01111d5053634987031e4a06041d688df0e061a4c0478089011a0534304905d1072264c46e8931132e44744bb878700ba208499a41818e16060434981851072061a0c2c181030a1c6c44f41858c821a4c0c288fd0cf2228a0c2c70b031221cc1d988df0c0644c4449818511150626044808d025a50940c38a5b1179061e32083b303ea272c0ad89768303060446441858112023488b418182ee26a418588e30302270421789a905d6023c044808d07120c6449289b906460a9c15582210f0e266c410849d0bca26ca0c0c05d131105de008890682e733cc674866119f105b609c81638b6e054a0b0c4c3086e0e820abc6b923924cac324855c82ab07ac0aa415399d61b820a8c0ad0271053e4b88dad0add052e4e2812d14dd04f60a585d3027a299a0a5c14b0466052462b414b8b9e1744119813d8292244a09bc045002204b400f4045808a292c51f81358ba600ca02fc113033e017a099c32320063dea055c0ab034225ba098cfc110565434291827709764ea2095c011072d047e7b885c127cd03b6076811d8d261c0ca9840ed8e061a4c41c89c28027004c5108a1b089a2722073c5752c91004e08e801301ce289c37c942d1391039e008803701ce283400985910dc6021407682a90c2e501c38782f3043627749b08575024d03b607680130b22004401b86e3010a039c506811d0e02181c08f86130c3e19ac50f827128fd047e30386a706461c3c9d380150436217c17595bf0f5e37ec2bd40ed8026164400880370dc602140738a0d023a03b4154816d1f12287c342861f15564afa076c323077e185ca0380ed05de1c3a073c11d00261a4c2ee91fb072a52fc8f089350d121a1435786b3143e289c30f90590c9e047c5708b1f080a102c77b8eed1de6039c6ee411f9e264402009c11d0172004c08f94bf0626048c50f411f9392047400880370c42289c05c8579141a047c154812714020e3435a80130772471421a4127a9320c8c3538366823f047c10d8621144e283400980b9023a4ffc18784331402184c1df86a726ea0a1423a89c8823f28340098621144e004401b811d023e0aa49ff843321ca280208fc621144e28340088037023a185c3878126802702e42bc8621144e004401b811d110621fc4ee8221023e28340098127ac7e280208fc0b9023a52fc50f811f02471734154411f823a0e9c8b5411d822e2892055c1d10155046e22680d4822f177406a4115852e0a1a087c22b0255041e0288b9481f31aec1c740f38a322e22071c6ad0295035e1d68839226202e2042c0c3017258fc04280d7009e2aba06bc42108320cd4063822f0c75031e1d6883b12da0e7a042c0b90186031c19f860d01ae160c071951d2b7e02140798fc9090d03ce10889a081c702e406180d70c1a517c07185a081d3010c214859c81c715fc063864f14ba160c342963f066a1a5411b823d01c603a476d88b7009e099401d8033067229ec53240e984e2099c45b804f007600cc75c8d0d0ef5038e15480e90712038a074d3fd01c7013c070cbe905e62c4206bd1870171031eb1f804f1fe201d462986010b02106421080c708be30ac2268130818f3f1c2c083350d2a22e449d8ab504a9030e05c80bd817a2a0c5d580d512220dfc0c98ba2817b2a0c05dc703285902e605c8061184502e661180bb174a02e45f095f9154d02ee55380b917c20d842328c35072a10ba05cc01116b602ec5d2832308ca30d43a083bf017102ee5538b3f184502e68c78081174a00445ad858d143902ce32180af8d6e429a04ec3b30dfe07c41f581d50c9501765c3952d00ba02740cf958d0d0e365a04ec0c700b901e6027801f006604b4022405d90fa1bf402e80790a8e4c4434380d72b1a07440ca81f880f342dc2a393110d0e56348b486fd0dea14b498a95992766004403c809d01ae03840f980fd01f20e5c2db80051c8a38dc71c8d9f1c323924720808909220b2c0e684e5021d027608085470dfa4c4437a868705c614b4252809c80f3151c37e91190a8e01e437e86f481570684404407980ea129403c81330ca5029e9c18a70813b151c4a788cb2b1901e637e82311b2e1a1cac686850d120ba403a93150a8e255c30681a3279e01e423885e90b3d01e68e5854700f210841a6822f289902562e882a880ff01fc57c408580c223a201bc03713f6021404a809c813f) (ReplayFast.packedGroup 6 0x524a07cc047250d03960239228819b011c8db40c1808e3fa205bc0470e8d02d602380c08167011c42d40a5808e3e5a046c14d1ae501be3718021830a0084037808d190a542c154408d830a065c3048185004201bc03a86212a16262c3bc86fb1fce2b1c3b28915014a0f7438a406f80de02340cb80d4811b1624638406f8d2a183403a8551158900860c280210abe0614010806f0ba625e437e80110756184482886830cfa510455f850f041e1d940f983c080df06140c3802100de314c63985cd03fe00ca037c185030e30ac0108189190201bc639808d016a15e456380ad01664f9c1ab8bc2816b32040378c730af22b1c05680b327ce2f0c148924303221712059c7a51026281c2cb408d830e086c0468ac70c2200441dc8279015a109c16f86fd1c7e12149be825907823f4a046c18704360b14563406f81a62b1a010c185030e00840378c2b011a42dc283408d830e2c945fd82f3130a06246398221011a2f0c9f4941d0b9a1e943d083bd077600cc3c688270e3a1efc15792cb01ca02d430986430cca32042bc80cd0bc102361fd85cd00660974321864d01f101be0c2808d016601bc2e980d50c86174463640b38ba601bc2e880b518d90276856946c811b196c4a686210d2a035404a84030c021604612822f047a1adc32190972ba61bdc206808d1e8900860c28189030e06140108351158e035434a86ff05e900860c2802118e625e404e813f0c45027651984d11775008605b830917862c944c586ff27d217343d28033104e1adc0598c81074e47247d286f109560764309895d297602741428020831300440c38b7916b200442e985d116e24e8c5b94187aa16188430688df075a2a920c2c187185a06142ef8c74830f061c6448523185901be20d806e830f004451e8b7b09a2013c5e24185830a162464441858d262b2438188388303060424f84911e0d060678284931e1505de27894a482c3058415182a51aa1058669882a11a6505362698cea823f1b5436e83eb20d50466a54813882073f0c1aa9080815f04640eb83cd289613dc6ae409fabda013c2db409181223b6c3318ef68123197432f8ed6811f1c14883408d8a0223b2044c0d9031a55da010c19d00420582043cae315be185c573404d811a021c50b8089009a275c3698387148901360438a17011e00444eb83b103ea0132047c087142e023ca7b8a54811f0234522808914a6086c00880370cb6023c1a487a5102646742088013008a1ea42bc8087142e2ebc5058323214a19ec517408f802202345228089070e57b2046c08714b6285a044c9d7089a28ea043ca3b010e017452c408793ae0224522806114aa021c2268a52810f0eb402b882710c25264043408980c2275c52a80d3089a279c52982f3280e021e59f8a0a80a304e4026c0ad2941011e0a6804f011e053402885d107de0224046804703fe4e8c46a4047808e0234044808f18a62392023c14d009a021c023808d0806086c044805110ba023c1df93a70c26197c86582bf030102360448051029a013404380470ba20fbc2e9885d011e23740ff911127d6267a044c051029a013404380470ba20fbc2e987bf011e0bcc83a808906e2267a044c14d009a011c3df808700a20bcc83a8089011a44743c585d107de023c08f83710311021e047814d010e062c48d860100de4f1c487822d114d0146028809100a201d44904051808e217442487bf029a013478a851100a24d2c29b91ef03ba15b2028c14d011e02bc1f785cf00a2027c0cb899e813f023c629808f0206027c0cb88e48207023c0cb8188813f053404f840280a3053405783ef0b9e023c008899700a2314c99188e1013f086c04f40af811e02bc1b889bc815f023c2ff863929be23940c4817700ea267a048c14d00ca246a023c047029a02bc048858912ed02be02380d3116a02461f0808e808f011c0578103011201343c4808d223a08bc11e808f010e02444c18473128a48544624091aa3a018445a404781221e24026814d011202340819337223a004447a8061008d040e46d808f089a227a048c789009a022404688dd223a25dc0308996811f03540a6404d830a023c0d3804d0121023e047814d030a069c4cb804f061102de35d8389128102be201814c811f05340c2804f061201340478976813f02240468192811f06140a6804f061217441f78011011e0354044808d2646086c10080af016e021404f88d4816f05342e893a307dd023e0c788f6809b05340c281870612023c1d3804d0346265a026c14d009a17441f7404d829a06840c281870612023c02680870356086425f86bd0206591c2bf823d016e24da081c14d1236267c35083230d920354288858708ca40e49fb810328f6050429b8613048a4a320d5c14d030a061c184804d034e258c78b888a834f06141d381a3829a1a54794860101a906860c283a7029a061c184801111ee23f434a8f28831f0534037841b11dd02be0c2814d01aa174405983ee813f047c3c582ac811f53dc0c2404d830a2124411804d14b6023c0308091829a25dc40c8308811f05344cb8091135901360c281871092027c047814d0612021c0268993117a02b4180404d809a027a047c3b1029a0c24411808f011a1794a2e912b07de184c057899f0e163e0204fc14d06122124411808f011a027c2f2945d22560fbc309818f015e)) (q (ReplayFast.packedGroup 6 0x1b5436d869701a3054c2cc8138817b077401286970d2a1a4c00f805700b60c2c59a8221116e04dc026831700661b7436a83e9071209ac13b807f0d560c8c7bd879f0f56021465a816f06d5021634b86950d26007c09b8f7b0f3e3c643d28827192e00f401986830dba16a42d59101073e0a146da945d1926055c04282d706c646d2042c67f0db6344c6859315087217ea040ccbb02de348202dc05b004a22dc34a86930d0200f416b851d010242140428095861a0bfc47d40858dba021416f89a2810b1b546cd40818a3a015c01288b70cfe19f434986db0d2e1a04095808d1c0204e421c85991e5a515c6e88d7680b7009434a86930361015e45b80d50cfe1b6ca2b80250d2a1a4c01e859913a1009645b802500ae247c06880e325a9015e012805b01fe015c36a869304ee034c6b680030b5600cc20f80d4804b036402d80ff00ae1a5436e86d50d261b6c34b8277010a009407b81590102058a012c67d0daa1b6c340854f25aa142c3a18453004a156a047c12f0b32004a042c67d0d0650f202dc31900ae1a4c02d88b700660134042821b04fe41ac04a8cb5008602f4047891f01c712a482d408f8cfa1a0c04740bd89b61a046a3965f1a9603bc3da8d49094a2ce448f40958632015c349805b116e00cc0268085043609fc835831b0b5616a404a815d123e034405e804301a635e46c382d9039e06246c140d389ee142205eccc10952332a04ac69300b600cc02b8319116e0134042821b04fe41ac33e868307010216187867d0d06021483582711a5e16ac2d48d391a7e12a448f808f82ba0e02042c6950dba1b5436d869704fe32ec001853b0b563ef46b6808d2cca054a02dc05706321a4c18786950dba1b5436d8697009e04ac13f853b1f7a054c2db805b0115015e34186dd00ae3a9a040c6dd02be36d406d83da80af09ac13686931976099469a80430636015c26d804f006602040ae84f71ada169c6bb84ff1ae235bc07787b481031a0c8b14057916e231a009c01100ae023c34980130cf2021455480950027023c02b8013012e2a4a009c05700260d0c04080bd00ae1c0c09680d3115e02e49fa8a8281af04b405cc3bf06460d143d080938f7e02e41ea4081817a035c02b8703011e038c358918f1ef202042888013012618845d6812d0972092429b802127b62ac2049c0570d621c0c366918f011e4a5c04991f881c7021461f805d184902f60478057012e29ca05cc3bf0f5a1efc42e8f61107e038c1e9934b274e0b6c07885390339021605c808501a62ac205cc1c9035d0216042808f00ae02e404b8a608173023c0d58056810b048405e82a901721b8c2e680848243004405c8b3d01af58fc02b40bd8172023c02b93ff220a0eb454140b981ae02f405c81230aee004435194f716964fa419187a50f3e1c4c40980e1899a153206bc0bd0172004404780570d26173415480d7274e21743d093e9185d035e02b80bd0172173415480130e020efc04786130b5219ac17583d308821f0205ec6a300ea0aa430c80bd05e6005205ec0bd1526034e02b808f012d02f602b93df011f015c04782a90dbe45aa047c0110242034c06b80bd01a62cf404780d3169616443be940705e6184457440d78c060a2a069c0bd0b22188406986d700ae1a4c06b8ab081a7023c36b80e1024e034c5cd4127811e038430482a90c062f9430b85790c222bf419186a727d21e943cf88271e321c4c2f0948f096e118c29b834081c3015c36f80e122d60aa2070c61101c2180c58685790242049c57a41218dae034a070c6d700ae1a4c11085bf01a6035c54140d3a7ea015a061c22121bd023e36f94f70552015ca5f808f0c1a02e446085cd187102f630680b8812b52fc02b408f8bba025432086df00ae52fc1ca94f723f63d8c1548689260e023c30680b9153210240918b0b2592071a04ad1e100af015c06a80950172015c032804f00ad025602b804f00ea030c15480d305e6015c00880bd0d4218042c08fc70d2a01bc201809500f6086c11781bd0d92038443281b9057e2d940908b58837301bc1df8c3f06ba1af455881b9004103861e787c30f5203820dec3cf109221443d087c301c34f9c2d2944881a7015c00880c3017a0aa40378403043608dc5748b130e1e197c88a40c380ae00442c880c301a62d2c268801281a7180434a883480af0f9c55783ad037a0aa40e48c4b01a602e40708c2b0846459c621812500ae20947b88f7b03a1038606980b9155e0e1c2268c2a81a72abc0e48c4b03822fa40de82a901a60384615844d1886501c0e8cb3f175507261d689570c41071e4128bb683832abc4d4870b060a55dc0ca8c2a837b018461541b9979e22244a5406f80ba01ba0d8d525007906be02e8aa4835b4d1c207800481f34e9c9a5849f077e0c8c3e187a904260f4c1ea93e71ec203c40e180f88237046c51581af17da00445b3963f1766531c3cf87a11e321efc0d641af82360e542178ab68237046c01941ad92ca313c02e8c6326960efc8f793a7093e0f4c07881c305a2063208dcc4f02362ada0d5c3ab11bd069e1d681fc83471a14885402b8b86547c01541a184ba512caef4047808e4e020cec0471f5d065e02393c08327011c38b4167808e059a0c7c04703f5063602394ce8317011c19d4189808e5b4a0c3c0470ce9006e023801a829b011c7d8413f808e) (q (ReplayFast.packedGroup 6 0x22403f809a811317c47b34025801a355c004c5a30112002432f86631b1e16f46c1801308b60034b0a80bd0086434c87a87271b161ccc23d960a801302242d1808f05a2009413380d1001a58542d18817103e1f34397807d21a6002405e8d3f106216f469c4025811e0b442d1808904ba096c6b880251aee205c40f85bd0f9a1cbc6b69697001220c2047c5a301121a4c12b825d04b61a5c083800d2c2a1a5404a80bd01960a0c012881b103e1e5439782f92d2e403c14e80410359009645b85a30cfa1b5436d85d50bb201bc06a808f025e26943b289151a42009416985370f2e216452b40cb801a585434980cb01a317642ea80cf8d2e0ed2065c81b0f2a0bec1e7812a817b34ec1338d70812b010c87692790e5a08841be4089802609743498697198a198c08380f50b46091434a8089012a01bc90b80bd0baa2f2464c881b0d921e5442388511e321eac07c946d059e0bea05ec30920d632ea04accc7198a198c00686950dba1a4c36d86970bb2325c40b87cd1976099c65980812a46113c1638cc108f6569466140898d261444a4584c0801f19fc36d806f009e035400787e8810b173409a40838b2a346a040ccb30b2a32fa03fc00d02c2335c668829f19a9017e006827c80af16ac019405599e216ac67340518d2e1a54349801f026e01bca3185c880930144081402d859a5a9c876400d8026579c006402580aa00b2006c6950daa1a4c34b805f001a09ac13882770092009409c809f19ca339c6718cad008603ac0b7817b00fa02f467a87251f6a33b497f8361199a15c2012c05f001a09dc02480250db61a5c03f8cb100ae512c65780810651015e006827704d601fc65a805f196209c46598049004a1a5433f867d0d061b7436a86970d023b9c0da93af00ae03ec6578171198e15c404185c70b86150422782e3197e037c1c08cbd0b2a1d841b18bba81071a543498697217633042d580330236013c1da8149178d01fe02f800d009209c4012807f1a36020c02b8cfd010a345404480ef1a51022608681c520ee434a042c6970db60202041c6dd19c606cc0b5944b19f901fe02f800d0092009436e816f02ea01fc0d9944b19c101fe02f800d009205bc0758271004a1b6c34b805719fe434c392875b00fe020608981a51bcd01fe36e8697295233ec08292d880af1b7434b944b06dd0126349804d0d2e09ac34a867f0cfa1b5436d804f01aa0ed48358319062e01142e189cf011216ca006c05f1a4200340dd8049197603ac04180559976348436e86d50db61a5c040817503ae054c088811880931a4c34b80250d2a19fc33e826d04e6000c69a80491ada16ac2e38033023601542da80370b2628fa02ac6950dba1a4c019811b18aa013c6b9805b00aa11546828d6b029216545e340498daa114c1698d72801b1a4c02f8025001a01fc01680ff04da000c0248033012a015a024c02500be003403f802d0d2a19fc36a86db009e03540b294571a0a5ab4024813c80ff1a5436a8693009a011406a831b083d003602f86931a4200940068cbb005a03ac0268ff7009e1cac0b2876d1b723412006c00d0cfe19f413694ed2d5900b669086dd0daa1b6c65d808102ea00b40a9405f8cfe19f4080808500fe015c02f85a3087635b42e38a6904ca09b42528d35197635c44c38d6e80bf0404042869300fe017c06a8057091600cc04a800304ca09b469a8cbb2a9635c204ac5ab0b5235b42548d7680af015c06f407f8cfa1a0c0e9837b03da016a02fc67f0db6515c34980850202009434a867d0dba1b5406f8049134a01fc09b8d751ae2054c15c805f2a7e336468c8d05021a051c2368d6e810b09ac34983df0256009433e86dd069501fe33f86db2c21012606d80cb083d0096024867d0d0601fcafe807f04ba0092040c0811a0901fe0428049062e09ac45b802500fe32ec1328d350086033c80f86d50129033e2d184db088635b41b68d70810b009433f867d010a012434186dd019e20ec47340cf80921b540f7854f0ae10256044805a80ff012418b80250cfe09b413b947b2a76016c91b94c280b71a5436e86d50d261b6c34b816c8093016c835802500921b5403f873901a901fe012805b00920c3c45b83070db6537c0688d3505d61a54349807f012a033c6b440958d261a5c04a8b5481a3009433f826528f6004a04ac0950dba1b5434986db0d2e013409680d100250256349869716922e643538bf70029012604a8b9d12ce00942d184db0cfe003418f80ff01f6004c21e947b04d609946b88cbb19b234d46b6804906d9003633f867d0019025617f830d004a1b5404a87df116e157204ac6dd0d06443c41d80950025033e34a8693149e300a04ac0250cfe4f2ca8f809480b7016c0ae80250d060974aef40bd8d2a1a4c34b809f19c1016e012867f0cfa016c067800d81ba003202dc0250cfe19f436e869700b6040412e81f9101a037c042c4430b8d016e36a85730ae2009412e867f0cfa13cc2e340578d061b74a484025804a0bac34a86930db61a5c02b803300b6007c1858137166a02f41a487a510261e341578099010a15342088488810b02f401286950d26015c02d8317060a22dc069838904d609c45e580851a5d02f601286970d2a1a4c00f805700b60c2c59a8317060a22dc11080d307be0e2413580bd00fe021468e40d38d261a5409b803d0dba) (ReplayFast.packedGroup 6 0x12cc00187e504d23f2c69a85bb0b2a168c0078c96803f001c36e86d50db615cc71e856b01fa00740454007800e00260069620800f017c003804b004a002400f86630d2a1b543498d2902ea197c026806f019e0b4c86d8af3148d007e004805f000e009434a869700b2198c67981390a1e040a004c05f0096009400486930d2e00bc6a5801f19e604e401c81a91a76089466e401f803e1a543498136803f00240178d4b00be012c01285a3003e00e40168cf280730034b0a86950d2e04e408181a9053a014c66e402f800e198c012402d8d2a1a4c34b8041005a0d8409581f50b6d001e00680090502001c00686dd0daa0fac01280090096001c017869320d60d840748039008600fc0278c1280871a5436e86971a36013caf0804919c500fe1b082cd00ce004c0c5883307a2013c34986d5009a05ec2b9851d18d2321425c805d10c632a201cc6931a52013c6bd83d1182500be00696151a3a00bc03e872d0f3221346a2402f8d2a1a5c020803f0086339c6698d2f027200e44dd8102800f00340259615004a002434a86930d2e017c01783cf0712082c03f829d000e351416782fb0f2a1ca4807807d0082018a003c6950d2e0b3417d87950e523f64869900f00fa001c020807919ca33b429d83631f36338203fc00d2c2a019c17e87950f221ca47ec900f00fa001c0208063059a3d6403c8cf319da0d8c0c78ce119ee0154281897080f31a5c09c904b0352333c1f68cda80c71a5c669807319cd00be006800904fa017c0048695005e018c14e906b0206013caf08ce680c7017c004802f001a012cb0a869720d6013caf08ce7027206a46698053807e4624807402f80be00340259615004a0b3401782f90f2a1ca47ec80530c3900be01282cd00be086c0ee86930d2e041c0258695053a00bc29d8063192e01e47e195e1069233cc3d288130be633c403f85d92c8a094203fc0130b4616a42a68cf90822491c28e846080f31a4c02f83610255018e166869500de013c06580cf0b52300464c95171791017e00680090501012e02f801308c233140048cb500d60094166805f197e018c03c8cad0d2e04e40258cc91976003434a827d0206159414e8cb10bde32f2029c36120d5012e248818b196206a4655804b00a501e6349869700c6041c0128009196a0b340358cc501ea01e428895e100de020403f8491011e2bcc0e780c0811f002434a867f0cfa1a4c30980898b8604da03fc6930d2a01fc09b4081825a295a03fc0632bc201bc03c85110012003434a867f0cfa1a5c2e182810c261c8c1da8c9880f3017c230801280c700943318cc480bf3314012866300be331401280f500b232ac0318079001232d416682f90f261ccc05040798d2a0a741508557196d017e02f8cc508f6330c2468025001232d416686632ae5017e23d805900c61a5436d8697053a0ebc29d8cc5004a1a5c7de8cad0cc60354af040598012017a012c00d1ac232e4b0a80091a82004c02c8025024a09f4349804d00de1a5c01b800d1aae1a5433f821b008a0ed4027947b177228a42e44025801a358465c80091a82585402c800d004a1c9439480791a064b146ac4079801a355c674807f00f2134c6b1407f801a33a43ad8d170212428c6ac4059804a1c9c399872500ce003402c8ce902f205d46b18d1f1ab20b640c785651ac901e6006867f015e37ac6ac848f019a359202cc00d00b2462c66b40598d2e04e400694a70352044468f816f1a05009600686950d2e434c807807d1a66335c0208ce91aae0544081401f801200346628d4b1ac234ecb0a825f2c190026004800d0d2a1a4c34b80591ac2007c007807f017a0094110829f192e354c1798f130712300a012c00d004a585400486950d26016403f80bd21a61cb43cc82671ac21b7436d8697011e0b1c1608f1300f235ec67987b7027206a4694407f9ae2016601280090d061b740408089012a0a7402c8f1307120dcc1cf800d0d2a1a4c34b800f00f2011403f8d0319d205bc09c819f1a3d01fe34a86930d2e198c64b8c132a4634dc67283d10272067c68d4059853a01fc04d86950d261a5c022813719ca20dc02c813b1a3604440b78cfe8137003c34b86950d26007c1108c970cc6026c1b9807901a2011204dc00d001e1a4c34a8697003e088464b86630cba359c1748263006a003434a86930d2e04dca538ce8812b0224040800d00121b7436d809b07123c4c04a409b81120204006802500121a5436e86930db61a5c04d8f1306e6003c0478079008a0b1c0688663017e304c6728d3707a2380c0d48d1a81a300346748d031c0606a40b78d1e817f5a7c39787eb0086198c93c80bf2065026e040800d00121b7436d80958582023e34a8693001e2cd2044c081001a0a0a040c025001a099c0408d5704ce081c331808f053a022415a8d6919b20b3c190408f8d2a1b6c34b90c1268e1222044c6dd1345020600486830dba3a9a012c02504ce32ea012c009001e1a4c34a800d197233143318c97136a1a5c00f80f50dba1b6c1418cb30102548c11082c7058211ec7898cc306e6123465e8caf059e072c0524009804a003400482671aad0096012800d001232e46b085a31a665a7c3968283103a0342012c00d001232e46b0801301de168c36e86db0cba359c2de8d5d08b600941338d332d3e010c39390f50e66357c23d8cd7058e)))) (q (q (ReplayFast.packedGroup 6 0xf4009801f070e00bc36b898b003e2f8c3a681a6807b00445bc80850072007c1dc80ad0c2200f416182c505d60c2c138821b17f6445457d8bc2807b184400f80ad002602143df8039050a0a4c0878c810af2570c41288110912184400f80ad1316104420e84150b2e00ec10d819104f24dec4dd82eb27f62fea01cc1850dfa00be001801f107250b46394025877e1e7c3d08f190f7e4d2c75683d4803f2734012812d005e007c2938013157e01d44fc93a30a322b142318ac10b92442410d9323158500be00f804f025d007e0178ac70042004c00f801114ea2a5c5318039158a01d41c88521157e2a140618ab280730084009950d15821a8c00f8a970c320bcc00a8a850d6a4cba017c11d158d00960088a74803f007c012804f158d00b60019530804b478400fc01f003a2b1a00fc003130204bc55f401d8052004a007cc4d00ea3142006c7bb100e02dc072806b06c9002618e80d4800f1e7c3d08f190f7e2efc374400581e2070c0524003800a144400180090d2e04e436a86db005a15ca001c007001200142888003001a134c0468cf919de05cc13a826f19ca26dc6734009800e004c001845114d20014288867d0d261a04004850d09a603dc67c8cf10ab200fa004c0070026000c2288a69001a1b6c36a866b000a1a4c260857d2cbe09bc04840058006003436a86db0cd6001400180070d2a19fc33e86930012003c07b8d7319ea09bc044400f800e007413a800e803b000c003845314d21a5436e86d50d261b6c09b80f702a5003e001800708a629a422a800d0d2a1a4c09b826f01ee597c0b98ce5206233ba004c00500061a5434980090a4a13dc534803c8013000c00386950cfe19f4349801c800b000c00386950cfe19f4349800f000a002400ec03d0b8609bc6b940058006003436a86db0cd6003c688800d1ac6000c6c986950cfa1a4c340865f000a36142868a690b4e00cc09e880e800b0014007801d1a56075400380fd0d261a5c0018d93001a358c32f8107116e01dc34a8451094e037c0128137008a35cc0c182750eaa1d6400f867323a50096001867f0cfa54da00ec003001e364c0068d631a2201a40df81871b19003e0028003000e003434a86d50d261b6c007866b14d2007422a851d0aca011401c80410cbe00940178d248083003434a86931a06357409e803f8b4e00ca012c039000e00946828d0b1a1e09bc2f98d00804b1a4c34a8045027a009401985a71af900e60018007001a359c6c78d131aee34b46c480f5091e06fc13795b71a9d00be0038d291a4e348424783f30b4e09d40419688804b01a432f82d101e206fc0c98d830926011a00ec00314d2003436d86d50cd61a54349803c801f001400386db08a64cecaed8480800b00748068003000e19fc33e86d5004a001496a800f0b86110c120857104ba096c137876500b5003e00786db22261202012c003001a001c2298d5d1b12342c6c38d830302197c1688069039a011a00ec003084a4b54534801d1b2634446c884e50b4e046a00ec007084a4b5400284550daa15c400e8425000629a496a867d0daa1bbc003869304de597c0198b270d92213c38f803e803b000c0068d771a0a35d46b88d6b1aae0b440e680f50325001634985248007001c00182750026001c00e800d0daa1b6c337845508a6000c00286950cfe19f43498289026d0076002801d0006003434a867f0cfa1b5434986db0cde00942e38136804b09bc003401d800a004c00e800708a2007c26a800d0daa1b6c337801d1ab635fc33195e0803f003436a86db0cde1a543498d63005e34f2002c013003a000c003800d0d2a1b5434986db000a09bc00f8d631a7a0094228866f005f36346c086630b2a325a012cd4d0cfe19f43498d850b8e015a00fc005000e004c22a86db004a1a5c07b8139003e00b60d48488804b001c001826f0026007433f867d0d2633d42298455051201540194005800a001c34b800304de566c0888139001a19f43418381135241aa002c6db001a1b7401282c70026007400180070d2a19fc34980050ff209bc7e0947b16690096349801d009a003434a86db004a00b40178ce519d216547e08c970cc633ca017c0070d2e01cc07b801e805b001c34b8cef00e603dc69281711a110096003800304de1444009801d0cfe19f436a86930d2e11442e380330ae601cc02a4005801a339467482a500090076001802503ba0074017806f000e01dc34a8697009e0ed40168a47170a2f3409681830eb25062017c013000600bc7c2884f0e3e184c5798007004a03f400686950daa1a4c36d8697116e0354027906b007200fc020807319ea027c0aa86370b6604da01fc0071e7600fa020c3cf001a358c66f82cf1fe500fe00381dd00ee003434a867f0cfa1b5434986db08a619bc14481370306011201cc007009e09d4006867f0cfa1b5436d8d3d1e76114c337828900a100be00e8003005b1444027915d20d50076003802501fa184c36d853703aa007439180d50b66156200ec00300de1a5434b801d076a228200ec00d0dba1b6c0018007004a09d407e81d5003a0b0403786950d2e00b46b18d3d1aaa0a7c1da8b2a805b1594012c003001a013c08f401f8006001c006867d0d06419408f400f800e1a54b004003802600346ab8d7101ea002400386950d26198c00f845308aa35b46b5848f0be6) (ReplayFast.packedGroup 6 0x59540a583bf0039008e01a803100460cac14c85f6803b0074053400380aa000a04ac0ed0005024e219800281234cbc001408faa0a000a046d50d0005022e7bc800281131c0c00140878d6a000a042c6b30005020e3588002810300745ff4053803a014a03fc01d127101f600e8c0080f300745084077803a271a039c01d142901b600e8b4e80cb00745a94063803a2d32030c01d1819017e00e8b3a80bb0074580405b803a276a02bc01d1605014600e893e8057000c8c7802a809f004c026c523000501160018703211900fe8c780028053000c1c68db5199a00a201ec0031056004a01dd63f0005007600e80028073003ca90403389721a943894015801e00e2003c3230d4e37ca001c003000e1b5c013860300c5001e00783ad002a4dbc0034015875a00f401980390ace1f441d68015110d00ce1d6936e804f003c01383ad0c2202b400881b7275e12248bf892a805305dc01c40078a66001a00ac46f000d003e0ca800680130efc0494003812e000c00483e1002900260278003009a043c308803f00ae011404a8617012e003c0409025005200ec42e9499001201cc352833500ee49cc2aa8051033600ca01dc611104652ec00982851fde101c444803b03363d5a004c04d0006184401f83ab00ae011404a8617012e003c040902529321b9c0398537066a002492193cf0aaa0144019404d809e00a40228085012901161938003809e00a404b805d00ae018404a8045066a016c04380850026179c12e86bf00ee12e40d095df009a050400180f329b61a2c8a4405b80be013c0148045013a025c030809500b60204179822100ba180c23984171eca0e2c24284110192026473594b7050a19dc1534045812e018404a805f009e00a404e822100ae0194301809b008a16fc040406580ae025c0308095002a185c02780290026017c02b809700e61c3c353832301020d1c385962500ed017e008807880af025c02e807e809f025c30680130836122402f8c15046e1322019c1990c2208d44ca806c802b2b4c027807d00ae02343538065012202240418007032a508c1c380610052023c17984c7002a499c01986130a6e4e8c89385310d0e0e0a044c057011a0194003801105160244027807d0116508c04484ed0171015e59f8006805300a402b40878052021a026c029009902760148a6c806700a4019409b8052154a04bc029158d02560148ae2812300a4607408f80523292046c02917ad022e01489ae811300a4633408380522cca040c029154101fe0148ae680fb00a46534079805229fa03bc029157501ce0148a8e80cb00a456f89b100521c2c56f806380520e1ca168056809f00a402e8c80807314bc003401f81e20b4400f402981aa00e4014858907b2018c2c48011241e08140278a8680c700442c4806300ca29da033cf5f0025019601c80d480c7008400881170515017e2a192730a3a15b48ae80aa80b70e2408a40598a56001a02bcc7315a2508c02b805d1935015e62d805718061a9402d83bf00b1016e1d6819500b614dc9b7912680b70eb40ca8057180600445c186eb10ba21943d087c307aa07740d981251ef6016659f8bca80af00440fa83b302b631ca02ac0ed13c5014e003805300c22fba029c01300aa2fac029950d0b9a046a02aca950176014e54a802917e100aea86811a8007000c015405180065392024c0031071011e0018df0808b000c41a4041800623b201fc003225100f600186e0805f1ab46fe402981aa00862268006803f127c0ce400f8e1600b2003c013000e1b2c0038041000e20ac0038523126a5434381801f00421b8c0078e3d005220a40984029805e12ea007c00f17ea17345fc401f801e001c0148bf2801f00440078007007a2dc405d801e807b00f400f8045070d00be1db9344801f001c3818051001e00fc017400f800e1c0c0238051009200841df812d298e01c43d0802500d61efc28f80b907a60bcc007405180920084003870300aa015c009852300a61b3c0284057800e54340094055800e0154291801280ab008402480070e06014c009839123d2245c5188a1326a1014e01293e880a3164481a402f805e2eea025c323077e1e8a024c021007a00bc57b88d7008e001c8c780d71629011e010803d003e011c2ee8387008e00f44f0802f1466280c03a950f1471011e51b8045800e007c3018096808703c40c640418a46177a01ec11d000d00beb1f8007800600f4003400984ba1afc1a54007805e0354020802f002200e40038bf918e225fc5bb8009164608840278bc1004222ec88a870f1ffe52f417682f1039a137c24f818c80130d7c003803918e201940174007805e00e40088041009e174c2e88bf317762dc40108c6d0d420c8c1df8587000e2c741799449013a00543e087bd048a184c42587af1e32505c36483751899001e0178009043600e4008806f030a010c017869b009e174c5dd8b71077e001c9f34043805e00e402085d317e5010601780d50006254c00f403fa85a007a017c003005e321401ec609292e007a017c98b003e00bc639860d26d600f420c8889278e031a01ec01f005e31cc9b5803d0d1a160c2c280c6807b00bc8c38c72807351c4009402f802600bc00f898b00722ef40548be3034d00e6017801f1316107420a81a6805f007c0178823007232041c385790c2e1784231820e805f)) (q (ReplayFast.packedGroup 5 0x1e0028515001500167bd879f0f421eac3df8005000e01bc7bd879f000a145400984cb007e024401593d50d0a442c62e4007a2760efc09440059ef61e9c3f8879f0f560c8c0378089007e001426c86710972564400b8abd0092001a00bcf7b0f421efc3cf87ab1e3244ec038934b274e0efc0a2849f05b60f4c02183d4800b01bc20884cd009e0012003d42d18b900160448f7b0f4e1c7c3cf87f30f560c8c012808b01061a1434c80050292092441f802f09d605f40bf83bb09360784ad34005807e046c8c393d518b900063098a31000200ec30c861f17aa168c01080188003004400280010c32184c5188064800b004c00080110c32184c01f8a3101221a1c01b8b6b0a2a12e453e94fb0a6e0052000c5a900020c8c3138005077e3d8400387ad0f5e1e843e093e7002e0f4a002c013000200142bb83230c3e1864351861300362a7402984b9107a1eb4017809300b5006e030895b00ad001600093e90f4a1e7c40980e127a9000600280010c26186403e861f01460202005c03f00a5001600086190c3e01d403086130c0200143cf80230f5616048a2807f0646103403d80730016014c0428040801716a4017400582864f9a000c61f0c32000400283230f3e3dc43d580351ec1001603a93e704364c8ca638a508003000419186250c32189c3518613000a01ac2d68247001644ec01a8f710eae3dec00d9267298e138c062401b8002184c35186270c32189400280351ee24f9c10f806b0b5a091c005913b06461d5c25b8f7b05d6006cad58537002a46ac567401b837e3f6c00d8166806b1a8c3138625000201ac2d68247001644ec1df87c110be0f541e9934b05e2070c19180351ef61e7c38984e3031900d60b4819c80170efc19187ad04261ebc3d0883d10ca1f049f38f7b02164d2c1ea83d3043e070c178813f029a201425e853c800b0efc1918f610f5a1ebc3d087c107a60bac8d594c71485000630f86190c260004002807d01260172002c07500c2314c02b40018646186431386a3077e00140348001001602c4ac88fff0f5e089c3e0877308ba0f4a002c619077e0c8c31286270d4600142d48f60800b084c3d788650f821bac1ea800507a500a6014803c80630244009402d811200b200bc5770062087411180f1002e08841df83230d4e00d4035959102661eb4267883c806b03c401881c30646029405a92a90eda217442f81e50f421ebc44e401783860c8c353849f274e217442f87a1107a1ebc7bd913b02d2005a018c577077e0c8c35394bd26963dd458c95ab043a088c42e81bf01e21e847bd8fdb002f006c00b401f809652f47ff870f222a070c034801e803b) (q (ReplayFast.packedGroup 4 0x2c1dc80ad001e06da005ca4300e62794110801e80030efc7bd80710f3e1e8478c87ab0f7e4e9c9a5913b07a60f54000849f05a207340788197001a3efc3144007800a004401b806f00ee27644ea89cf007627141df941d012900160088005025a001c03780050112002c01d801d009250b45a0400b80de001c1b08005003a00c43448038800f00142698013009a002c0038361007e25c40ee806f1cfa052400a8b6f16d6430c015400b811e004a003c0050076001c0a54005805a005c005800500222e04044804914f9005e008801300160014037801900c62bb45c282f30122005c04384c7168100662e68017812201340468087171a01b40228b42802b004401d805f0292014a005c01303460242002c00b007e001400a803b067e04e4454801700322a1c02c837e80331734009808d1511005e0448029029d005619f800781120eb400780070071002e002803b0016009c546400b951a02240238387285a2f22003c68f0d120cf400a808b0aca52a2002c06f064600140038051007e014c0a486ad09721454ac487550f5a1fd40be817f107e00bc27484eb038603ac16c849b0a7e02da003c0070f3e531a003c6a7000a0c8c3d587f3000e00fc0298033029220fc01784b92b1213a41e383c5040613ac3aa85390b5e05f40bf80eb0165) (ReplayFast.packedGroup 3 0x1300021c1c026824e80030014037800100060224a1689d8800702240018001000a004401b803b000e086c00f942d1389001e01d80050002000c00380092646002c4e289c32a1e274a005c089285900260338000800f001401f8a2d097201bc52b86a5112a004401b8003000200ec5048323003e002410d80e71079000e0028001011250b403b4001800e01bc0028089000600040248a46800702240248078800300140088037000e000400180890092001401d8a04800702241df802d0006507402389e32a1e2902000c00700de0014008803714ae000401d8a088003290c0398001024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34653 : (runProg 6 (evenMask 217) (s34653,get4 s34653 0) p34653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h42 h46 h52 h64 h76 h84 h93 h95 h102 h104 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R (R Z4801 u36 36) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5640,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2803 126),Z6897,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4002 u36 36) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4951 u14 14),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5833 u45 45),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u121 Z2952 121),(R Z7273 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4302,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,Z5241,Z1210,Z1210⟩,⟨Z2232,Z6182,Z2232,Z2232⟩,⟨(R u126 Z3301 126),(R (R Z7790 u95 95) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4638 u45 45),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1393 u95 95),Z5405,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 Z2538 121),Z6614,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R (R Z4845 u36 36) u76 76),Z882,Z882⟩,⟨(R u102 Z1757 102),(R Z5679 u36 36),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2839,(R Z7058 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4058 u14 14),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1079,(R Z4989 u14 14),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5867,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R (R Z7448 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4359,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5288 u45 45),Z1235,Z1235⟩,⟨Z2276,(R Z6310 u28 28),Z2276,Z2276⟩,Z3339⟩,⟨⟨Z680,Z4695,Z680,Z680⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z5445 u36 36),(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R (R u93 Z1497 93) u95 95) u125 125)⟩,⟨(R Z2612 u116 116),(R Z6739 u95 95),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R Z4890 u76 76),Z909,Z909⟩,⟨Z1805,(R Z5702 u36 36),Z1805,Z1805⟩,⟨Z2860,(R Z7130 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z317 7),(R Z4103 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,(R (R Z5031 u14 14) u45 45),Z1124,Z1124⟩,⟨(R u121 Z2123 121),Z6002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),(R Z7591 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z493,Z4466,Z493,Z493⟩,⟨Z1296,Z5321,Z1296,Z1296⟩,⟨(R Z2426 u48 48),Z6406,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3385⟩,⟨⟨(R u7 Z713 7),Z4731,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1562,(R Z5485 u45 45),Z1562,Z1562⟩,⟨(R Z2660 u116 116),Z6810,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R (R Z4925 u14 14) u36 36),Z961,Z961⟩,⟨(R (R Z1870 u104 104) u116 116),Z5809,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2888,(R Z7218 u95 95),Z2888,Z2888⟩⟩,⟨⟨Z334,Z4243,Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5053 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z6102,Z2198,Z2198⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7724 u104 104),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4598,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1341,(R Z5360 u36 36),Z1341,Z1341⟩,⟨Z2453,(R Z6514 u104 104),Z2453,Z2453⟩,Z3446⟩,⟨⟨Z775,(R (R Z4776 u45 45) u76 76),Z775,Z775⟩,⟨Z1650,(R Z5592 u36 36),Z1650,Z1650⟩,⟨(R (R Z2740 u54 54) u61 61),Z6865,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4810 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5645,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6926,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u29 29),(R Z4961 u14 14),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z5837 u45 45),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u121 Z2957 121),(R Z7322 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4311,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,(R (R Z5250 u36 36) u45 45),Z1217,Z1217⟩,⟨Z2236,Z6202,Z2236,Z2236⟩,⟨(R u126 Z3305 126),Z7829,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4643 u45 45),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1425 84),Z5409,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2547 121),Z6650,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),(R Z4870 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1782,(R (R Z5684 u36 36) u45 45),Z1782,Z1782⟩,⟨Z2848,Z7078,Z2848,Z2848⟩⟩,⟨⟨(R u102 Z291 102),(R Z4064 u14 14),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4997 u14 14) u36 36),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z5872,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R (R Z7456 u95 95) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4423 u36 36),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u57 Z1250 57),Z5301,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2336,(R Z6330 u104 104),Z2336,Z2336⟩,Z3353⟩,⟨⟨Z689,Z4706,Z689,Z689⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5451 u36 36),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u52 Z2620 52),Z6749,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R Z4894 u76 76),Z935,Z935⟩,⟨Z1815,(R Z5706 u36 36),Z1815,Z1815⟩,⟨Z2866,(R Z7134 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z321 71),(R Z4115 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5035 u14 14) u45 45),Z1129,Z1129⟩,⟨(R Z2131 u106 106),Z6018,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7596 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z503,(R Z4480 u36 36),Z503,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5325,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2431 112),Z6426,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3422⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4739 u14 14) u36 36) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u29 29),Z5496,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2664 u116 116),Z6814,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3899 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R Z4933 u14 14),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1898 102),Z5814,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7228 u28 28),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4262,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z5196 u36 36),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z6126,Z2212,Z2212⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7737 u28 28) u95 95),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z547,Z4603,Z547,Z547⟩,⟨(R Z1364 u28 28),Z5386,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 Z2499 112),(R (R Z6534 u28 28) u95 95),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3470⟩,⟨⟨(R Z783 u48 48),(R Z4783 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1655 u95 95),(R Z5596 u36 36),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2748,Z6885,Z2748,Z2748⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4832 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5649,Z1712,Z1712⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6997 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4034 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1054 93),(R Z4965 u14 14),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1986 7),Z5857,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7416,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4324 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z5256 u36 36),Z1222,Z1222⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u93 Z631 93),Z4675,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1433,Z5413,Z1433,Z1433⟩,⟨Z2560,Z6690,Z2560,Z2560⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z4875 u76 76),Z897,Z897⟩,⟨(R Z1790 u36 36),(R Z5694 u36 36),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2852,Z7100,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4074 u14 14) u36 36),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1103,(R (R Z5001 u14 14) u36 36),Z1103,Z1103⟩,⟨(R (R Z2054 u38 38) u48 48),Z5970,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u121 Z3046 121),(R Z7527 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z472,Z4447,Z472,Z472⟩,⟨(R u121 Z1270 121),Z5306,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6354,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3372⟩,⟨⟨(R Z700 u110 110),Z4714,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1541 126),Z5475,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,(R Z6755 u95 95),Z2632,Z2632⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R Z4898 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1848,(R Z5793 u45 45),Z1848,Z1848⟩,⟨Z2873,(R Z7144 u95 95),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z326 71),Z4203,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5045 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6046,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R Z3121 u116 116),(R Z7624 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z517,(R Z4494 u36 36),Z517,Z517⟩,⟨Z1325,Z5348,Z1325,Z1325⟩,⟨(R u112 Z2435 112),Z6450,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3428⟩,⟨⟨(R u71 Z733 71),(R (R Z4746 u14 14) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z5501,Z1614,Z1614⟩,⟨(R u52 Z2671 52),(R (R Z6839 u28 28) u95 95),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3974 u14 14) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4939 u14 14),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1903 102),(R Z5825 u45 45),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2940 57),(R Z7251 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4278,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1196,Z5204,Z1196,Z1196⟩,⟨Z2219,Z6142,Z2219,Z2219⟩,⟨(R (R Z3259 u95 95) u125 125),(R Z7753 u28 28),(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨Z553,Z4618,Z553,Z553⟩,⟨Z1370,(R Z5391 u45 45),Z1370,Z1370⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),(R (R Z6550 u28 28) u104 104),(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,Z3489⟩,⟨⟨Z798,(R Z4790 u76 76),Z798,Z798⟩,⟨Z1659,Z5623,Z1659,Z1659⟩,⟨Z2761,Z6889,Z2761,Z2761⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3794,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R Z4840 u36 36) u76 76),Z859,Z859⟩,⟨(R u102 Z1744 102),(R Z5675 u36 36),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2830,(R Z7043 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z247,(R Z4042 u76 76),Z247,Z247⟩,⟨(R u93 Z1067 93),(R Z4985 u14 14),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1993 7),Z5861,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7443,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4346,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),Z5283,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u42 Z2258 42),(R Z6254 u28 28),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3328⟩,⟨⟨(R u93 Z641 93),Z4686,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1481 93),Z5417,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2607 u116 116),Z6733,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R (R Z4880 u45 45) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1796,(R Z5698 u36 36),Z1796,Z1796⟩,⟨Z2856,(R Z7118 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z309 7),(R Z4097 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R Z5026 u14 14),Z1114,Z1114⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5986,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z3056 121),Z7587,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4460,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u121 Z1277 121),Z5312,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2418,Z6374,Z2418,Z2418⟩,Z3378⟩,⟨⟨(R Z704 u110 110),Z4723,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1546 126),Z5480,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2656,(R Z6783 u28 28),Z2656,Z2656⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R Z4903 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1866 u104 104),Z5804,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2877,Z7198,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z330 71),(R Z4222 u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5049 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6062 u28 28),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3203 126),(R Z7693 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z532,(R Z4503 u36 36),Z532,Z532⟩,⟨Z1337,(R (R Z5355 u36 36) u45 45),Z1337,Z1337⟩,⟨Z2440,(R Z6498 u95 95),Z2440,Z2440⟩,Z3439⟩,⟨⟨(R u71 Z746 71),(R (R Z4750 u14 14) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5506,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 (R (R Z2691 u20 20) u36 36) 52),(R Z6844 u28 28),(R u52 (R (R Z2691 u20 20) u36 36) 52),(R u52 (R (R Z2691 u20 20) u36 36) 52)⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3990 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),(R Z4947 u14 14),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1956 102),(R Z5829 u45 45),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z2947 57),(R Z7256 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4295,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),Z5220,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2225,Z6166,Z2225,Z2225⟩,⟨(R u126 Z3291 126),(R Z7763 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z561,(R Z4628 u45 45),Z561,Z561⟩,⟨(R Z1389 u95 95),(R Z5395 u45 45),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 Z2512 57),(R Z6574 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3501⟩,⟨⟨(R Z805 u76 76),(R Z4795 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1675 1),(R Z5629 u45 45),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2769 u125 125),Z6893,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3753,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R Z4805 u45 45) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z5641,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6898,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4003 u36 36) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4954 u14 14) u36 36),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5834 u45 45),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z2953 121),Z7274,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4303,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1212,Z5244,Z1212,Z1212⟩,⟨Z2233,Z6190,Z2233,Z2233⟩,⟨(R u126 (R u112 Z3302 112) 126),(R Z7795 u95 95),(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4639 u45 45),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1421,Z5406,Z1421,Z1421⟩,⟨(R u121 Z2541 121),(R Z6634 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R (R Z4846 u36 36) u76 76),Z884,Z884⟩,⟨(R Z1762 u106 106),(R (R Z5681 u36 36) u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2840,Z7069,Z2840,Z2840⟩⟩,⟨⟨(R u102 Z286 102),(R Z4059 u14 14),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1082,(R (R Z4993 u14 14) u36 36),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z5868,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z7449 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4362,Z436,Z436⟩,⟨(R u57 Z1239 57),(R Z5289 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2285 112),(R Z6314 u95 95),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3341⟩,⟨⟨Z681,Z4699,Z681,Z681⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5446 u36 36) u45 45),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2613,Z6741,Z2613,Z2613⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R Z4891 u76 76),Z915,Z915⟩,⟨Z1808,(R Z5703 u36 36),Z1808,Z1808⟩,⟨Z2862,(R Z7131 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z318 71),(R Z4107 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R (R Z5032 u14 14) u45 45),Z1126,Z1126⟩,⟨(R u121 Z2125 121),Z6006,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3069,(R (R Z7592 u28 28) u104 104),Z3069,Z3069⟩⟩,⟨⟨Z497,(R Z4477 u36 36),Z497,Z497⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5322,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2428 112),(R Z6410 u28 28),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3386⟩,⟨⟨(R u7 Z714 7),(R (R Z4734 u14 14) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1563,(R Z5486 u45 45),Z1563,Z1563⟩,⟨(R Z2661 u116 116),Z6811,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R (R Z4929 u14 14) u45 45),Z969,Z969⟩,⟨Z1871,Z5810,Z1871,Z1871⟩,⟨(R u52 Z2897 52),Z7220,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4247,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5054 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2202,Z6110,Z2202,Z2202⟩,⟨Z3211,Z7729,Z3211,Z3211⟩⟩,⟨⟨(R Z543 u76 76),Z4599,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1358,(R Z5361 u36 36),Z1358,Z1358⟩,⟨(R u112 Z2486 112),Z6518,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3447⟩,⟨⟨(R Z779 u14 14),(R Z4778 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1652,(R Z5593 u36 36),Z1652,Z1652⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6877 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R Z4811 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5646,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2813 126),(R Z6961 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4027 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1050,(R Z4962 u14 14),Z1050,Z1050⟩,⟨Z1977,Z5854,Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z7358 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4319,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),(R Z5253 u36 36),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7831,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨Z626,(R Z4644 u45 45),Z626,Z626⟩,⟨Z1427,Z5410,Z1427,Z1427⟩,⟨(R u121 Z2548 121),(R Z6654 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R Z4871 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1787 u36 36),(R (R Z5685 u36 36) u45 45),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2849,Z7081,Z2849,Z2849⟩⟩,⟨⟨(R u102 Z292 102),(R Z4070 u14 14),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4998 u14 14) u36 36),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z5954,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z7460 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u42 Z455 42),Z4434,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R Z1256 u29 29),Z5302,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2339,Z6334,Z2339,Z2339⟩,Z3355⟩,⟨⟨Z690,Z4707,Z690,Z690⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5452 u36 36),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u52 Z2623 52),Z6751,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z4895 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1816,(R Z5707 u36 36),Z1816,Z1816⟩,⟨Z2868,(R Z7136 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z322 71),(R Z4118 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5042 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6026,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R Z3118 u116 116),(R Z7604 u95 95),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z512,(R (R Z4482 u36 36) u45 45),Z512,Z512⟩,⟨Z1316,(R Z5340 u36 36),Z1316,Z1316⟩,⟨(R u112 Z2432 112),(R Z6430 u104 104),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3424⟩,⟨⟨(R u7 Z722 7),(R (R Z4742 u14 14) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1578,Z5497,Z1578,Z1578⟩,⟨Z2665,Z6815,Z2665,Z2665⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4934 u14 14),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1899 102),Z5815,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2926 u116 116),(R (R Z7248 u28 28) u95 95),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4263,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5200 u45 45),Z1182,Z1182⟩,⟨Z2213,(R Z6130 u28 28),Z2213,Z2213⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7744 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z548,Z4609,Z548,Z548⟩,⟨(R Z1365 u28 28),Z5387,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),(R Z6538 u28 28),(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,Z3471⟩,⟨⟨Z787,(R Z4784 u76 76),Z787,Z787⟩,⟨(R Z1656 u95 95),Z5619,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2755,Z6886,Z2755,Z2755⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4833 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5650,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2825,Z7038,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4035 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1058 93),(R (R Z4979 u14 14) u36 36),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1987 7),Z5858,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7418 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4334,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,(R Z5257 u36 36),Z1223,Z1223⟩,⟨(R u42 Z2245 42),Z6230,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3321⟩,⟨⟨Z632,Z4679,Z632,Z632⟩,⟨(R u84 Z1435 84),Z5414,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u52 Z2564 52),Z6698,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z901 84),(R (R Z4877 u45 45) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,(R Z5695 u36 36),Z1791,Z1791⟩,⟨Z2853,Z7104,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z304 7),(R Z4086 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R Z5021 u14 14) u45 45),Z1105,Z1105⟩,⟨(R (R Z2055 u36 36) u48 48),Z5974,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u121 Z3047 121),(R Z7530 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z483,Z4450,Z483,Z483⟩,⟨(R u121 Z1271 121),Z5308,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6358,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3373⟩,⟨⟨(R Z701 u110 110),Z4715,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1542 126),Z5476,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2651,Z6757,Z2651,Z2651⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z4899 u76 76),Z943,Z943⟩,⟨Z1853,(R Z5794 u45 45),Z1853,Z1853⟩,⟨Z2874,Z7189,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z327 71),(R Z4206 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5046 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6050,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R Z3123 u116 116),Z7629,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z518,(R Z4498 u36 36),Z518,Z518⟩,⟨Z1326,Z5349,Z1326,Z1326⟩,⟨(R u112 Z2437 112),(R Z6474 u104 104),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3430⟩,⟨⟨(R u71 Z736 71),(R (R Z4747 u14 14) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5502,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2677 52),(R Z6840 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3975 u14 14) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4940 u14 14) u36 36),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1905 102),(R Z5826 u45 45),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2941 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4282 u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z5206,Z1197,Z1197⟩,⟨Z2220,(R Z6150 u104 104),Z2220,Z2220⟩,⟨(R (R Z3260 u95 95) u125 125),(R Z7758 u28 28),(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨Z555,Z4619,Z555,Z555⟩,⟨Z1375,(R Z5392 u45 45),Z1375,Z1375⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),(R Z6554 u28 28),(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,Z3491⟩,⟨⟨(R u112 Z799 112),(R (R Z4791 u45 45) u76 76),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u1 Z1663 1),(R Z5626 u45 45),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2764,Z6890,Z2764,Z2764⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R (R Z4841 u36 36) u45 45) u76 76),Z864,Z864⟩,⟨(R u102 Z1750 102),(R Z5676 u36 36),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2832,Z7046,Z2832,Z2832⟩⟩,⟨⟨(R Z268 u14 14),(R Z4046 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1072,(R Z4986 u14 14),Z1072,Z1072⟩,⟨(R u7 Z1995 7),Z5862,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R (R Z7444 u28 28) u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4347,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z5284,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2267 u36 36) u48 48),Z6294,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,Z3333⟩,⟨⟨(R u93 Z644 93),Z4687,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1490 93),(R Z5431 u36 36),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2608 u116 116),Z6735,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z905 84),(R (R Z4881 u45 45) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1797,(R Z5699 u36 36),Z1797,Z1797⟩,⟨Z2857,Z7127,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z314 7),(R Z4098 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R Z5027 u14 14),Z1118,Z1118⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5990 u28 28),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z3057 121),(R (R Z7588 u28 28) u95 95),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4462,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5314,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2420,(R Z6382 u104 104),Z2420,Z2420⟩,Z3380⟩,⟨⟨Z705,Z4726,Z705,Z705⟩,⟨Z1558,(R Z5482 u45 45),Z1558,Z1558⟩,⟨Z2657,Z6789,Z2657,Z2657⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R Z4921 u14 14),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5805,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2878,Z7202,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),(R Z4223 u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5050 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z6066 u95 95),Z2189,Z2189⟩,⟨(R u126 Z3204 126),(R Z7696 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z535,(R Z4506 u36 36),Z535,Z535⟩,⟨Z1338,(R Z5357 u36 36),Z1338,Z1338⟩,⟨Z2443,Z6502,Z2443,Z2443⟩,Z3441⟩,⟨⟨(R u71 Z749 71),(R Z4771 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1643,Z5507,Z1643,Z1643⟩,⟨(R u52 (R (R Z2692 u20 20) u36 36) 52),(R Z6845 u28 28),(R u52 (R (R Z2692 u20 20) u36 36) 52),(R u52 (R (R Z2692 u20 20) u36 36) 52)⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3997 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4948 u14 14),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1957 102),(R Z5830 u45 45),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7258 u95 95),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4298,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),Z5221,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2226,Z6170,Z2226,Z2226⟩,⟨(R u126 Z3292 126),(R Z7765 u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z564,(R Z4631 u45 45),Z564,Z564⟩,⟨(R Z1390 u95 95),(R Z5396 u45 45),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u57 Z2518 57),(R (R Z6582 u95 95) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3503⟩,⟨⟨Z811,(R Z4796 u76 76),Z811,Z811⟩,⟨(R u1 Z1677 1),(R Z5630 u45 45),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2770 u125 125),Z6894,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z4807 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),Z5642,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2807 126),Z6900,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4014 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1023,(R (R Z4958 u14 14) u45 45),Z1023,Z1023⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z5835 u45 45),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u121 Z2955 121),Z7275,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4306,Z387,Z387⟩,⟨(R u84 Z1213 84),Z5245,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2234,(R Z6194 u28 28),Z2234,Z2234⟩,⟨(R u126 Z3303 126),(R Z7824 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4641 u45 45),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u84 Z1422 84),Z5407,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2542 121),Z6638,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),(R (R Z4847 u36 36) u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,(R (R Z5682 u36 36) u45 45),Z1765,Z1765⟩,⟨Z2842,(R Z7072 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u102 Z288 102),(R Z4062 u14 14),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1088,(R (R (R Z4994 u14 14) u36 36) u45 45),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5869,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),(R Z7450 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,Z4363,Z440,Z440⟩,⟨(R u57 Z1244 57),(R Z5290 u45 45),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6318,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3351⟩,⟨⟨Z683,Z4702,Z683,Z683⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z5448 u36 36),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u52 Z2617 52),Z6744,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z4892 u76 76),Z917,Z917⟩,⟨Z1813,(R Z5704 u36 36),Z1813,Z1813⟩,⟨Z2863,(R (R Z7132 u28 28) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z319 71),(R Z4111 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,(R (R Z5033 u14 14) u45 45),Z1127,Z1127⟩,⟨(R u121 Z2126 121),(R Z6010 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R Z7593 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z499,(R Z4478 u36 36),Z499,Z499⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5323,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2429 112),(R Z6414 u95 95),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3388⟩,⟨⟨(R u7 Z716 7),(R (R Z4736 u14 14) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1571,(R Z5487 u45 45),Z1571,Z1571⟩,⟨(R Z2662 u116 116),Z6812,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u84 Z997 84),(R Z4931 u14 14),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1893 u38 38) u45 45),Z5811,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7222 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4251,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5055 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z6114,Z2207,Z2207⟩,⟨Z3231,(R (R Z7733 u28 28) u95 95),Z3231,Z3231⟩⟩,⟨⟨(R Z544 u76 76),Z4601,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1362 u28 28),(R Z5362 u36 36),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u112 Z2487 112),Z6522,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3449⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4781 u76 76),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1653 u95 95),(R Z5594 u36 36),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6880,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R (R Z4826 u36 36) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5647,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6964,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1051 93),(R Z4963 u14 14),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1981 7),Z5855,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7398,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R Z5254 u36 36),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,⟨Z3317,Z7839,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z628 93),(R Z4646 u45 45),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1429 84),Z5411,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2550 121),(R Z6674 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),(R Z4873 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1788 u36 36),(R (R Z5686 u36 36) u45 45),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2850,(R Z7085 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u102 Z293 102),(R Z4071 u14 14),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4999 u14 14) u36 36),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z5958,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u57 Z3034 57),(R Z7482 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4438 u45 45),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1265 121),Z5304,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6346,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3357⟩,⟨⟨Z692,Z4711,Z692,Z692⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5453 u36 36),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2626,Z6753,Z2626,Z2626⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z4896 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1817,(R Z5790 u45 45),Z1817,Z1817⟩,⟨Z2869,(R Z7137 u95 95),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z324 71),Z4191,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z5043 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6030,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R Z3119 u116 116),(R Z7613 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z514,(R (R Z4484 u36 36) u45 45),Z514,Z514⟩,⟨Z1317,Z5346,Z1317,Z1317⟩,⟨(R u112 Z2433 112),Z6434,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3425⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4743 u14 14) u45 45) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u29 29),Z5498,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u52 Z2667 52),Z6817,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4935 u14 14),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1900 102),(R Z5823 u45 45),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2928 u104 104),(R Z7249 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4266 u36 36),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,Z5202,Z1184,Z1184⟩,⟨Z2215,(R Z6134 u95 95),Z2215,Z2215⟩,⟨Z3254,(R Z7747 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z550,Z4610,Z550,Z550⟩,⟨(R Z1366 u28 28),Z5388,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),(R Z6542 u28 28),(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,Z3472⟩,⟨⟨(R u112 Z788 112),(R Z4786 u76 76),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1657 u95 95),Z5620,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2757,Z6887,Z2757,Z2757⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4835 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1739 102),(R (R Z5672 u36 36) u45 45),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2826,Z7040,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4037 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1060 93),(R Z4982 u14 14),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1990 7),Z5859,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7435 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4338 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R Z5277 u45 45),Z1224,Z1224⟩,⟨(R u42 Z2246 42),Z6234,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3322⟩,⟨⟨(R u93 Z635 93),Z4682,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1438 84),Z5415,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u52 Z2576 52),Z6713,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z902 84),(R (R Z4878 u45 45) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1793,(R Z5696 u36 36),Z1793,Z1793⟩,⟨Z2854,Z7106,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4091 u14 14) u45 45),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z5023 u14 14),Z1108,Z1108⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z5978,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u121 Z3048 121),(R Z7568 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4451,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5310,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2347 u125 125),(R Z6362 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3375⟩,⟨⟨(R Z702 u110 110),Z4721,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1544 126),Z5478,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2652,Z6760,Z2652,Z2652⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R Z4901 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1859,(R Z5795 u45 45),Z1859,Z1859⟩,⟨Z2875,(R Z7192 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z328 71),(R Z4207 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5047 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u42 Z2151 42),Z6054,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3200 126),(R Z7648 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z519,(R Z4501 u36 36),Z519,Z519⟩,⟨Z1328,Z5350,Z1328,Z1328⟩,⟨Z2438,Z6478,Z2438,Z2438⟩,Z3433⟩,⟨⟨(R u71 Z740 71),(R (R Z4748 u14 14) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5503,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 (R (R Z2689 u20 20) u36 36) 52),(R Z6841 u28 28),(R u52 (R (R Z2689 u20 20) u36 36) 52),(R u52 (R (R Z2689 u20 20) u36 36) 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3986 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z4944 u14 14) u45 45),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1914,(R Z5827 u45 45),Z1914,Z1914⟩,⟨(R u57 Z2945 57),(R Z7253 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4283 u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1198,(R Z5210 u36 36),Z1198,Z1198⟩,⟨Z2222,Z6154,Z2222,Z2222⟩,⟨(R (R Z3261 u95 95) u125 125),(R (R Z7759 u28 28) u104 104),(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨Z557,(R Z4626 u45 45),Z557,Z557⟩,⟨Z1376,(R Z5393 u45 45),Z1376,Z1376⟩,⟨Z2507,(R Z6558 u28 28),Z2507,Z2507⟩,Z3498⟩,⟨⟨(R u112 Z800 112),(R Z4793 u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u1 Z1666 1),(R Z5627 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2766 u125 125),(R Z6891 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z873,(R (R Z4843 u36 36) u76 76),Z873,Z873⟩,⟨(R u102 Z1751 102),(R Z5677 u36 36),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2834,Z7049,Z2834,Z2834⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4054 u14 14),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1076,(R Z4987 u14 14),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5864,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7445 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4350,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,(R Z5286 u45 45),Z1228,Z1228⟩,⟨(R u112 Z2273 112),Z6298,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3335⟩,⟨⟨Z647,Z4690,Z647,Z647⟩,⟨(R (R (R u93 Z1495 93) u95 95) u125 125),Z5437,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R (R u93 Z1495 93) u95 95) u125 125)⟩,⟨(R Z2610 u116 116),Z6737,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3555⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨(R u84 Z906 84),(R (R Z4882 u45 45) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1799,(R Z5700 u36 36),Z1799,Z1799⟩,⟨Z2858,(R (R Z7128 u28 28) u95 95),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z315 7),(R Z4099 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1119,(R Z5028 u14 14),Z1119,Z1119⟩,⟨(R u57 Z2097 57),(R Z5994 u95 95),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3058 121),(R Z7589 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z491 u106 106),Z4463,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5315 u36 36),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6386,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3382⟩,⟨⟨(R u7 Z707 7),Z4727,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,(R Z5483 u45 45),Z1559,Z1559⟩,⟨Z2658,Z6807,Z2658,Z2658⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z4922 u14 14),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1868 u116 116),Z5806,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2884 52),Z7208,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4231,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5051 u14 14),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z6082 u104 104),Z2194,Z2194⟩,⟨(R u126 Z3206 126),Z7717,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z538,(R Z4510 u36 36),Z538,Z538⟩,⟨Z1339,(R Z5358 u36 36),Z1339,Z1339⟩,⟨Z2444,Z6506,Z2444,Z2444⟩,Z3443⟩,⟨⟨Z758,(R (R Z4772 u36 36) u76 76),Z758,Z758⟩,⟨Z1646,(R Z5589 u36 36),Z1646,Z1646⟩,⟨Z2719,(R Z6847 u28 28),Z2719,Z2719⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3998 u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4949 u14 14),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1960 102),(R Z5831 u45 45),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2949 121),(R Z7261 u95 95),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4299,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1208 u20 20),(R Z5235 u36 36),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2228,Z6174,Z2228,Z2228⟩,⟨(R u126 (R u112 Z3293 112) 126),(R Z7775 u95 95),(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4635 u45 45),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1391,Z5403,Z1391,Z1391⟩,⟨(R u57 Z2522 57),Z6602,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3505⟩,⟨⟨(R u1 Z814 1),(R Z4797 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5631 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2771 u125 125),Z6895,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4808 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5644,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2809 126),Z6920,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z194,(R (R Z4018 u45 45) u76 76),Z194,Z194⟩,⟨(R Z1044 u29 29),(R Z4960 u14 14),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5836 u45 45),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2956 121),Z7277,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4307,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R Z5249 u36 36),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2235,(R Z6198 u95 95),Z2235,Z2235⟩,⟨(R u126 (R u112 Z3304 112) 126),(R Z7826 u104 104),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨(R (R (R Z623 u14 14) u29 29) u45 45),(R Z4642 u45 45),(R (R (R Z623 u14 14) u29 29) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45)⟩,⟨Z1424,Z5408,Z1424,Z1424⟩,⟨(R u121 Z2544 121),Z6642,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R (R Z4848 u36 36) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1779,(R (R Z5683 u36 36) u45 45),Z1779,Z1779⟩,⟨Z2843,Z7075,Z2843,Z2843⟩⟩,⟨⟨(R u102 Z289 102),(R Z4063 u14 14),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1097 u30 30),(R (R Z4996 u14 14) u36 36),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),Z5871,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),(R Z7452 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u42 Z444 42),(R Z4422 u36 36),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u57 Z1245 57),(R Z5291 u45 45),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2332,Z6322,Z2332,Z2332⟩,Z3352⟩,⟨⟨Z686,Z4703,Z686,Z686⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5449 u36 36),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u52 Z2619 52),Z6747,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z4893 u76 76),Z932,Z932⟩,⟨Z1814,(R Z5705 u36 36),Z1814,Z1814⟩,⟨Z2864,(R Z7133 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z320 71),(R Z4114 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,(R (R Z5034 u14 14) u45 45),Z1128,Z1128⟩,⟨(R u121 Z2128 121),Z6014,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u52 Z3079 52),(R Z7594 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z500,(R Z4479 u36 36),Z500,Z500⟩,⟨(R (R Z1312 u28 28) u58 58),Z5324,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u112 Z2430 112),Z6422,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3390⟩,⟨⟨(R u7 Z719 7),(R (R Z4738 u14 14) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1572,Z5494,Z1572,Z1572⟩,⟨(R Z2663 u116 116),(R Z6813 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3895 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R Z4932 u14 14),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1897 u45 45),Z5812,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2913,Z7223,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z337 7),Z4254,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5056 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,Z6118,Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7734 u28 28) u95 95),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z545,Z4602,Z545,Z545⟩,⟨(R Z1363 u28 28),Z5385,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 Z2490 112),Z6530,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3469⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4782 u76 76),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R Z1654 u95 95),(R Z5595 u36 36),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6884,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4829 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5648,Z1706,Z1706⟩,⟨(R u126 Z2816 126),Z6968,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4031 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R Z4964 u14 14),Z1053,Z1053⟩,⟨(R u7 Z1984 7),Z5856,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z7413 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4323 u36 36),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),(R Z5255 u36 36),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2241,(R Z6214 u104 104),Z2241,Z2241⟩,⟨Z3318,(R Z7845 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z629,(R Z4648 u45 45),Z629,Z629⟩,⟨(R u84 Z1431 84),Z5412,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2551 121),(R Z6686 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3822,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z894 84),(R Z4874 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1789 u36 36),(R Z5693 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2851,(R Z7097 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z294,(R (R Z4073 u14 14) u36 36),Z294,Z294⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5000 u14 14) u36 36),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5962,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u121 Z3045 121),(R Z7491 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u42 Z460 42),Z4446,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5305,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6350,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3359⟩,⟨⟨Z695,Z4713,Z695,Z695⟩,⟨(R u126 Z1539 126),(R Z5473 u45 45),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2629,(R Z6754 u28 28),Z2629,Z2629⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R Z4897 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1846,(R Z5791 u45 45),Z1846,Z1846⟩,⟨Z2872,(R (R Z7140 u95 95) u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z325 71),Z4195,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R Z5044 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6034,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3120,Z7615,Z3120,Z3120⟩⟩,⟨⟨Z515,(R Z4490 u36 36),Z515,Z515⟩,⟨Z1322,Z5347,Z1322,Z1322⟩,⟨(R u112 Z2434 112),Z6446,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3427⟩,⟨⟨(R u7 Z725 7),(R (R Z4745 u14 14) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5500,Z1606,Z1606⟩,⟨(R u52 Z2668 52),(R Z6834 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4937 u14 14),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1902 102),(R Z5824 u45 45),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7250 u28 28),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4267 u36 36),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1191,Z5203,Z1191,Z1191⟩,⟨Z2217,Z6138,Z2217,Z2217⟩,⟨(R Z3258 u125 125),(R Z7750 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z551,Z4614,Z551,Z551⟩,⟨Z1369,Z5389,Z1369,Z1369⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6546 u28 28),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3475⟩,⟨⟨(R u112 Z794 112),(R (R Z4787 u36 36) u76 76),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1658,Z5622,Z1658,Z1658⟩,⟨Z2758,Z6888,Z2758,Z2758⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3793,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4836 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,(R Z5674 u36 36),Z1741,Z1741⟩,⟨Z2827,Z7042,Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4038 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1064 93),(R (R Z4983 u14 14) u45 45),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1992 7),Z5860,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7439 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4340 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z5282,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2252,Z6250,Z2252,Z2252⟩,Z3326⟩,⟨⟨(R u93 Z637 93),Z4683,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1443 u76 76),Z5416,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6731,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),(R (R Z4879 u45 45) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1794,(R Z5697 u36 36),Z1794,Z1794⟩,⟨Z2855,(R Z7108 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4092 u14 14) u45 45),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,(R Z5024 u14 14),Z1112,Z1112⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨(R u121 Z3055 121),(R Z7578 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4458,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u121 Z1276 121),Z5311,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R Z6366 u95 95),Z2401,Z2401⟩,Z3376⟩,⟨⟨(R Z703 u110 110),Z4722,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1545 126),Z5479,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2655,Z6780,Z2655,Z2655⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z4902 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5802,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2876,Z7195,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z329 71),(R Z4221 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5048 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6058,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3201 126),(R (R Z7692 u28 28) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z531,(R Z4502 u36 36),Z531,Z531⟩,⟨Z1336,(R Z5354 u36 36),Z1336,Z1336⟩,⟨Z2439,(R Z6494 u28 28),Z2439,Z2439⟩,Z3437⟩,⟨⟨(R u71 Z742 71),(R (R Z4749 u14 14) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5504,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 (R (R Z2690 u20 20) u36 36) 52),(R (R Z6843 u28 28) u104 104),(R u52 (R (R Z2690 u20 20) u36 36) 52),(R u52 (R (R Z2690 u20 20) u36 36) 52)⟩,Z3651⟩⟩,⟨⟨⟨Z141,(R Z3988 u76 76),Z141,Z141⟩,⟨(R u84 Z1013 84),(R Z4946 u14 14),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1923,(R Z5828 u45 45),Z1923,Z1923⟩,⟨(R u57 Z2946 57),(R Z7254 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4291,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R Z5214 u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2224,Z6158,Z2224,Z2224⟩,⟨(R (R Z3263 u95 95) u125 125),(R (R Z7762 u28 28) u104 104),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z559,(R Z4627 u45 45),Z559,Z559⟩,⟨(R Z1388 u95 95),(R Z5394 u45 45),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u57 Z2509 57),(R Z6566 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3500⟩,⟨⟨(R u112 Z804 112),(R Z4794 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u1 Z1672 1),(R Z5628 u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2767 u125 125),(R Z6892 u95 95),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z881,(R (R Z4844 u36 36) u76 76),Z881,Z881⟩,⟨Z1754,(R Z5678 u36 36),Z1754,Z1754⟩,⟨Z2836,Z7052,Z2836,Z2836⟩⟩,⟨⟨(R Z270 u38 38),(R Z4055 u14 14),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1077,(R Z4988 u14 14),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z5866,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R Z7446 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4358,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,(R Z5287 u45 45),Z1232,Z1232⟩,⟨(R u112 Z2274 112),Z6306,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3337⟩,⟨⟨Z679,Z4691,Z679,Z679⟩,⟨(R (R (R u93 Z1496 93) u95 95) u125 125),Z5440,(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R (R u93 Z1496 93) u95 95) u125 125)⟩,⟨Z2611,(R Z6738 u28 28),Z2611,Z2611⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R Z4889 u76 76),Z908,Z908⟩,⟨Z1803,(R Z5701 u36 36),Z1803,Z1803⟩,⟨Z2859,(R Z7129 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z316 7),(R Z4102 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1121,(R (R Z5030 u14 14) u45 45),Z1121,Z1121⟩,⟨(R u121 Z2121 121),Z5998,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),(R Z7590 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4465,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1288,(R Z5319 u45 45),Z1288,Z1288⟩,⟨(R (R Z2425 u45 45) u48 48),Z6398,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3384⟩,⟨⟨(R u7 Z710 7),Z4730,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R Z5484 u45 45),Z1560,Z1560⟩,⟨Z2659,(R Z6808 u28 28),Z2659,Z2659⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z4924 u14 14),Z958,Z958⟩,⟨(R (R Z1869 u104 104) u116 116),Z5808,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u52 Z2885 52),(R Z7217 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4235,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5052 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z6086,Z2196,Z2196⟩,⟨(R u126 Z3208 126),(R Z7723 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4590 u45 45),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1340,(R Z5359 u36 36),Z1340,Z1340⟩,⟨Z2446,Z6510,Z2446,Z2446⟩,Z3445⟩,⟨⟨Z764,(R Z4775 u76 76),Z764,Z764⟩,⟨Z1649,(R (R Z5590 u36 36) u45 45),Z1649,Z1649⟩,⟨Z2735,(R Z6855 u95 95),Z2735,Z2735⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4001 u36 36) u76 76),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4950 u14 14),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1969 102),(R Z5832 u45 45),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2951 121),(R Z7264 u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4300,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R Z5239 u45 45),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2230,Z6178,Z2230,Z2230⟩,⟨(R u126 Z3294 126),(R Z7781 u95 95),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4637 u45 45),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1392 u95 95),Z5404,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2535 121),(R Z6610 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3506⟩,⟨⟨(R u1 Z817 1),(R Z4798 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5639,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2800 126),(R Z6896 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34653 ok34653)
