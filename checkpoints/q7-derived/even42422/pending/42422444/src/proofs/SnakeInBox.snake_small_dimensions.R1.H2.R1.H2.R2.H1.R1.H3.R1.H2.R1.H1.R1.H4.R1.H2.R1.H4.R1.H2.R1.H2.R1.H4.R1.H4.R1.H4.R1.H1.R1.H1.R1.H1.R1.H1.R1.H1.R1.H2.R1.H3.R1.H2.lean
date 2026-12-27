import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s20009 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6493920523659648335884) (lf 155653) (lf 155653)) (lf 11745452199) (lf 1008921229322158224) (lf 3277079)) (node (node (lf 3288604689) (lf 7674755343157132083220) (lf 3288604689) (lf 3288604689)) (lf 105015911276699) (lf 1144037465621479630) (lf 3318163)) (node (node (lf 1302559) (lf 1044936279626416164) (lf 1302559) (lf 1302559)) (lf 55531042054213) (lf 135805726941383) (lf 128655343566906)) (node (node (lf 127005338427555) (lf 8560226106682844512324) (lf 127005338427555) (lf 127005338427555)) (lf 129206375243971) (lf 1728691) (lf 8486340043499488362550))) (node (node (node (lf 303109) (lf 7305604284502109274124) (lf 303109) (lf 303109)) (lf 105564995944592) (lf 117112149942421) (lf 3162411)) (node (node (lf 12013707411) (lf 936849887629803542) (lf 12013707411) (lf 12013707411)) (lf 96114251522628260181950494) (lf 123709957996704) (lf 3482023)) (node (node (lf 12819095707) (lf 855785095410728998) (lf 12819095707) (lf 12819095707)) (lf 7822338331541218279556) (lf 136355080077512) (lf 125358016593996)) (node (lf 1400875) (lf 114912724082829) (lf 16712007864) (lf 125356808634426))) (node (node (node (lf 9887797112474236461060) (lf 8191029990041315360788) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 65425170161703) (lf 1549304248956256328) (lf 3277119)) (node (node (lf 116558702747780) (lf 6493992592248802672672) (lf 116558702747780) (lf 116558702747780)) (lf 9371810785588751548590) (lf 57731139018789) (lf 3539327)) (node (node (lf 8265006124671624773776) (lf 8191291208715307974694) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1646665) (lf 7315742765) (lf 139652607492186)) (node (lf 1053944579064422562) (lf 7449731147) (lf 140204243271870) (lf 125358016593996))) (node (node (node (lf 1216014783430770704) (lf 8191093040436098662420) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 7010591510958326464662) (lf 1843413) (lf 3244363)) (node (node (lf 837756402579759250) (lf 8560289137286418513952) (lf 837756402579759250) (lf 837756402579759250)) (lf 4765294659) (lf 57731273252903) (lf 125355869110316)) (node (node (lf 1351717) (lf 936853188446388286) (lf 1351717) (lf 1351717)) (lf 114912455614661) (lf 140203773452463) (lf 8043735265026314502172)) (node (lf 96768634421388) (lf 101553310987325458780586000) (lf 3195149) (lf 128658162139236)))) (node (node (node (node (lf 548899) (lf 7305577262904345001996) (lf 548899) (lf 548899)) (lf 16040452263) (lf 6107603027) (lf 3195163)) (node (node (lf 11879456909) (lf 8191075027137100775446) (lf 11879456909) (lf 11879456909)) (lf 104466155454618) (lf 1144037465621381278) (lf 3424613)) (node (node (lf 6375612447) (lf 8191237164420267802660) (lf 6375612447) (lf 6375612447)) (lf 117111478853827) (lf 9076870067985174806694) (lf 125357211287616)) (node (node (lf 126456052375714) (lf 8781695136252470034526) (lf 126456052375714) (lf 126456052375714)) (lf 1053955576194228418) (lf 8523800631) (lf 9371846809433940754486))) (node (node (node (lf 4630618117) (lf 7231844329804901122060) (lf 4630618117) (lf 4630618117)) (lf 12550856883) (lf 778311) (lf 3309867)) (node (node (lf 14161207443) (lf 8781650060673777647638) (lf 14161207443) (lf 14161207443)) (lf 140200686117051) (lf 7181492323) (lf 3187075)) (node (node (lf 14966841503) (lf 936849888703545382) (lf 14966841503) (lf 14966841503)) (lf 8412670172896167501956) (lf 58830516477995) (lf 139651667968076)) (node (lf 10994736881380318609451) (lf 14027432133) (lf 1007675) (lf 9371846814931498893376))) (node (node (node (lf 112711552868493) (lf 7305604288900155785236) (lf 112711552868493) (lf 112711552868493)) (lf 101717107957911) (lf 12765696389844703002698) (lf 3522881)) (node (node (lf 10604437650) (lf 6494001599448057430048) (lf 10604437650) (lf 10604437650)) (lf 9371806279240076607646) (lf 13134568224772871192612) (lf 116558702215196)) (node (node (lf 2617548835) (lf 855785096081817648) (lf 2617548835) (lf 2617548835)) (lf 57729796874311) (lf 1957999) (lf 136354475212896)) (node (lf 59926672416811) (lf 14027448523) (lf 3195139) (lf 125358553464916))) (node (node (node (lf 1433759) (lf 7305658332095684329492) (lf 1433759) (lf 1433759)) (lf 9076653869361651826838) (lf 1745053) (lf 3178833)) (node (node (lf 981886983952621714) (lf 8560036937906308562980) (lf 981886983952621714) (lf 981886983952621714)) (lf 13624713411) (lf 131407277777123) (lf 112162400469046)) (node (node (lf 125905692565667) (lf 936857586492899398) (lf 125905692565667) (lf 125905692565667)) (lf 114362699792580) (lf 1144045712696787118) (lf 100067101294636)) (node (lf 4228259887) (lf 12396644407632368042000) (lf 3162383) (lf 136354877866086)))) (node (node (node (node (lf 1597573) (lf 8559955859918876213260) (lf 1597573) (lf 1597573)) (lf 4362477615) (lf 14295916691) (lf 3178785)) (node (node (lf 14027202705) (lf 8191093041535610290198) (lf 14027202705) (lf 14027202705)) (lf 1564735) (lf 6510338081) (lf 3408231)) (node (node (lf 4228112407) (lf 8191291207615796346916) (lf 4228112407) (lf 4228112407)) (lf 125907840344261) (lf 7047274569) (lf 112163608428616)) (node (lf 319525) (lf 44535388921925) (lf 16712130743) (lf 9371981917422762115126))) (node (node (node (lf 13221601413) (lf 6494001588452941152268) (lf 13221601413) (lf 13221601413)) (lf 12550824083) (lf 5570617367) (lf 3424565)) (node (node (lf 1220629) (lf 7231844337501482516506) (lf 1220629) (lf 1220629)) (lf 105015911309487) (lf 15369789603) (lf 3416479)) (node (node (lf 10625612834976808796176) (lf 7305766428382346068006) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 113812943986883) (lf 131407411765419) (lf 128657088397396)) (node (lf 102815948431523) (lf 936861435992506508) (lf 69826438225983) (lf 126456722931776))) (node (node (node (lf 918828891648401540) (lf 6493974571253223391252) (lf 918828891648401540) (lf 918828891648401540)) (lf 135802102669479) (lf 122610245066955) (lf 3342661)) (node (node (lf 1269787) (lf 8191102054232423186464) (lf 1269787) (lf 1269787)) (lf 175926223028256) (lf 125909316706469) (lf 126454307012636)) (node (node (lf 11476967587) (lf 1044936280431722544) (lf 11476967587) (lf 11476967587)) (lf 5436416069) (lf 13503516619794991923246) (lf 128658296356966)) (node (lf 97318390292645) (lf 13893198023) (lf 3449251) (lf 9371972930014716657754))) (node (node (node (lf 1187857) (lf 8191147083631627206676) (lf 1187857) (lf 1187857)) (lf 16644571321) (lf 69825498701915) (lf 3490133)) (node (node (lf 15944730714125) (lf 7010555471708161441828) (lf 15944730714125) (lf 15944730714125)) (lf 14161600707) (lf 131407277777095) (lf 125356540198966)) (node (node (lf 1026915284114751620) (lf 999913478834339920) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 127557309112516) (lf 1007667) (lf 8412724198492798189612)) (node (lf 7449468971) (lf 123709085556937) (lf 3293455) (lf 792714906532446228)))) (node (node (node (node (lf 106663500726404) (lf 6051225687487578062860) (lf 106663500726404) (lf 106663500726404)) (lf 864788446912544912) (lf 5704818709) (lf 3326241)) (node (node (lf 1812111379) (lf 828759098526138390) (lf 1812111379) (lf 1812111379)) (lf 69823216705591) (lf 15101321425) (lf 3260783)) (node (node (lf 10805829783) (lf 7010555472807673069606) (lf 10805829783) (lf 10805829783)) (lf 125907571875973) (lf 136904835915977) (lf 125357748158536)) (node (lf 860199) (lf 59928820162573) (lf 136905775456441) (lf 8486367067296275890234))) (node (node (node (lf 882795696851353733) (lf 8560081960708442816524) (lf 882795696851353733) (lf 882795696851353733)) (lf 20669825044) (lf 696393) (lf 3522871)) (node (node (lf 954848892909928580) (lf 6493992588950267789338) (lf 954848892909928580) (lf 954848892909928580)) (lf 140200551866527) (lf 15772442819) (lf 3539325)) (node (node (lf 123705863938193) (lf 7674728331454972461094) (lf 123705863938193) (lf 123705863938193)) (lf 1035941177416278210) (lf 130857655943338) (lf 125358956118106)) (node (lf 129205167022243) (lf 6376005711) (lf 140204310388959) (lf 116561655005256))) (node (node (node (lf 385041) (lf 6125057704176870785044) (lf 385041) (lf 385041)) (lf 100617327796375) (lf 1843419) (lf 3293511)) (node (node (lf 10404368998033204142098) (lf 999900283084193824) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115624272048) (lf 125909249589412) (lf 105564659515436)) (node (node (lf 12013854883) (lf 8191246178216592326704) (lf 12013854883) (lf 12013854883)) (lf 7047028805) (lf 131407411994831) (lf 139653681234026)) (node (lf 96768634470564) (lf 16040714439) (lf 3211529) (lf 128657893703776))) (node (node (node (lf 5435957261) (lf 7453367392674450538516) (lf 5435957261) (lf 5435957261)) (lf 11585104751532957909034) (lf 105785658228184424664121374) (lf 3440987)) (node (node (lf 88521223348365) (lf 855785095276511268) (lf 88521223348365) (lf 88521223348365)) (lf 8338874188302428700867) (lf 128108608413863) (lf 105565599039546)) (node (node (lf 6912598055) (lf 8781541996272953114686) (lf 6912598055) (lf 6912598055)) (lf 58829979623499) (lf 2023635) (lf 126455380754476)) (node (lf 11879702699) (lf 1008921229322191048) (lf 3227925) (lf 5903624713299868942348))))) (node (node (node (node (node (lf 548869) (lf 828743704692031500) (lf 548869) (lf 548869)) (lf 12819226795) (lf 1008921229187940496) (lf 3293463)) (node (node (lf 5436088337) (lf 5903651740395191353366) (lf 5436088337) (lf 5436088337)) (lf 105015911211163) (lf 1008928926708908190) (lf 3408225)) (node (node (lf 2214846491) (lf 1071957877390688292) (lf 2214846491) (lf 2214846491)) (lf 55531042086981) (lf 135805726941351) (lf 1523770)) (node (node (lf 127005875298467) (lf 8560226107782356140102) (lf 127005875298467) (lf 127005875298467)) (lf 129207314784459) (lf 135255098540210) (lf 7379562420672666271798))) (node (node (node (lf 565253) (lf 7674539165976971395084) (lf 565253) (lf 565253)) (lf 1466419) (lf 14295802005) (lf 3195179)) (node (node (lf 14161191059) (lf 1071957876451164182) (lf 14161191059) (lf 14161191059)) (lf 106115691405495) (lf 1859683) (lf 3359091)) (node (node (lf 14966579355) (lf 882806693175001126) (lf 14966579355) (lf 14966579355)) (lf 8412634141899923931268) (lf 1925227) (lf 126457528238156)) (node (lf 58827831877675) (lf 13758980293) (lf 1040507) (lf 9371972912422530613306))) (node (node (node (lf 9887797121270329483268) (lf 6051225691885624573972) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11437512784544503578662) (lf 1794139) (lf 3309887)) (node (node (lf 2080563219) (lf 7453223284083444187168) (lf 2080563219) (lf 2080563219)) (lf 9371810785588751548574) (lf 13134568226422340206660) (lf 94568469331996)) (node (node (lf 1008911880453079184) (lf 8560289140584953397286) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 44535120453701) (lf 7315693645) (lf 125359358771296)) (node (lf 1417261) (lf 6375989319) (lf 140204243140798) (lf 9371972922318135263308))) (node (node (node (lf 1302673) (lf 6494001592850987663380) (lf 1302673) (lf 1302673)) (lf 9076653869361651925158) (lf 1843405) (lf 3260747)) (node (node (lf 981871590655615122) (lf 6494001601647080685604) (lf 981871590655615122) (lf 981871590655615122)) (lf 5033730115) (lf 61029808136231) (lf 1409068)) (node (node (lf 368677) (lf 999903583229689918) (lf 368677) (lf 368677)) (lf 128106595147973) (lf 1144045712696983758) (lf 8412724189696705167388)) (node (lf 1433647) (lf 12396576851988690042896) (lf 3244301) (lf 9371999957110039068772)))) (node (node (node (node (lf 1161964990027153412) (lf 7453151215494289850380) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 16040583343) (lf 745555) (lf 3244315)) (node (node (lf 14026940557) (lf 6125057705276382412822) (lf 14026940557) (lf 14026940557)) (lf 104466155389082) (lf 1144036915530023070) (lf 3457381)) (node (node (lf 2080595991) (lf 7674737337554715590692) (lf 2080595991) (lf 2080595991)) (lf 125907571876035) (lf 1908841) (lf 126456722931776)) (node (lf 126456052433063) (lf 1053962173398221003) (lf 7986798647) (lf 123157516910646))) (node (node (node (lf 4630683653) (lf 7305631306099873546252) (lf 4630683653) (lf 4630683653)) (lf 12282388643) (lf 778263) (lf 3457325)) (node (node (lf 12013756563) (lf 6051252716781923729434) (lf 12013756563) (lf 12013756563)) (lf 140200686117047) (lf 15504023779) (lf 3219847)) (node (node (lf 1318945) (lf 999900283486847014) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 109412288176133265261609002) (lf 119860995244116)) (node (lf 10994736881380318601250) (lf 114912724033677) (lf 1007725) (lf 8412634137495366893632))) (node (node (node (lf 112711552835717) (lf 7674539170375017906196) (lf 112711552835717) (lf 112711552835717)) (lf 105015777091751) (lf 12765696389844703002650) (lf 3547567)) (node (node (lf 12215050386) (lf 828753601639006240) (lf 12215050386) (lf 12215050386)) (lf 1581121) (lf 13134568226422339960868) (lf 119857237147676)) (node (node (lf 2885984291) (lf 891813893100847152) (lf 2885984291) (lf 2885984291)) (lf 5436416071) (lf 69826438324327) (lf 139653010145376)) (node (lf 24741897609229) (lf 14027448519) (lf 3227907) (lf 128657088397396))) (node (node (node (lf 1695903) (lf 8191102047635353419796) (lf 1695903) (lf 1695903)) (lf 9076653868811560468630) (lf 1679517) (lf 3211601)) (node (node (lf 1286173) (lf 8781397866791225835556) (lf 1286173) (lf 1286173)) (lf 14161584323) (lf 128108608643271) (lf 116560447045686)) (node (node (lf 125905692565637) (lf 999907981276201030) (lf 125905692565637) (lf 125905692565637)) (lf 1044949476249747652) (lf 1144045712428351662) (lf 8412580083304722071596)) (node (lf 7449485359) (lf 114912858317001) (lf 3211535) (lf 139653412798566)))) (node (node (node (node (lf 1335443) (lf 8781316788803793485836) (lf 1335443) (lf 1335443)) (lf 4362477613) (lf 14698569875) (lf 3211553)) (node (node (lf 936845490254913676) (lf 6494001593950499291158) (lf 936845490254913676) (lf 936845490254913676)) (lf 35738356244535) (lf 53332689952801) (lf 3359083)) (node (node (lf 6375596055) (lf 8781695104366632828964) (lf 6375596055) (lf 6375596055)) (lf 112713432342661) (lf 8121032805) (lf 116561655005256)) (node (lf 7046750245) (lf 44535388921869) (lf 17114783975) (lf 128655075131446))) (node (node (node (lf 11074183301) (lf 828753600296828940) (lf 11074183301) (lf 11074183301)) (lf 837769598262853778) (lf 7986733127) (lf 3473717)) (node (node (lf 5704491029) (lf 7305631313796454940698) (lf 5704491029) (lf 5704491029)) (lf 105015911309471) (lf 15772475619) (lf 3441021)) (node (node (lf 10625756950164884652048) (lf 8560145025396877279270) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 127007083520195) (lf 129207851638955) (lf 1736788)) (node (lf 129204227498147) (lf 1695823) (lf 14093884496544902529118) (lf 9371981922920320254016))) (node (node (node (lf 918828892453732493) (lf 7231844334202947633172) (lf 918828892453732493) (lf 918828892453732493)) (lf 135802102669463) (lf 122610245066907) (lf 3162439)) (node (node (lf 50031738724379) (lf 8560036935707285307424) (lf 50031738724379) (lf 50031738724379)) (lf 106115691389105) (lf 128108474179749) (lf 128653330300956)) (node (node (lf 12013838499) (lf 1071957878195994672) (lf 12013838499) (lf 12013838499)) (lf 5436416069) (lf 13503584176538181550126) (lf 1884262)) (node (lf 97318390292621) (lf 14966972619) (lf 3547567) (lf 9371999951612480929882))) (node (node (node (lf 139277) (lf 8560081965106489327636) (lf 139277) (lf 139277)) (lf 1531963) (lf 8523620447) (lf 3277145)) (node (node (lf 18143888187405) (lf 7305703376888051138596) (lf 18143888187405) (lf 18143888187405)) (lf 15235342531) (lf 131407277777063) (lf 126456051843126)) (node (node (lf 125355399856260) (lf 1044949475108126800) (lf 125355399856260) (lf 125355399856260)) (lf 1663051) (lf 811059) (lf 8634103141776224976940)) (node (lf 4228243495) (lf 114912724066449) (lf 3326223) (lf 101166210834470)))) (node (node (node (node (lf 1089541) (lf 6125012663782550487052) (lf 1089541) (lf 1089541)) (lf 105564995961004) (lf 1531270608053633044) (lf 3227943)) (node (node (lf 1812127763) (lf 7305703369191469744150) (lf 1812127763) (lf 1812127763)) (lf 69823216705567) (lf 15101321377) (lf 3285391)) (node (node (lf 12819112095) (lf 7305703377987562766374) (lf 12819112095) (lf 12819112095)) (lf 125908377247941) (lf 136904835899593) (lf 1638472)) (node (lf 401445) (lf 12249124496039062568972) (lf 16712122600) (lf 9371846811632964010042))) (node (node (node (lf 145140366835716) (lf 936849886958714892) (lf 145140366835716) (lf 145140366835716)) (lf 1499191) (lf 991317) (lf 3359035)) (node (node (lf 116558702747794) (lf 828753601236353050) (lf 116558702747794) (lf 116558702747794)) (lf 140200551833775) (lf 15772442787) (lf 3359103)) (node (node (lf 864779649745649808) (lf 7674737338654227218470) (lf 864779649745649808) (lf 864779649745649808)) (lf 126457260597442) (lf 129207784521898) (lf 126458467762266)) (node (lf 837765199746654370) (lf 7449747535) (lf 140204310388927) (lf 123158724870216))) (node (node (node (lf 647185) (lf 6493992585651732906004) (lf 647185) (lf 647185)) (lf 105015642742935) (lf 1794261) (lf 3342663)) (node (node (lf 10404369013426501148690) (lf 7674737335355692335136) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115624272032) (lf 1892455) (lf 112161729380396)) (node (node (lf 15235080355) (lf 8560181059691454447664) (lf 15235080355) (lf 15235080355)) (lf 663625) (lf 140203773485263) (lf 2031736)) (node (lf 792728653582860428) (lf 16040845519) (lf 3227913) (lf 136354475212896))) (node (node (node (lf 270353) (lf 7674728321559367811092) (lf 270353) (lf 270353)) (lf 11585104751532957909018) (lf 140202833862863) (lf 3162463)) (node (node (lf 10805813389) (lf 891813892295540772) (lf 10805813389) (lf 10805813389)) (lf 1613893) (lf 131407143526599) (lf 116560715481146)) (node (node (lf 6912663591) (lf 8781695118660283990078) (lf 6912663591) (lf 6912663591)) (lf 12175256455500821782594) (lf 2023603) (lf 128654404042796)) (node (lf 11879702695) (lf 8265082710607389065360) (lf 3326229) (lf 6051198665889813790732))))) (node (node (node (node (node (lf 286739) (lf 7010429357724455305228) (lf 286739) (lf 286739)) (lf 16040452267) (lf 1728595) (lf 3326231)) (node (node (lf 5436219409) (lf 7010456384819777716246) (lf 5436219409) (lf 5436219409)) (lf 102816351084699) (lf 1144037465621479582) (lf 3514795)) (node (node (lf 2214846487) (lf 7305793448880598712356) (lf 2214846487) (lf 2214846487)) (lf 97926090784102505085681668) (lf 131407143297191) (lf 139650460008506)) (node (node (lf 100067236438178) (lf 8560289158177139441734) (lf 100067236438178) (lf 100067236438178)) (lf 129207314768067) (lf 8523800679) (lf 8486367065097252634678))) (node (node (node (lf 1409392645) (lf 6051252709085342334988) (lf 1409392645) (lf 1409392645)) (lf 450611) (lf 117112082825364) (lf 3244331)) (node (node (lf 10403111059) (lf 7305766419586253045782) (lf 10403111059) (lf 10403111059)) (lf 106115691405487) (lf 6913040483) (lf 3252619)) (node (node (lf 12819095703) (lf 891813892429758502) (lf 12819095703) (lf 12819095703)) (lf 8412670170696942895236) (lf 59930564976683) (lf 1671244)) (node (lf 10994520702001000833058) (lf 112713566560397) (lf 1007723) (lf 9371981919621785370682))) (node (node (node (lf 95118293082253) (lf 6125012668180596998164) (lf 95118293082253) (lf 95118293082253)) (lf 105015777091763) (lf 52232909840411) (lf 3350935)) (node (node (lf 1252030385236402194) (lf 8191093047033168429088) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 9371810785588751483038) (lf 13134568226422340206628) (lf 100066027552796)) (node (node (lf 1008911880453062800) (lf 8781650069469870669862) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 4899528773) (lf 7315693613) (lf 126458870415456)) (node (lf 26941055131685) (lf 7449731143) (lf 1148553160883421374) (lf 128656551526476))) (node (node (node (lf 1433745) (lf 828753600833699860) (lf 1433745) (lf 1433745)) (lf 9076653869361651925142) (lf 1843357) (lf 3342667)) (node (node (lf 981886983952629915) (lf 828753601907441700) (lf 981886983952629915) (lf 981886983952629915)) (lf 5033746499) (lf 108203214782563847118798918) (lf 102266795671606)) (node (node (lf 6778363941) (lf 891820490707484740) (lf 6778363941) (lf 6778363941)) (lf 128107132035271) (lf 1144045712696983726) (lf 136349911810076)) (node (lf 3288719403) (lf 12396644407632502292496) (lf 3260685) (lf 136354743648356)))) (node (node (node (node (lf 1204357) (lf 7674512144379207122956) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 14698586323) (lf 3277083)) (node (node (lf 11879587985) (lf 6493992586751244533782) (lf 11879587985) (lf 11879587985)) (lf 102816283967642) (lf 1843297) (lf 3539301)) (node (node (lf 4228112411) (lf 8191246171619522560036) (lf 4228112411) (lf 4228112411)) (lf 125907840311491) (lf 7047274597) (lf 1572928)) (node (lf 1035927981531652258) (lf 1053962173398212802) (lf 17114800375) (lf 125356540198966))) (node (node (node (lf 10000375941) (lf 7674566187574735667212) (lf 10000375941) (lf 10000375941)) (lf 12282388627) (lf 581655) (lf 3375413)) (node (node (lf 14161240211) (lf 6125039693076896153626) (lf 14161240211) (lf 14161240211)) (lf 140200686117039) (lf 15772459235) (lf 3375485)) (node (node (lf 53328528777233) (lf 1044936279760633894) (lf 53328528777233) (lf 53328528777233)) (lf 6912811079) (lf 131407411962059) (lf 125358553464916)) (node (lf 102816082665643) (lf 14027432077) (lf 25502367852) (lf 125357211287616))) (node (node (node (lf 774704907479523460) (lf 6051252713483388846100) (lf 774704907479523460) (lf 774704907479523460)) (lf 105015777091735) (lf 14967070923) (lf 3195205)) (node (node (lf 12215107735) (lf 7305658338692754096160) (lf 12215107735) (lf 12215107735)) (lf 35738356162593) (lf 128108474425541) (lf 123155772080156)) (node (node (lf 2886000675) (lf 936849889374634032) (lf 2886000675) (lf 2886000675)) (lf 598087) (lf 61030076833839) (lf 126459138850916)) (node (lf 26941055082509) (lf 14966989007) (lf 3318163) (lf 136353669906516))) (node (node (node (lf 1695919) (lf 8560036929110215540756) (lf 1695919) (lf 1695919)) (lf 136902151184567) (lf 1826911) (lf 3244369)) (node (node (lf 18143888236565) (lf 6494019616045590200356) (lf 18143888236565) (lf 18143888236565)) (lf 15235326147) (lf 128108608643239) (lf 119858981978166)) (node (node (lf 94569074278532) (lf 1044943977549987910) (lf 94569074278532) (lf 94569074278532)) (lf 127556839325892) (lf 9372022478413690945710) (lf 8412634126500250615852)) (node (lf 3154468903) (lf 123709085573325) (lf 3244303) (lf 139653681234026)))) (node (node (node (node (lf 1597587) (lf 5682272791614206427148) (lf 1597587) (lf 1597587)) (lf 106114751783085) (lf 981901281160872082) (lf 3244321)) (node (node (lf 1204243) (lf 828753600967917590) (lf 1204243) (lf 1204243)) (lf 69823350956091) (lf 6510223393) (lf 3162479)) (node (node (lf 6375858207) (lf 828755801064947750) (lf 6375858207) (lf 6375858207)) (lf 125908377215173) (lf 7047258185) (lf 119860189937736)) (node (lf 401447) (lf 42336231399437) (lf 17114783927) (lf 139650191573046))) (node (node (node (lf 13221666949) (lf 7305658327697637818380) (lf 13221666949) (lf 13221666949)) (lf 20669939748) (lf 6375923735) (lf 3506485)) (node (node (lf 10182981046450943836164) (lf 7674566195271317061658) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 140200551866551) (lf 15504007363) (lf 3473789)) (node (node (lf 87046201075363972919820304) (lf 8781505954281794551846) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 127007486189767) (lf 130857656139978) (lf 139652204838996)) (node (lf 129205167038635) (lf 5436465227) (lf 14093884496544902529086) (lf 139650862661696))) (node (node (node (lf 918828892453707908) (lf 7305631310497920057364) (lf 918828892453707908) (lf 918828892453707908)) (lf 105015642841255) (lf 122610245001371) (lf 3211591)) (node (node (lf 50031738740763) (lf 828759099197227040) (lf 50031738740763) (lf 50031738740763)) (lf 106115691323553) (lf 127558718603460) (lf 1277980)) (node (node (lf 15235063971) (lf 7305793455477668479024) (lf 15235063971) (lf 15235063971)) (lf 7047028805) (lf 110621361574202983892762670) (lf 139653412798566)) (node (lf 95119232770189) (lf 16040714443) (lf 3383707) (lf 125359358771296))) (node (node (node (lf 2214731789) (lf 936849887495585812) (lf 2214731789) (lf 2214731789)) (lf 34638576050203) (lf 6510338079) (lf 3359067)) (node (node (lf 88521223397517) (lf 8560081973902582349860) (lf 88521223397517) (lf 88521223397517)) (lf 14161633475) (lf 135805324288199) (lf 1490998)) (node (node (lf 1026915284114751620) (lf 8191246185913173721150) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 50033081294923) (lf 13651140118577370775602) (lf 125355869110316)) (node (lf 7449468967) (lf 123709085556881) (lf 3178773) (lf 5534689831825006821388)))) (node (node (node (node (lf 106501) (lf 7010456379322219577356) (lf 106501) (lf 106501)) (lf 97318457409680) (lf 14295916741) (lf 3260711)) (node (node (lf 10134659219) (lf 8191147084731138834454) (lf 10134659219) (lf 10134659219)) (lf 96111964126363120197550110) (lf 123710025113761) (lf 3309935)) (node (node (lf 14966595743) (lf 8560081975002093977638) (lf 14966595743) (lf 14966595743)) (lf 125908377182341) (lf 128108541542600) (lf 116561923440716)) (node (lf 860197) (lf 114912724082885) (lf 16712122552) (lf 8412634134196832010298))) (node (node (node (lf 1155085) (lf 6051207677487115059220) (lf 1155085) (lf 1155085)) (lf 34638307680295) (lf 794697) (lf 3440955)) (node (node (lf 116558232961156) (lf 936849887898239002) (lf 116558232961156) (lf 116558232961156)) (lf 140200551833759) (lf 8634112179769926238370) (lf 3383707)) (node (node (lf 1008894837821505680) (lf 8191246172719034187814) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 126457663258823) (lf 7315742821) (lf 128657491050586)) (node (lf 1053937981860438178) (lf 5302214727) (lf 140203773386943) (lf 123158993305676))) (node (node (node (lf 647199) (lf 7010501419716539875348) (lf 647199) (lf 647199)) (lf 135802505322647) (lf 1794253) (lf 3162443)) (node (node (lf 102815008792731) (lf 7674755349754201849888) (lf 102815008792731) (lf 102815008792731)) (lf 106115624206496) (lf 61029942616135) (lf 116559775957036)) (node (node (lf 12013887651) (lf 8781695110963702595632) (lf 12013887651) (lf 12013887651)) (lf 7047094345) (lf 140203773485231) (lf 2080894)) (node (lf 96768634470540) (lf 1712209) (lf 3260681) (lf 139653010145376))) (node (node (node (lf 401425) (lf 8191237155624174780436) (lf 401425) (lf 401425)) (lf 11585104749883086422042) (lf 140202833862815) (lf 3244383)) (node (node (lf 10537312397) (lf 936849888569327652) (lf 10537312397) (lf 10537312397)) (lf 46734412161093) (lf 131407143526567) (lf 125356808634426)) (node (node (lf 10847144912193109418018) (lf 7674737355146901635140) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 12175328513094859710530) (lf 1859795) (lf 139649520484396)) (node (lf 12819243183) (lf 941365585509941392) (lf 3162391) (lf 6124985642184786214924))))) (node (node (node (node (node (lf 548883) (lf 7231790286609372577804) (lf 548883) (lf 548883)) (lf 12819226791) (lf 696403) (lf 3162395)) (node (node (lf 10805715085) (lf 7010483406417541988374) (lf 10805715085) (lf 10805715085)) (lf 104466155454634) (lf 9371954918371161129118) (lf 3375461)) (node (node (lf 4228128799) (lf 7674728330355460833316) (lf 4228128799) (lf 4228128799)) (lf 97926681079912863791333380) (lf 135805189808295) (lf 123158187999296)) (node (node (lf 126455515504802) (lf 8781650087062056714310) (lf 126455515504802) (lf 126455515504802)) (lf 981897982156300482) (lf 1040503) (lf 105565330604086))) (node (node (node (lf 2483134469) (lf 6125039685380314759180) (lf 2483134469) (lf 2483134469)) (lf 483379) (lf 680007) (lf 3260715)) (node (node (lf 12013723795) (lf 8191210135125922136086) (lf 12013723795) (lf 12013723795)) (lf 106115691405471) (lf 7181475939) (lf 3449251)) (node (node (lf 14966579351) (lf 909828290939273254) (lf 14966579351) (lf 14966579351)) (lf 8412670172895966150788) (lf 61030076604459) (lf 136353133035596)) (node (lf 10994736874783114616866) (lf 13758980237) (lf 1007707) (lf 139650460008506))) (node (node (node (lf 112710479126669) (lf 7231817312605183361044) (lf 112710479126669) (lf 112710479126669)) (lf 101717107957927) (lf 50033349713947) (lf 3440961)) (node (node (lf 100066162565266) (lf 8560027928508030550048) (lf 100066162565266) (lf 100066162565266)) (lf 9371810785588483047582) (lf 13134550210374361710628) (lf 109961632350236)) (node (node (lf 1335331) (lf 8781695105466144456742) (lf 1335331) (lf 1335331)) (lf 5436416071) (lf 7315497005) (lf 1835104)) (node (lf 26941055131661) (lf 7449862223) (lf 3187075) (lf 123159530176596))) (node (node (node (lf 1695889) (lf 7010510426915794632724) (lf 1695889) (lf 1695889)) (lf 9076626847213796245654) (lf 1745101) (lf 3490125)) (node (node (lf 981886983818403986) (lf 7305658340891777351716) (lf 981886983818403986) (lf 981886983818403986)) (lf 13356277955) (lf 108203214782563847118798886) (lf 105565330604086)) (node (node (lf 827429) (lf 936856486981271620) (lf 827429) (lf 827429)) (lf 128107132035269) (lf 1076488969238724782) (lf 8412535047308448284716)) (node (lf 3288719399) (lf 12396644407632502259728) (lf 3326221) (lf 139653278580836)))) (node (node (node (node (lf 1335429) (lf 8191020978444014092300) (lf 1335429) (lf 1335429)) (lf 3288719405) (lf 14295916739) (lf 3326235)) (node (node (lf 14027071633) (lf 828752501456273430) (lf 14027071633) (lf 14027071633)) (lf 855786745484361882) (lf 6510338129) (lf 3359079)) (node (node (lf 6375596059) (lf 8191264186018032074788) (lf 6375596059) (lf 6375596059)) (lf 125908377182403) (lf 8121032807) (lf 139650862661696)) (node (lf 3288653861) (lf 1679437) (lf 16712130791) (lf 126456051843126))) (node (node (node (lf 11074117765) (lf 8191075021639542636556) (lf 11074117765) (lf 11074117765)) (lf 12550824099) (lf 6376022087) (lf 3391797)) (node (node (lf 7748434236364146507923) (lf 7010483408616565243930) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200686117023) (lf 15369789635) (lf 3391869)) (node (node (lf 53330676293661) (lf 1071957877524906022) (lf 53330676293661) (lf 53330676293661)) (lf 12027736546106405347394) (lf 131407411962027) (lf 126458065109076)) (node (lf 129204361732267) (lf 13758931085) (lf 2089087) (lf 9371972915721065496640))) (node (node (node (lf 918820095555379332) (lf 6125039689778361270292) (lf 918820095555379332) (lf 918820095555379332)) (lf 101717107859607) (lf 14698504347) (lf 3227973)) (node (node (lf 100066162565266) (lf 7674593220167616217120) (lf 100066162565266) (lf 100066162565266)) (lf 175926223028272) (lf 128108474425509) (lf 125354795368476)) (node (node (lf 11208532131) (lf 999900284157935664) (lf 11208532131) (lf 11208532131)) (lf 7047028807) (lf 69826438291535) (lf 1867876)) (node (lf 11068532859376786292772) (lf 16040730831) (lf 3350935) (lf 8412724223781565628506))) (node (node (node (lf 113261375897744) (lf 7231916391796985692180) (lf 113261375897744) (lf 113261375897744)) (lf 12886417590) (lf 6510338139) (lf 3342673)) (node (node (lf 18143888236557) (lf 828759099465662500) (lf 18143888236557) (lf 18143888236557)) (lf 13624729795) (lf 135805726957799) (lf 123157516910646)) (node (node (lf 125355869642914) (lf 1071965575314260038) (lf 125355869642914) (lf 125355869642914)) (lf 127557309112518) (lf 1007715) (lf 8633995055385167888428)) (node (lf 4228243499) (lf 123709085573321) (lf 3260687) (lf 666609718919331852)))) (node (node (node (node (lf 1597603) (lf 5903633720499123699724) (lf 1597603) (lf 1597603)) (lf 106114751766673) (lf 1744981) (lf 3277089)) (node (node (lf 1543675923) (lf 7305658333195195957270) (lf 1543675923) (lf 1543675923)) (lf 69823350956087) (lf 1585320401457250336) (lf 3244399)) (node (node (lf 10805829787) (lf 828759099599880230) (lf 10805829787) (lf 10805829787)) (lf 117111478853765) (lf 136904835916005) (lf 123158724870216)) (node (lf 7046832167) (lf 44535388872717) (lf 16577781943) (lf 7379562422871689527354))) (node (node (node (lf 13221798021) (lf 8560036924712169029644) (lf 13221798021) (lf 13221798021)) (lf 20669939732) (lf 794709) (lf 3522869)) (node (node (lf 85771907383428) (lf 6125057707475405668378) (lf 85771907383428) (lf 85771907383428)) (lf 140200551866543) (lf 15504007331) (lf 3506557)) (node (node (lf 10625756967207516225552) (lf 7305793449980110340134) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 113263121064130) (lf 130857656139946) (lf 123159932829786)) (node (lf 129205167055019) (lf 5436465223) (lf 14093884496544902398014) (lf 9371864833728054919240))) (node (node (node (lf 253969) (lf 7674566191972782178324) (lf 253969) (lf 253969)) (lf 105015642841239) (lf 999919527894007962) (lf 3227975)) (node (node (lf 10404224882845128286226) (lf 8560081971703559094304) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288670369) (lf 127558718603428) (lf 139648446742556)) (node (node (lf 11476983971) (lf 7674728336952530599984) (lf 11476983971) (lf 11476983971)) (lf 598085) (lf 140203773485287) (lf 1917034)) (node (lf 97318390243469) (lf 14966972615) (lf 3178761) (lf 9371972933313251541088))) (node (node (node (lf 3288473613) (lf 7305793440084505690132) (lf 3288473613) (lf 3288473613)) (lf 32439015923739) (lf 8523604059) (lf 3391835)) (node (node (lf 86322065875085) (lf 8781442902787499622436) (lf 86322065875085) (lf 86322065875085)) (lf 15235375299) (lf 135805324288167) (lf 139650191573046)) (node (node (lf 125355869642884) (lf 8560181067388035842110) (lf 125355869642884) (lf 125355869642884)) (lf 58829174317131) (lf 2023651) (lf 9371972904725949218860)) (node (lf 7449600047) (lf 123709085524113) (lf 3195157) (lf 5682263784414951669772)))) (node (node (node (node (lf 172037) (lf 7231817308207136849932) (lf 172037) (lf 172037)) (lf 105564995960976) (lf 14295916693) (lf 3309863)) (node (node (lf 10403094675) (lf 855785094336987158) (lf 10403094675) (lf 10403094675)) (lf 96114251527134608588390430) (lf 15101206689) (lf 3342703)) (node (node (lf 10671579287) (lf 8781442903887011250214) (lf 10671579287) (lf 10671579287)) (lf 8412670172896167502018) (lf 136355080093896) (lf 123158993305676)) (node (lf 860209) (lf 14027432139) (lf 136905708339384) (lf 123157785346106))) (node (node (node (lf 9887652997286160605188) (lf 7231799298206673846292) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 34638307581975) (lf 991329) (lf 3522875)) (node (node (lf 954848892909928580) (lf 6125057710773940551712) (lf 954848892909928580) (lf 954848892909928580)) (lf 7084410014100092207262) (lf 1876069) (lf 3408255)) (node (node (lf 1008911880453079196) (lf 8560181054193896308774) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 126457663250626) (lf 7315742797) (lf 1785946)) (node (lf 1053944578930204834) (lf 6375989323) (lf 140204243271902) (lf 8634103159368411021388))) (node (node (node (lf 647215) (lf 7305649324896429572116) (lf 647215) (lf 647215)) (lf 135801968320663) (lf 1794205) (lf 3195211)) (node (node (lf 120409073885339) (lf 8191291205416773091360) (lf 120409073885339) (lf 120409073885339)) (lf 1597507) (lf 61029942616103) (lf 123156845821996)) (node (node (lf 15235113123) (lf 891817192172601406) (lf 15235113123) (lf 15235113123)) (lf 860233) (lf 140203773452495) (lf 8412490002516081475612)) (node (lf 95119165653132) (lf 53331750395977) (lf 3326217) (lf 126459138850916))) (node (node (node (lf 663569) (lf 8191246162823429537812) (lf 663569) (lf 663569)) (lf 105015911276715) (lf 140202699612319) (lf 3277151)) (node (node (lf 720662262378037388) (lf 999900283352629284) (lf 720662262378037388) (lf 720662262378037388)) (lf 55530505183301) (lf 127008828350631) (lf 126456320278586)) (node (node (lf 100617059360931) (lf 8191291225207982391364) (lf 100617059360931) (lf 100617059360931)) (lf 12175328519692063694914) (lf 1859763) (lf 7379535399074901999670)) (node (lf 16040468655) (lf 1008921229322190992) (lf 3227927) (lf 6272559594774731063308))))))
set_option maxRecDepth 524288 in
private def p20009 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb9c19f4a6b89b60cfa52ec5bd0915035e13980d694a726dc0ba46a580fa0d6c3524a4f85c20cba504c49f0285271e1e5833e8d7b0b9c1b183248d7319a41f046b7802605d235ac12501991aae269816e8d53022c1d5805085db10e405a42eb85da0bac2c146a7821e1a12352c3bb07c509a604e80c884c309842bd82688a9f07d42a746a1877a282234fc07f14d51a761dc8a4e8d3700cc4e34695876e297230ec5a90c3916262d185888a57169429544498b4e11222d9c5a30b6509e62d482788897169c225427d8b5209f213dc5a904f51a26353868880171a9400545f98d4a17e2342c6a914a5197635486948c971aa432e46498c96192231fc64b0c7d18de32586368ce31a1433846678d0a199a345c6a10d1515d635e85748d271af4349468f8d7a1a3a322c6450d3d19be322866e8ca3191432846818d021a7233fc69b0cfd19ce34d86728c2f1a6c30b45c98d561722326c6ab0c9916b635c85ac8d471adc2d645cb8d6a16b22bac6a30ae9002e2e5800a8b93172400549f9813627e2547c103151d29e61e58a78946f169c51b45b78b4616da357c58f0d5d26d617789b4951f026407680d68c5718cc350862a951b04640664a39821a08fc51c487f893a21fa545c35b00752a2608e84888c871a0432146658c8a1992303c6a90c0d009e03b81cd004e00fa543c1df150b022410f4a83802a0c9a540c11900dd29fe00b8326932b018c033848a8c47188c0d545ef840a15b2223c447132901862f7806094fb024452bc3cb00dd17fe04883cd00dd17b60ff821e8bd301842f686a50bfe295c06245c7859a04c2219c0610b8e17a2217c433085e265253dc6530bad28265048a5e94f30d9427c833c8be301842f886810d3a16c42a94a31946204da53bc2e514b129d60488a728cbf1aac32f4a7383f201ba538c25b059129be0448a6d83f601ba535c35307c129a6509813694cf01b410e4a65803a010a531c0610be21a0434e855294c3019c10f4a5f876a0b9452ec34b065d17ce2f9806094b7018c034821c94b3149c1bf4a578476061252ac5db0cd9294e2f4806094a3008c1ac803a949f124c1f346418d3619024f8c06113e204da526c09b021609d411f80d7147227fc30546298d0218a2525c09d148d292603684009343124c1dc89a0948f049c064464f8d4a193a522c15103b9290e08c80c88cb7191432d4a41805e075451fc15102d917ae2f58060934301841f389a10bd127ee0a789fa818f04940634a3d80e600fc01d8a3b8bb6178a51cc09b0189069613a81a4946f102c237844a946b11bc3eb4a2f80d228ba519c295059d28c64ff8614945f018c10f4a2581122892516c08d043d28ae33786450bcd28a61e58a2785ce0cda506c1fb043d1cc604481d71419173e2e7866e8da71cc405986d2944b075c10e4a2383f60612510c09d01951ac60fd89e28cef1afc35886768eb30d941fe473d8eb211dc39e4a1f8be2018250ec227046d16de2c384730b6d286e11382349433048416445f78bee1aac2ec4a11879e01ba4fbc3db090d15a603385688c3b089c508454f8bde1874030854f02f9188e03089f70c4518863548620942f0534271817c8c371a9430d4a15824a09340664a138c2a176e35285da942308d44ee827a8c771af431d4a0f80d60b222f0c6ab0bc126562ba85ad132a1a8a506c02f0099282e35586229413196c2e7c0610b9e17ca503c5ed00c128161708061065e17b432bc6a50cad280e2a5875694030f2403749fd93fa01824ffc6a50bfd27f62f78601018917f635485fc93cf01844f385d693f7081c12581848c1b1a6c30649f982160312304c6ab0c11194e354865293ef1aac2f549f585aa0b124f9c611026527c64f3861093df018c10c49ed813a031a4f5c5fd0d52175a30fc6130b9b1aac2fb41778b9a187a0b7c16f001e05da4f4c0a501d1279e35485e893cb081c4f1c14f03091aee10386ad829e061a31cc2e706751756008801702d916d62da86bb0baa0b0e35685ac85830b0c03482c08ba7174c31c49dd93ba18ea4f0c15902b6160a357c5190b3518be358862e8b8f171c33483e28d0701b424444978b5a125c34186ae84db1644136859c93bf26dc00c45898b1216da341c6b10d0518c62d185b68ba318c416885d10c8d277635e862c8d6716b4359863093b716342e046758d7a19d24ecc9d50b05275e353863093ab004c00a84bc93a7057c10281bc8807080c0dd43f987f2019c20142438b120a5c12149d1801a005419049cf82a6054414649cd85120a340a882030379272e1eb89aa933b0bbc4ce49c987a20bbc1c649c7816e004c0b949c580c6019c24149c387ae049c24149c180ce01ac09e46018d3618024dfc339137b13ac27a85829377132c4dcc5ad0d121ace35386b2936f054c0aa8582936b0f4419b49b387a60e324d8c58d090126be2cd858f067d26b61ed806e90ff0f344d54841908210b443f49ab823a120a2cfc58f0b3d26a61da83e48cf71aa433d4145813a02e209fc14500c604fa4d3c58d0b39269604689a385ae087a4d0c6a90cd1267e0ff856a933b0f441c3499b823a126c09e499985d22662242c3cb06c20b9c19c4481890a01ac2404999873a265e1e48386932b1af4356499387de0fdc03749918d7a1aea4c7c0ad01c5263621f843b0f8d104620784110031262e0ab82010319) (ReplayFast.packedGroup 6 0x2fb605986cc97d707e410f4bcf8b1a170a13ec5a904f92bf601b8afc8c4704343114bbb80fe2f3a470c0811775235e47088d697d301ec09942a183de0a82350c07f0d412e160878b84955b01e45564b4b83fa2d2a584c02516112b8603c8ae0834b07bc0d2469d81061a7252cc3c114b129de1de8a76942f07c450b4a3d803a28f25ecc15917b12f261da8bc8890f048c2434be782462f025dbc025176d132629e84c894e304945384b9b814a2e6a2c4c2970b1129960398a649713048c5c44bc389da2f0a580c1231601274e29789d297cb0f6c5f1c20500dd2f8628b859a97bf14340b285450d1d2f760fd818a97b7004c006817297b3091c0c44bd7829e06225eac3d5040a14c42b34b7f829a2dfa3e2c033017d1f063e087e10a861f123e0c53f0a7a1f025e9c74f0e4a0c0c3994bd18122023425049cd851a07444e64983869a260a5c4c0ad17112f3e1ad849507cd2f360a88170979712dc00c4bc985c60e441bd4bc7851a0b225dcc4f11729239e1d483f88ebf239c0ca8bb8890f0f4c22a84868acb058c0b3875e8ac7158c0368564978b06d40ec4bc38aee15f44f081fb030d130e2a184c2977703cc5dd4bc188aa038a55fc075157d2efe2bc858104d52ef61ce83fc9777073401f4bb9832223ca5dbc0f300ea01025dac4630801173e2e783e4976718dc11c4bb1869a0d6c4b444cb96da132a5d7c58d0b3524ee1ad893a93070d6c1af8982975b11940714bab894e14f426248b3894a130a317c62f0471208641088b301e220aa410c0f301da20825d4c2e506f529ee0b38a1a9313008c01d83070c9a1762445c42d1115261e1708a7a91cf239c0cd891a930b2db411a49458c9a0c124a1c985128624f426e8944930b26244c284df130d262627084e313112e9e14b8589059e2e9632486c091c306640cf88c891a323440cc88e097470aa416e487390e606644314ba1832a06444774b9f832a252a5cec1c104520a225cdc11f01912e660088017172f104421246618c9e19825cac3d906712e4e27c86ac91af235c0ca88d294e3081c5384b9180ce01942de856c971f0e945c6c2e9070d2e2e2ca85c080ef07ac03b8a069713114c0744b8793c206125c2c44501b52e0e0898a1e85ef0bdc2c14b8188aa26725bfc1ed02f92df636780b30e59217e42f842d10792dee2c985be938f0db44e3837096f3164428e859a96ef165415585c296eb046c59a4319895a06bc29b430b86160c6400c4a83801a2a0a168c29705a10156018805496e7248c1a2892496e324544938527125d2dbe2628b6d8d1618ca5b5c3c114c5207642680ef0ff5205640a881b047e20725b4c6b314352d9e25384c486f30de422444e989d2160a5b2c5cb0d16130a5b1c01d007628ec532482381e603b44114b618402055c0c34b5f94a227ae4f580c496bb07ec356415f82ba057c2c14b5b83ca287a5acc06307fd2d5e04883fe95d70b9c5754b55877e1a125a9c19f12592d460f98115140d2d3e04481d300a12d36090828301c12d2e046811b00dd2d260468b47823a01ba5a2c3d906792d0e0fc821c968307e40e88b3f82a206ea264c4a709912cf61c98391100d19de33b844a967709bc2ce4b39811e021c4064b37806602f254bc02b152d2cd6101806e966726644054b31840e06122fbc357083217dc01d4b2f812e026c3fb45f78bee02d2596c0ab01d12cae01b84d302e52ca601b8018964f12d4592c5970b0507160f2814b038a069a591c11f014a033a194c3d106512c86141840284430224028421b8442019410d464793ae191a347c4a50989030634786868177030400680ba963f0f6c2b5432985de0ce218fc31f00220ca258ec59b0aee135a31ec63d13ae287258dc1b505192c662568534962f0c5426a4b1584060b12161c1b50a6d09f616182270c7609f2589c1b5050d2c460a881bc9433080c1418a18961f021c0374abf82622afc01f4b0d8062013a150c27505412c2e019817282730f5c08b8b0108a604e42414b0981e600fa583c4b30a690a760f482cd143e190c14e4a7b80460d141978a7b00752c161a6835712a92c0e0ff83cf0acd2c06229898e95ff044411f80c495fb134c22d832695f701e4014839700852be603683fc95ef049406445018122087227dc44309050bce27d85010b050bc617982f10b05188e0f782750c452a760168a9c95eb0b5c5044af383fa0b4c57642d587960ce210cc1fd011a0b5410c4af188121122577c9cf02e52bb6048821e958f02345634aeb86c60ce2574c3b90d092b9e24e814295cb004c05b4ae384760332570c01d06a60e5c56fc03b15bb28ec0204adb8cde0f9a56cc127019d2b5e25684d495ab04940fe82d3049a0afa569c1ff04312b460ff821c959f01a409d4acd81220ff2565c1fd14592b260f88a06958f0b5410f4ac585a62b0e0fe821e854f0a9c0374ac183fa04a42ff49ad825226b255fc5e10c252ace1ed8ab2957b0f5c19f49ad841626b255dc3d706792ae6256853a956f0b9c55ac3d7066d2ace2de8a989563181c06c42ed8bb617e4176803a955f089c13c4aad872e0102555c46306412aa600b8172954f0f2c19b4aa5892a04ca551c363066d2a86278833e953f0f2c1fd4a9d811603f41d6804e9537005c19149f38d0a27ca54cc20b0ad52a5e20c80b4952b16f4245845909112a4e07580be9523)) (q (ReplayFast.packedGroup 6 0x33660cc819f10c5207640e8842904b209445580f11099335e0cc819f033a238a225c40b089521162c8859a904f03c441348219042211266ac0ef026508ce00b801504652d9e29e8b66982b164c60a41b1836230a25e2c1b5178a334e0ef8cd18112013a63dc6eb01661b12637c45513552b6e01d8aa995b6177a3b8c03715520c922c5c16702c61dc22b9c57304690db61b6836f0b16308e1d58b0c8e8312945b2473780fe320a2c5c08b06dd139e39b87410e9506e60da81b902e10bd62c584e684cf0bd4228838c84c7098c133812518be032212ac5830a12278412a490b869a242a54dc00f15350956103825503092eb61ed8c7a974b155c5d9491d87b60f4c58348f5824631ba474c8e9032a064447a48e991d2066c48e48898216040c0878888923f07c40f681e5123d04d62498134916301f40f2806090ab025c0828c22903711645d6466185c60df433083068f6706d414582870afe02ac5f3853a8f3303cc076881a8f0b1ecc3cc82990f09214e2b1856707b6170a424c205038120a61e5833c85a32e94168481f903e03c40768828903f207c07988b0908b211440447e58fca1ff2423c84701de214a422c85501de21223f2c84501de213a287c50f0fc91d9e0b381630ecd143e28785130fbd1f963f2850d0fd120de0ca8836999f008401d4ccd8316061c12889e09997007401f4cc9989a02da663c9b71615331604d80d89987057c0dd4cc187a611545c64cbf87a62e3265ec103137132ee08289b89973110c0714cb783d227c2442c107110928a61b08a28996b0b941de832e9967007401d4cad801a32b2658c12301c132be09380cc995b00541914a31820a28c406245e78ca2179a552c083154932ae0ab8201030932a60c580690199329e1e882ef067d32960ff8a61133d328e1e3855494ff08240c54175806e29fc0ba43e3876a0f8a650c3d3070d25466248950993f111445d49f5823627d264ec0f701c5326e4f08188993313e45754c77803e0264076807b01b231dc01d4c9797b20cfc5f9801704a2062264ac361156d324e04c810301b12b7e1ab839515bd3246248810917d1323e0528be68bef007c2fb4c8d88320c12645c4ad0a6d30c61488c30991314c41c4427b844e09ea4dcc07b0262284c01d44c39372130a643c20502be2e72642c50518a9238601288e08543043415044a78a7a129a584c0751611111e2d38446853b041c14e4be18b1e2f82641c353004600ea640c217042a01ba05cc03513a202e263fc58d0b7e082c5e745618b2615842e04c7d8b8208141fa828b0156038a63dc1ff16910ab615782ad00dd31e60f081df042a07022b4c0650ad131b6636821c8ba3089c14a85d098ef18242ec4c758a06160a372c2950dc9135e258816909ad31ce0c88920839f094c2c141a38346073a638c5b111f130b614a8c2c98df04a41444c6d83f207fc29b4c5b895a135c62d803709a927be03489ee955b00a45564c6b8a4e069a634c2f5070d2bde1338af704c517462e8823498cf081c0c34c65841615b2616cc2d0c8e286a631c59718a331642c1477f852a1dfa5d0cc5117422392630c1631435317e1338c5d8152160a62dc4ad0a7628fc26b4c5984563162354c0310d5131460cd8c5098b308b400c4c57879a0fea62ac209030d314e4958195129d25464a8819512591c1614987048e6f11cc23b87368f7310dc3dc474188de1d02628cba1122d313e01a80bc989b02840518582989708b41314c49833e066448b4c4794360a544ee47bb8f7610e43e342a7829a188a152c2a5054d311621d872a984f0f5c1b74bcb88761cca4c2c4cb046916d60328063058d161e32f866a8573161c2da40dd8572037414443f5856e309c14343ed87ea0fb403744b5896a2f2a06fc0df051113264c284c8986f00dc5294b6d810a0f8a351cc370c5919de3518bae8c63161c20584770cee18c23bdcbcf187e120a295c77b0a8214f43ba44a7894e14aa5b3c1670f7e2db45b34c43930a2d9a620c20513b5139e0bd84e6987f276c1ed8bce87e70f4c24143eb87d60fca351c2350a162dba333c6670d452cee2c68b3a97e70bc419f423797e608da61ec02d017930ee28d8bae987302a40654c378cea112a615c00f18551ee621e87b886170c2c26a4c358026005c20a4c3387a60e22618c46d0b8530be007801706412c962558b248fa716943e94c2d84260b3a615c013017930a61178286946f0324130422f845e08c400c46ed946e1bb2613c2050b813096036848293a70a1c4e98582984702d430f813298430aa42e14c1f8af2166a60ec3d9066d1f4e2d185a70fa5306e11482b50511306611482b5050d1dee3f085450ef5305e5b6868e982b12dc2c14c13832a24a2608c2290b22160a607c229051d2f7e3458bde92af255c0ca8938981b10d44074575844a162c2ba4bb38b1a16fa3dfc22504690bde17a82f68ee72ecc2d646678a7a199a3b7c22905460a22351c6a30a8a150c3b746a38ee6151c3df46678a8214fc3b6439b8d46199c1cd4c0b805e013a604c08b009d301e15a85950b85301617783d10711300e2d284a70a7a26e42624c01825e1d0a5ffc06b058d2ff600a801101790fce1f9806e93bb27745574bfb8b2614225fcc11f014a038a5fbc62d04692fd605986d697e7275c33c4bf1802205ca3b2c76501661f325f7c11700dd) (ReplayFast.packedGroup 6 0x7cc503861b047e05f400289fc82370b9c55141178a9e203403f82670ffa040408c811702361fd4597880503e608fc4fe41799a4a099c0bc87fc9a4b136c692880904ce1ff40358d29100e2bac695c199102134a62a7880d0202349e4f38c829a4b10b43fa81271a4310a44074d0f885a1fd22a7c2670ffa153c402880315e6333e0ca8800947310d43fa454f999e204413387fd020201a40f9854f0fea049c08c880f0ff201ec68788011a4234943088a389a4b04045aa868510160f1c1e1881310120d941778bb89a430b2c5764d0f84ce34360ca87fc9473124409b454f84ce1ff42a78a390fee048c4d2c42b101d153e13387fd047e07cc080806b00d2180c300864302ee06440ca87fb1002200c2808aed134a074416587f90ffe0a7c03d814d16fe16bc2a784db133e204a667c267182b06643fe4b5f82be0702599c6451009298e27c8186869f0f144094267820201a413386ad16c2062c3fd8b5f0ffe08ec0cd8cfb102607c440087f51006333c1258aed069e20343fc8d0d00fe045c599426784ce204408084db09e613e44098809078a30543fa8125024e0464402880f0ff207dc2d8807b14c53056133881109f2268c4078129023a3052667c8030336200416b82d3182b0d3c3fc49a3886a2022133c06300d206740cf87fb100620044f1824f0fea099c4d187f896bf1fec0ce819b10223054400434f84ce204403d8805020201a41a7823b13c632ac0c587fb0ffe13e4279880910260f1467e85db069a333a1a7c267102201ec402806b069e1fec0cd8801100630544098b5f101213e464b4c1580c613cc5688b6103bd2d7e08081f7078a10d4407812316672cbc4fe434f84ce204403d8069029e2e4c356880909b613cc40983c5130e2cac403426780f604040348267102617240ce87fb1006053c4f18b5d182a0944123823b09b613f44048583069e10d440781230fee2cbc4fc8b5f0c0a1804403865b0bba2ca401d841300061a54197880d077a2cca133c2670b93067c400426780f617243fb8123101e0f1c133810100d206743fd8803029e278c21a8b5d04a2091c40484ff0b0602b4594880713ce294260ac0690a0a1ab22f4c1d10439172613385e910120f1460a85c88bd317a460ac14f1a4117a604d82670b920eec1e0880d10163484177810100d601a44f1823b16be201c1b083368b93026c08080690bd1099e0f881f703d61ffc40288011a421ac41598b408187053c3fd87f51a1e081c21a880f0252051c26d8d250b92099c40580c3096f2034048819b1001099e033818302ae05641038129096e099c60a899508aa2f1a133c53704cd17263fd87f5086a203c0a3806f079a0f4c406880b01870b940108a5f0d42195406185c89a4b053c3fd8d13002e240421688089a1f055c3ff814f0ff6005c0f888131a1e26b440784351012348e28289009a1f07c440981e51002344c6874d21833a1fea68fc1e903ee20044098091079e29b268ec3d3101d346e0fd8b5d031633ec3fd4d19811a2a0268bc3b505c60df268ac27501b5344e2798d11833a204262ec0a718b9343e048880d1a1a06443fe80651a22202468781869a2302343fc810501222034038834b086a333c40785d70bb61a1467e81f1100a2acc4094d0f802e019c19f4d0d876a0edc685c80b194e2022684c80d06ca341e0cf8810952b04a454a4d05900627ec3fd4d0383a2086a680c27301d6038267fc10703d21a1267ec1ef140d29d60f381ed100229d43ff4cfb8322200c12787fc96530bac5944cf9814a032267bc7f519eb2e6c3fb4cf389f62f2265fc2d31005033e06787f496db0eec4094b5b945a1a5e16b88028cbb02141f3439b832a1ff40a780850cba19a434b86570d020f141a583e70736136c5b086ad0ffe081c5ad880502221fd40c48475849e200a1cdc34b0d2a297c1cd880b08ea10cc40747a587a6099a322c24b1005121e22a89c888670edc24386970cba195c334832f16da0b7c170838f0866201a243c10103d602141db85510aa6148c2d78645065e195c3368b6d07ce0e3c2468c33090e00543fb810d021620143fa825b019d191616f8c3308ba26ca219c19f102232fc22a87f715fa043408587fb100a1fd4219818f0ff910ce12d863c87370b9440582e1100e0b7c0cf881103d602141db85f3143e10cc33786450c520e3c1cd855109b6138c3fe87a5101e32fc57e87fb038a33c65b087fe8f4b021424783e68f23066c3fd439b85ca0b843f7853f073518f608080cc89df18f413d44e989de13a23c2c36317711b8624a848f1189151e37085470e411b6e2a186da8f031e143d282930f211c3e3c28297052a1e02382c6f70e0a1c3a37bc6e50ded33be03d81308e6b2fd439a4ced88d602ea675c6dd01661b0a43dcb3d10f522066758881072a2032675c3970722202a642c3d9190a141400b833e99d300dc1934b6380e62d8a673c02d017d33961c88cd90a4e338e335865f06f9338611d8a1699bf00d405f4cd987220f8a3dbc5b10f6d335e03f835b15b524061ec833e90732d845ae81de906f20c44808191125920c60cc819d11c91b9e3738199033e20c2373c83710711b9637286e690e706740cc88be90db21cc66c819510d923a605580e08eff335c474444d852e1dfa1d1c3a3089a32fa66ec035017b027405e4cdb86c21352168c2d10b11))) (q (q (ReplayFast.packedGroup 6 0x29c054812d014a1fdc086805904b61ff40a4806102020ecc0378171101e20342ff8cce8373159c2b5852d0b72160a0b8c3b907862034404809105e62e54684880082930404038807f00de0f3c406412d814a1fdc086829104b61ff40538059012a004c0808813029201c403f806f101a0f2c1e683c91012203c40584e30b62111409686990cc6328c53b81658a460b143ff412d80fe20341e6880f0792202c222805b0c1a19fc06c847901d6123409689c10ff105264098165014a1fdc02c810d04b61ff40b885f30cca287c3408177002a052440781b909c6137c4048811194e0cec635880b06c620342228bc9100d06e62d8829104b61ff405380a500b2004c0808ca30a460b143ff8ae316fd05260b88015157a20244018caf04b61ff427180a50fee01640868a1f02ee0a4405480a7001a004c11d825316fe05f42c187ff029206545ce87fb100212b40dc8b4082e30f141e08d0a82cb04040b285970199059640980a50fee0434148825b0ffa02a40538059012a005400680130b0612cc25582c50ffe0a3c0a68275059206940d581c30a4e202c1a480610c1a036c0b884430ff626cc0b2880f0b8a16c43d14349802a04041d983bb078a0e24406880907d62a9a164c059012a189c505860d0bd6036c1e283c1088620244e4880a858b0a240e0425b88ea096a12fc4ff0a0e160a0dec101019901660f1801300b20614162881304be20240de8059020208b416485570ab2085c05484130fea122c60642c980b2078c0098186858b01640f18013030a07dc162880484bf016412f8b3300b200540fb8d2310250b16322805884bf01640f1825b802606120dec05903c6004c0c28059037a204c0fb8b32837b06f41ec83db1012203c51c801300b2078c162818d014a02a412f825b100a321c30242c5837a0f6440483d510160b941ed880f079e203402c805f012a005400684db09e620441a4832f0caa18241628273045e2e1410b80ad0fed0b160de855f07b6203c1ec880900b2078c00981c10ffe07bc4028a71147106f602c81e3002606f40e087ff03de20140c38d131a0906f60f18059002a0034009822f037a061c10bc4fd18e906f600a800d045e01640f18013020202a420980ad0fea06f42828809051210d452e880e837b06342b682b5173a303a02cc015001a1ff40f981e703da201440087ff037a08bc1418059139a06443fd40598ffa07cc402805903ea204c10b8a95101d085e3fe81ed0ffe07d440985311016148c0f98805037a0a0c3fb827303ce200402c8b4b0ff2017c04a8015088a2e14305860f0bb619941bf800305ca202460e8341054506f63fe81e7100204040f1805903e6201403781ed0ffe07d44098015002607042018217057e2c5411685bd19c6155c40780a91202268c3fa40598ffa29d440681ed0ffe079c40081f3100a07d4409805903c60254009810107b6203c0de8cf1059227d416281c1047608b43fc82cb05a614bc2498c5f04ba28c43fa4cf183ea204c1ea880b07b2202417283db101e07b43ff81e7100207cc402805f012a00540068273045e0a0c3fb8445170a182c307866506fe148c4e687fb029233c20dec1f510260f5440583d910120b941ed880f03da1ffc0f3880103e620140f180950026156c0de81c103a209cc14187fb0fee05245c2860b19e300840054a7583ea204c08083cf14e9338e2dd852f0b0518f608a863d049a2012670c113021e33da642c3b900fe349a59ec0c90fe924761dd83dd1016220448e852705c6338a1bec017067e329c480833b07660f5c4058813101e0df43fe81570ffe149c6428363100e2cf424782e319c61a7a642c14f1a221fea1bec3d7101e0ecc1be8d2a934304244d0437d86c6201c59e848f05c61a7c33581910cbe1fec1be81510a4e1ffa635c365154d2f0e1dd83c5101a2e2653e880896b72004104819f102213cc592c6ad0f2118160f787fe8bfb044403f8605165e175c2ed86530bfa03140038b251026321440483b70d2a33f426d8cf0965f01fc641880705d600ec1a0834b06ba202440884f906751816088807f0006000401080c50ff618144ff8b5d0cb6136c34a88090a0a204c592c3bb03ee281a57ac5d70d0a2b2e40281110fea043467a4a1182020322502cb5b0ff1073e11680a9039d247603f83dd101622041da83e08cb307fc50842a380f600ea14dc09102022bd4401425584aa045408488050ff232fc565425583e20f1412a807f143e05dc08084350fea346c3fe8ce10199095608084350fea0324066822d015233ec5928bdb0ff5051e1a18a0481ab07ec10e81c3043e15245e183b706560f4c133880b14be195432c8a0b0cbe1a040a384f705461ffc0f8852714ee1a842aa81a904e60a6c06a88050fee2e2412a42a383f6070c1e9880b14be1954505814703a232ac0ab87fb123a31e4151880519f607dc3fa81110d41051e5b081870ffe051c551c1f118d5099e26d82670ffa153e0fd88390439099e08084e310260f6c0bcc1ff00dd045e64188068203099c3fe854f101a04041dc880f0252201409387f5047e04743fc8123165e01fc24a8d25146104060808805024a04a44d287f48203153c406807f02f2045c3fc82670ffa04040f980610c2e2a8c3fa8127101e124c09b8d2580c601a416582cd043e2002551c2670ffa153c406807f0202) (ReplayFast.packedGroup 6 0x147c28e829f1012138c133881303221fec0e88cbf179e267c2b183d515710a7e26d82590ffa104c4068101065201bc1eb829f07b2204a14fc80f10160ed403f82cb03ea32fc40285b1022a287c321817b053d104e08081171026138c5c4425989b6153a0d2c1a509b6104a0d2c059020209640cc819d08261ff43fd880314da1ac40a78251049e27ec1d98247034a2ca44038359085e261c404442f900e201440983d707a20f2c19a880f0b8a0ec444087b684b304040ff806f04b2104e0cc819d0ffa2d743fd42598202052440683d510160f644048a5f0cb6177c1ed880f06ba01fc0cc87fd0a0600ec02c80230042201c3fd86b1029e2ca412c8a3887d720043fd838d83f217a21a4c1eb140d0bce10e81c315450b2668e880a858b0edc1a18a4e857f2d743fd8d11054f0df453142a187ae0cfc1ad807f002e0b7c17382ef100e202c1da8b6118aa1ffc672881285372f74048880d051f200c11d824f0496094412387f50bfa201213bcd0d04bf2f5c1278d0e84b70f24583423d8ffe041c67e4117847a045a129c435167909061738784847b07fc04883cf020201ba0decbb507f906963fa807d100201fc4068101034a29f4404807b0ff201c40de8ae7181906f603e880100f606e634b87f8834b01f440081fb182905de02c8a1082e304245aa41498122196209cc39f07fd04b6080811703fe17fa08bc801032a2d6c3fe40db87a631ba062c531109102b652f880a80b716f44ca405980b2202406d8d0e80b3016c06d87f5025a1ff411f880500b2044c082880f0ff20f5c5a58cce80b3036c3fa805b025a1ff4401823f100a045c06284db0476016400a800d020204e40ca880114fa0b4c40682c7057e01fc2d78593045e06640c888110ff613ac2788583102602b450f86810aaa148c4e6413983fa333a096c0c500b608ec00984f91446172440841178766031402d823b01b61fd40098101022e01940968811033e06644008a6d0ff904b627c84f10ffa204c11f81950776201440081651019045e08081850ffa06640ca8811100213c45e18812818b005419f80db018a1fd202dc0db0fea016c062c3d71349016e00a8337018a18042ee805b0ffa045c400807d025a203403e8c83033e201c64c8810825b0d941b0881114a2201a08bc013020204b40fd814880b7031430085dd032a045c400805b0259045e0cc881106ca0d8c08b880c818b05c440280c500ba04b44008d0d040e04e2062c0db0fea0254062417181b61fd404a8111018904b606d87f500b2025400a817103fe07ec0fe81f910261ff440287ff022204b4503807f101a0cdc1b2881109be2dfc0bb860315fd05c606d87f500b20254080806f00e202343fc810513f904e6080806f01b61fd40098113020a042c40787f90fee04e4055825f030d05265e188130a0a061a096c61b14d62dfa06dc12d01b6204c10487fd03fe333a06dc149025a02a40538059034a20040fd87fd01b606e40cc881102e226f44044171878a17ac03f807b02e220320dcc12d034a20040fd87fd014a1fdc0fe880503f21ffc13a80a7051e06e440484e30dfd06e6096806d002a0cfa06dc0a50fee04b40d2880103fa20140fc87ff04ea07ec3fe814d029201b402c8095002a282c30481ab01b6148c2938443071a202a0d2c1950ffa200c12781bc829304b403680a50fee040c08687f9100a2d2c1038d0d100104b6080814900de01c4096880504b61ff405287f70152029c02c8015033220440d28809137e0d041b18365100e203401181951006200412682d3169616d43fc8103054632142eb880f0d0a16f45b641a5820205240378071025a201412d87fd014a1fdc02c8095002a069440984e3032a0f144008b4b01221fe440681031006018450f86a1049a2b54169860d0d02202c13985b501b616bc22185550a460e320d2c25b0ffa05240cc8811025a201405480a709d206943ff856b014e02a42748ce30acd069600a80a5014e02a40a4810100de096c3fe8199102213a40dc8071025a20143fb8059012a068411e8583048216f4407810f00c217cc3068665034a202c29682f2848304045e3824d100508f62dd825d178d06963f782e5088a2e141bf82770a521494217417185361fe20b2caf310050526033812d100a096c3fe8195100232fc10f412d814a1fdc0538059012a004c148810d025a05240b8860d034a0ecc1ec83db07aa17cc404880f101619942228b8505ca09d40b2837e834b04b412d87fd0152029c0d284e91a5506960b8860d025a052405287f7021a0a4412d87fd0152029c04a8015002606e412981a510160b2416289b30ffe110c68a41a5802a04b412989011012052405287f700b2043412d87fd014e02a40dc85f30cca287c31481710c821834148809500260b9415382c50ada1ffc2d785b9029a09d415081a50b06188c06d8241047a128c2a08446854f0404291837f08860d242c1852f054d0d262dc848a84a704b40a480a50fee0164086825b0ffa005405380a9037217cc33281710c1a0a4404a8013101e0d244058445170a09d43ff82c50a460dfc172825286931fdc16482f3871a11741c442c98a4614c4153c2a70ffd06e60dc880f0786094e48088088373240440481b9077a202a0b8c12d029202943fb810d0152029c02c806102e20edc1da880910160bcc6534171802a)) (q (ReplayFast.packedGroup 6 0x1a1202fc09f19390166040834880731bdc382829705321be2002c08315d1000e04481d31685000600080030ffa079c0f981ed0322200440287ff0ff6200c1698d028007000402f8101000620140f48d1f1002203414780d48003000402c88090072019c00287fd01860eec1da881310160bbc0cc8aa11021030e01c880d0122333a002c039000a1fec25b805910120ee41dd880f102614141504059876e0f141e1880d102604b44074005829e00e40328187000a20040cf8811172613cc1a78808800b00e4032810101222f0c4068813076e14144044001800a00043fe80038c8a05dc01c8065030a062c4f287fb033a204427c80c3101100060bb87f5007201c40338195033220044088091011a20343fc81050d0a281c2eb8657190601644038003000227f40bd86950236202202cc03900e22a2a002c1770fea00e40388067100a044406788010122203402c87fd047e0664002881080b3033c4008059100a035635887fb004200e414d81770fea0244406811100e206745118cab102205643ff84f719fa176c59740cf80b2066c0ca80cf0ff6053c3fe40cf807201940ca81850ff9016640280cf0ffa08ec0bb87f5022200e403880650d0a281c308865713fe016414780d51002201c0cf819b10221fec5c986ad1012136c162405982ee1fd4088803900e20164080880d167202443fc880113f20b3414e87f71a0233ba06ac059051e2004401824704a21e440a78b28819f08ec0bb87f5100a044401c807100ce06640ca88111002024440680058d0a281c4fe85d70c3600040028c83007605f4403834b09b62bac40440ad868226d201cc0391a1a00e403e80ad03c60824100820710261ffc40280cf101a0eec06a88090696067c0cd88110ff6053c1cd814d09b6154c2a885b10a4e203c4058b2b0866051c403414d80720354404819b0ff6097c40140d581aa033c40680ad04021ffc104881300da053464c84f9100e0ca4133880a829b341c01c40d5807202b40f180cf101a067c4088165101203540a6416589f20df4150880e829b033c08bc32b06d1036e24e80da819f00e468380cf14f2202206ac19b0ff6053c59540cf819e00e40cd87fb04ee200a067c0ad0412204c103880503c601b401c818101aa202c10e880705c2033a06ac81305ca033e26d83c500fa0164080819b0ff62cac4038345065e195c0648a0702221fd2056c03900fa0404056880d1402202c0678809077a0b940cd81170ff6200c40986ad13f6278c12781eb09b620143fa8111140e195c1a6832e819f02b4406810114ad02b601c8d07007204040568809076e033c26d84f3102607ac0cd87fb10060e6c4fd89e3049e154c40287f50b62044440786a110160f4c03740cf964a00e2056c4f9054d00e640081a5102202b406a880d00721ff40fd84f9057d00e606a880d100204040a68039077605e201cc801007205943ff81ed01aa203403f8183140e186c5bf823b029a0164080806f03fa033c4024183900620045628aca829b05943ff814d03da200c06a880d00fe2004056806d07660f5c1e883d9101e202c40981830c7a044c3fa4183943e18a4179416583220faa06ac801034a204405683cb06ca06f2056c039034a204440480ad01aa045c4098165037a0d9c40382e106ce201c0118341078a0cbc32d85df037105960c181a510220354056880903a2202c10e8807068a20240d28811015a03540e8880b043a201c170811710260f1401c832f0cae05940fa821f100a1fe40fc807b047908761b38bbc83eb03540808a0883a3202406a811710260f1401c82e5069a0cbc32a8a0b043e086c0fc81c30ffe05345514183941a1ff206ac809101a0edc03f80ad00b2040453687fd01aa060c3ff821f0bda07f44098805159633f430d8a170476033e11f80ce8307040453940d5815a040453687fd101203540bcc179102503561db834b00fe00e40fa81910ff6200c16b82d30ff22014083838d0ffe2bd467e8657065e000c01d40ad901201b410f8a67076600e406a87fd0d2e1fe403d8183101a074440983db015a203c32b8b51197e20120e8c1f503221fec40181d105a61ffc56582550d420b220c1c06d00b204042ff8253101d02b608b83d5015a203206aca67034a00e41d9806d102220e4279881301aa203412d821d0306281210eccab0d62077a0c1c07b00b204040c18987100e0d9c1d483f9103611843b7831f09a631e206ac1a51022035440782550ffe0a3c655403984b21ff401c85ed1026138c404821d053e20341e581bc853f00e45f581a5102200e42f6881304b21ff4271880909b60874194880b0ffe099c31c880684cf149c1ee83c100460d4c4408661097e147210ec34104b21ff40d28811007217b440981f506ca0d8c4068807043a040453987ff09b6329c4068101123a123424a81430ff108761eb837d101d00e612c87fd09b60694408803915a20874409806d03c607f40fc84e30ffe202457588070046099c19c832905be202c14f81bd10190a7e1e0807f06a63392133c1a510220d041b2880d00fe0eec57a81b9854606e201cc2590ffa136c0d2881102020854209880d053e099c40480390ffe07b41be880f07ae01ba1bec363100e33846424039834a20441b1805902020744539803906620df400c426784ce348214fc1a504b21ff410a84db1022) (q (ReplayFast.packedGroup 6 0xbe2198c2ef06620a3a40cccd303b1204e24584a090231c942a1874e8fa310f4377477d8efa1c2a2a3ca350fa10e061c0853a8a4f149c2a345458dc615143a746e98dd205ec391480f85321b5a404c35f101120360bd86d09017220443d887890130d5c1ad8980900f081c666480587b216fa401ca15015d200630d81910f311ffe3a383df0e491ff61ad835712711fee0bd87988ff3288c59882dc8fef01d44f841cb91ca20cc0e589148feb0d3449d47ef80ca01a409e47ed866e0bca3f2c01f003a000209bc07b026d1f6e1ab834d160a066c48247d786360fe23e7c3f905e50be62bf82f88f9b2aec5a28bb28f931ad465785c28f8b01b450747bb811e0ffa3dcc1ff0acd12d659384b518c510ee21d86c88e13059c3df467f832a23522f4c195129115d62aa87328a7f14fc39244af81062152254c4a90ae910863678c010e1100a60398028810b02142f4433980e60ce209ac0830269028e21080a28243048433f40d58a360352186c4af0619127613f849c818f095c06342b780d20ada014c02915bd0bb600f82ec8f03020467f40058212001209ac10902691bee2d48b688abf10ec37d45078af2141a180c035064d088618082ff0e39075e0eb82208a27144c3e4447388e6157a092c127024a170a387c70f0f011e663f28799104e22b21bcc40906f10bd61e382f48e571cac0ec46a382461a8a3dbc08b03b91ed60458c0a8f5301a4612479b92022af42df430d861a13523cbcc8b1572156c1c34791824e09aa2a0c7570a821b8a3c4c4611795028e0518c4e8f0b01b419f478380ca01b41ff435381f60d4a3bec6d1025e1d12395cc0b03b91c464ea8c4c8e0b165415e847d0b851bfe5b086ad03b1157e2af87ce85670aec03742b185620acc03746f985ce30722dcc1d90b72077237bc12900dd1b6e21f87468c8f286c3238a3289af08a460d82b5089b2e6c13542d1854a30a2149c47105a107461498783052607443cb429389ae0a4c22687888a131424583469390a61702253c6870d26129a363c06515f11af6033806b0275037e44c819b111d037611482b501ba037c3bd46b9950e0762283c57d0b02141a358c0b30d8d1a8e58080e30462274a350c87710fa10d441f469986061c42284c9b50a11080e0b384a5044a15d45fb41c18382212410185c08d2f022c1fe46818aae2dea33fc28301c9199662e80c88cc7218c0c8885a8cc30644449465b90e6231c0c888d28cb3110c1c3465588860362270c97b126a13844bc45f78bee229a261c543094a130a322c58f0b39190e47d88e509c6240a320c4b30aae2fea206c40d131d18f62c1828519850876156821c893b080c24e431186221352313c51b0b35188e1c98a648c37186c40e461f8c3e03c407788568c3f0004076882c84fb034c13e461b904a03cc07688188bff1164230841487cb17fc1f2460f88a20f4c6344605850e03a22b6c4930ad9180e3be82130f6918061da839307c217fe51580428bfb10b421589588bef10ac21689748be7020c4d045f18b82122a2f7c94b085a22622f4c3bb07cd172e3e28cdf09b117261d78b0c8b7300bc0b944bb931a1f6c21b87cc836712ec0d98536821716e40858105022222ba2dcc5b90206043444345b9910a220a2cbc0b30ee515ce1ea8c888adb0ed404181710d710a06090828111d11586031806b0801131e2528167098d157e23b87d68ab3291c135455581661b52160c2c112c115462a880fe8aa7086c4a6455188be0faa2a7c1e5140d14f604884008a5b01ec039882a8a5310a421588a48a4f151436d452582ce29ec2868c168a3f0aec2b0450783f61422263c50d098d141609180e489af11343cd40bf802a004405f430b89ae0c2a281c36519b513fe06986a3143913f601b84d30d791316059872a8737089c0b3839a896f1fb429e87e683e71d3c29e875683df07cc0f7891489571d1c386812f0da912762bd858116bd031e05380c6868b040c1a2447b820631da0dec0230379068e2a081a288eb06545a94447877a2ea2219c3911a2d10be0488ad2882701cc65943f381da324a1f5c11f13d10f760458c22856f0adc63e42ed812e0bb21cdc53d18850e2e29a853b07b22f8a1bec16f148a05ca1a9c08716190d3e1b08a9e8203115408043498066277a1a2c07519a90ce60e38cca865f0f245de432b88aa26ca192c2050a622c4217ac1150be10bce1a6835706b625f216dc20703150b261b88a9106dd0b1628c859e857f129417a42a78d021542150c2bb17150a7e288817b127d0a760aa84cf16150a6e2ab8b06851f14ec29a82050ad509de3dc87ba84eb02340a1426784660bc212fc91504ea248210ec21d0b85096e0b3825484b300a418285e7008109562e585ad0d1618dc2b984c484a704140994251844e261211fc4f314fd08f62c9847b0abe16fa10ec2db05b22eb42e04201806a2ff419241fb85e20cda0fac065159d07b636880b30e5d079e4ce899706d1074614982990f5106f61ab8c9114260a8a0dccaa50c3e2a5a0d2c0990bed061e0358b58830717bc6328286830300b4604417d805a013a0bcc2f1067505de0bb819b032223220bbc8c1032a22fa0b2c1b503bd053e0a789470322244a0a7c199033a23aa0a6c015002202da0a3c3c907420e2a096c3d3168d040609183f281ab15dc58b40cf82521222061c3b9022a) (ReplayFast.packedGroup 6 0xfb40248915018b07942f94049806202240328ba103aa2c445e684d318b500160448917004e24a41dc83ed0cba021c4658027125219b432b80050112245c013892900ce07a40f581e5124224bc48a853100920e2400b82df05ee031434a85bb09b6060a024c089122e079448a81eb009224ba106c92b0a66083449382ef048220cc044891703d6079449789150ae601260248325174123062ed8412848324ac013892907720fb40388aa907da104a106c02712520ee41f688bf0cda19ac2ed864f0cbe083448b8089082620ca106c1eb03ca08344a8892f07da009c494850b0482248c011839105c610cc183819b094d22fe1f68027125201c41f083931066022432e89168a67009c494892b077214cc4198089010e245c45f88cb004e24a4002c0050cd122fe1f680270cba24a2299c92b0a66183e21588948a67009c494892b077201c403380650a66232c68c89170c1e1e963538b9b1175183e1f68027125201c433483e1010a11d41cb892f0482248a061c01d122e009c49483b907da01c403283930c020f840e181c70cd22e8448a86a701862cfc45d8283124114ce0138929125600141f680710bae32ca1f6c0271252019c1a08351068e248c5138924878b21941afc09f124d01de298849d0f4a13a45c8402780e2022c419801d00ee24bc013808f0075009e03b892f004e023e1ab835f069a248c49682411249009e04788cb117e177430b85d90bc2175c303808f1196022c4198091122e01c4032802710ca03cc4708b0902620ce447281c3059a245459f8151124209cc5908a8f1175009e2ec85e100ee24bc0458833003a023c4658091122e01c403183c507da2494214892b013e00fc0138339038614ca04fc0eb01de22ec04f8bc08a67239426ac32512290fb64da809107d90f160488927078a249438d83ed86ca25421e2c5d70ca601dc497808f1196024448b83bd196a1e0421484db12422acc49540779182248c048891703d6022c419801d011e232c03883570546175c03b892b078e0424342407780e202440458833011e232c4608923003a0d5c1518ba10bba185c2ec85e10bb6245c033806507da22ec077810300520ce4020803f0262069403b8927122a0e3c0e182cd10ca0f143078b3f16222484019892504fe14cc5e682ef0a0626fc26a43ed8bb217842eb88c11246024448b81eb011620cc00e808f119601c41f687810d0a24840828895014a231c1ca892708aa323c1f580eb067223261418914918f010c02081c701d62d3448a43ed80c601941e283c1124a249c5c0845507da2712460c091122e07ac0458833003a023c4658071145224941e2834d0546175c34288bf82060414457c8bb17362252389c66917751ac60b18c2c8ab316542ac8bce83eb1ac438940af8d7a07d45f78a81015d22b603d89f2914f134c18f48a589a6225a44ec45519411bde1e686f69137003c57248998886120244bc2f30e35224e17983690e3518ae4ee8a1c8347084c0b181a30c563182447c5b515851aee35d87ac91170d6c485488782ce1d3a442c16b02d20062138c26f0b2209c20ccc199033e065449f419992b6066448d48838856225a440c19f0332246243ec4cf17b51dae0b381630ed5204e22c88128b0f1d2c2c38bc890f72a6c595487989e22d123a5c3b507221a7a383c02300761cdc03d88ce8a8f30d44db447388e6151a371c8790dc61b622fec5fd113a10a444d45f78bee1d7c0cd819511151b8e10986e28ddf1d2c37782970e0d21e6109870c8cc30bc43cd45f78ebe10b4330888c8a5314a42fb4877835e077a42bc0cb1872003400a885690e701b45304867938a315a406c80d0d8909d613a80691459218e6558bdd03b5217660f8424851f31a4147484b83fa276a411c2db14fe276a1a5c61f06962082360c5910b3916fe55d8b450b7d15ae1e7856a855708b44ec42618b2a0aac1308b7684c715e413146bb84261dd22f8c5f11765187e30f88b50c3e208c42546ad98ce31544ed44b1896205a426c43d1829a2e620afc9b702bd0e2e1e8838a8b6f1b042db426595ee1aec356826500d2032241ec84d0c3632ec41e427b81a609ea380c66513aa03222d2c5a90b4a1c02131c57d0b02098a42bc46706461092370c22916250fd611486e107ea0ad43494853879e0da20afc15f10311b8611482b5162512d63708910866708a425a433186660cc238cc01717e11ade4bb84e312651a6601986b7016d189e221899c89af2c341b442fd8e421cb417e87188443088434c42bf8a1a0afa1c0c4b90701035606a862685eb07dc17a444d8b2a135a10bc217089921264ca8bd0908f27145f2444d84521134144460180f2180241fc7ef05b9172e62685ca84c3312c5238260905b15d400043e580f20f920e8c1d1065a1c3a0b2cbc500620592415c86703222172413cc7311f1100e61a89e0837f100c0df42b3857a0aca3f6c7ed0e351d863c18aec8a1312cc2844681994e1a02253c4a717551a0648085388aaf15742ad806e83af00bc0eb44c38b26155c14d86810b820f4c1578482880f101c205876086070c0c2614825984e0b222f8cc7f0acd171640f88470001100e0dd840300d201b42ae85f10b8914de29b853909720e1a3dec7d50a861ef240ec7ff0e350636036818c8d331c4c34c871889bf01b45ff44dd89be137449842f98b02))))) (q (q (q (ReplayFast.packedGroup 6 0x1162218045008e22ec024883301de03c44658865011a017c03bc0331741017e0028443008a011c45d8049106603c443280a108b62a4a024c0050886011c22d88bb008a03ac04388cb01da21940508ce6808f011407580271252010449583b9000a018c055828101c224841428115122a011c4198089010e245c46588b109260b3430b8136808f001402280eb05022484055806301c20a1448a8041125604540138929077201c41068cfc808b009c494804112560ee40028071008a20cc02388cb011a245c0248059112a01dc662805f117501de00e860d0bca0184107803e80bf023448b83ed00b628f202cc0a714850126020892b000a043c08981151176225449082571645011e00280471242031c44a8041085624aa023c041125604240138929092601144198071026601044958109004e24a424983b907da01c430886190cf619bc23c83e10b5e16c41c9892f0ad2249c29881ef0d0901160138929008224ac1dc800500e202240438917119601140638921059a07a409a87a50c2101160138929008224ac04388cb0926022448b83ed00e2019c44a82530c2a18642ed84350cde1c1c02c8925010a248c57584f1125d010600283ed004e24a403880c31196079402089230e0e008c2eb85d90bba181c2f08617009222ec0228aad137204cc419848d0112271448b8443059a0364490809b019d011602388330186232c02488bb01da219401680050142011405b40498082248c1f6802701861c1c2eb864b008a001449480630156038c5f3805e808f010449183ed004e030c38385d70c96011446580051252018c07780771176249c05580e308862f22022c045117603ac0208923000a030c46581e507da009c49480710e0e008c57085d70bba26e441986070c2e02240998917091a0b344e289210886031c06c809b1129011607580411246001406188cb03ca15fc2bd858107da009c494807100ca1c1c57085db106602240248045008e245c31e8b81122a249c1da854e83cb041c0828921019f031c44a40418186232c013892900ce018c0678895020a1254216892505ce0cdc1b180590bba177c30b866f17d20794493804100ef03cc03b41e5804e24a41da88be839b11ec45d40cf800a029c52340c3819e248c03380651692245c0318b0f106600142bd858107da009c49484130bae1884061838f0726249c174889d186622ec29181cd147a03c443280a1006a00641a4815d11ca071448a41cd800a01940e181cd038e239448a8153006e08bc0dd40cf80ce01945a4891700c62c3c41980050af616041f68027125201c41cb80cf11762b845b180f10386073443288e5014200cc1a48a5305be12fc4c440cf80c601940338b0f1066009c49483971692245c1f6805b16c5017e221805e80b700142bf857b0b0201940e181c700b5017e5e4892680b718f448a405987da104c020c83301122542010c49514d20a8a002c0591246010441980871196009c49484950112245c00283ed00e2018c0f28925076e016c49781eb010a10b466b8669112a007c01087810d0a033443288e51242040c04e825d11760bac1a4845300bd016e013892903ca24941db80411066021c4658089122e0014067805b1241033e3c0871280b7019c2de805b08b2033a0f2c05912460104419808900ce0b9c19b836312a101660208833010e232c0138929092a022448b800507da0bec02487070bbe19bc042874b125e249c17789b5157a13c41b8404183ca248c02c8067000a019402088cb1692245c1f680271252104c5b185d70bbe070c0e681c70c9619bc47289150d4a2c4449785230a6210cc49341e580b2019c00280650082232c5a4891701870fb45b181c3039a071c4728915006e2f342698474813f0ed44934059800a009c4948393124e0e5c1d189228083007400283ed004e24a424a82a30bb217742ef85e10c2e19bc1a288bb013e248c020838f07260162020c3ed004e24a40388063176e01041f08865076a0d7a04fc01d07da0a8c2ef866f0bb217840138929092a00140318397155a1d2c5db83c480ef027c43240599982249a024c92507da01c401180490076175c2ef85db0cde009c49480871196022448b83b707da01c466c83e7124e123408088bb02061e0402c854f124224bc03b891480930bec01383ed06d61c6a002c027125224ac2478027125224ac1f6800510660904465808d122e007402489270186083c3004049811a245c024802712520ee41f6807103ca0f843358ba10bc229940e181c709a907960468917004e24a41dc807100ce018c1c783970572248c48a82e9171a07941c4852305ee282c31485eb1706043c44a8cf911750bde17481c511ca2bf423a4241804e24a41f682410be50ae61c783970ae60ba44914241821201242a4802712520ee41f6807100ce1fcc106866d0cfa0f841c7839307320e5c493892305d22e342b9844303de0ae423c420d87da2302024c92f0092245c046818391960fb401389290d3a23043364049804e24a41dc83ed00e207ac04286690d0a1a9c08988ae800b0834492892b07da009c4948089010e245c4658005009224bc0f585f28093249c17280871196022448b8027125224ac1f6854903060124491418380461d2c1c8866d0cd615b40cf819b0c9e197c0f28307094e10ca024c0871196022448b80271252) (ReplayFast.packedGroup 6 0x16e01488650232047c0e688ca804f00141e48139004e0fc41ce8923007b0d5c38d4027800a009c197836100ed009e246802910ca007c491846106ae106401d85dd0ce610a42208925180a0bbc635892d15ae144a003c02910ca009c003892900522194012809f05d2043402d8413147a0e3c2ec81c30b9a02d420b810f007a00dc0ba832109a60dba087c02910ca00944948007013e043420985d90b9a02d420b8a3d0386016c1c78c05007a00dc0ba84d1021e245c0e38a3f1229043e0028c6c807b070c01e800517422d0c0e5410d868e02b4492409f925200a44328025124e0e4c1ad805a80f30f7c38d4007925200a44328025007a248c55685e30bf2001c1a08343124a01e44da80b50762105c04f87fe800f24a44918029000e219203cc02910ca009e04b8099115d001e55685e30bf201e420c8a97000e009a06cc02910ca0094209805b071e267444e844311760216014886501e202642eb85d90c0e178406c802910ca03c4002810f021a24ac49083d316ea2d2c042405f84c2117c02f40f988d62fe2077c02910ca03b40774081800a28041e4802910ca182c5478081122e29cc0fe825e810300a443280990206182c06c8443010204cc24683c90922120c49540f783fe082c48b80c7124103be014886502062a94494807b192206944958923192a26644928443069a11ea070c1030052219404c889500f60bb40d2860b1246036406bc4431331031e04085c6813f027c173848d125200a4432801f00fe031c19b83b301ae24b41ae8ada81af24a404f82e7018e26d449380cf066e0f5c4958c1d125e0ecc31c84db00fe00a4432801f091a13f417a89a9124219ac2f08ba101c2035c41940e1805221941f28bb70386086446540d785ce00c455540cf871e0e4c19080311065031e494807f0052219400f848d000a0d041b1803b0bba177c30b866f018e0f9c1d983bb00de24bc0ff8950818f1234062892b094210ac08c8894818b00a44328127023a048c44a88cb117603b412940c38e6e29543a5409f924600a443284190e65021e24d892a8053021c01484610175027601182a281370e9449383b506820d8c496807f013a19a434281e30136312204ec38f074a027c1f0408788ca00a2042c9150672245a024c3cb0eb100a60438029073e012202dc41300e62b72024c08700b600a604380c3018e24b402480c5013a0214491892705c60d040148073072a03ac4c484c111ca00cc0a240c7818a0274491892705c6021c042834106ca24941de80c71066104c1ca85d70852192c495837b079a049c27d40c7924e02140438365124a0ef404e8923000a03140118341018e03ac07c80f7119622ec03d82a3037a040c2eb892b0d0a0f3409381e300dd031e0168049028a03160438085112a03141b280a0818b22540438049085610b44958925079a031405f84bb0b3e0cfa062c927013a248c04380eb0052030e54e8832817b104c4a888370e6220ca04ec087010a0d84492809d085a225204ec04919b9021e0248087124600d405e8895013a02862168924813b24a43a3849511960274495804907ae2a244d384ba813b01242158895013a021c6278922810f24a4061892b091e0ee404388cb0e6e06f42ef80eb0cde028434f4087818624ac494860f000a046404340c3800a030c465811d1252021e043813c81870bec4948085092a031444a812706d20dc439b89c30bae1774221864b13da185c2c380c3124e22ec1778ca708a20d144de8833005a3162062c929092a020c04283410e6e17742ef86170cde094c07580a107d1030e1eb8101024633cc49340a1800a0e3c1cb817d1065026e5128836810f03ac07c8ae11065021613b8049809224a404d835b0e2e0284492808505ce0124494809b091e2ad44954085809224a404d80a1124a248c22d80870e6e177c337874b010902860248929068e1c6c04dc0491252028404d892308b603140618924818b1cdc2ef866f010e1d2c4938ca7133a13c41c7892f07761a7a061c09b0092045a04dc0a106c6026a05bc3b9091e335a050c0491252001404d80a1016e0cd40618495091e232c495811d02862a242c9821c81871b6c3a440b785922094035892b04d2183a050c9a708b6017a04dc925085210b44958a4b1129021e24a848f1196272c4954085936a249a038c73707220b8c4a285d880930124038892708b6248c233805f134e2a7441983950e3e10fc393407788522492038c46700b7001402d405f8902139c495405b87920ffa024c467000a0d3c492842912560f341ff404788d60fe2022ca291249010e07d88ca8083290c44a4027872e0962002c0451066022448b80411256010c465802712520fb40628915000a07545d04005808a20cc0448917008224ac02188cb0212009c494849307720014038806502ba06ec13f8921059a32da022c0411256060c021c04112560014033806300ca2c3c0468833122e011c43280490c16010c0e181c700b6245445d810f02ba06ec078809901ad010e02485e300c601940338b0f106600740228027125201c457d86230086248c493838f17190126031806500ce2c3c1068832808f018c0328067161e20cc00e808d000a15ec2c083ed004e24a405080470092054c1a482df12a205cc0b684bf09a6070c491839715f6179c1834049811a2e82023c08d00ed)) (q (ReplayFast.packedGroup 6 0x1fc26d80031196009c17a8920804f01b4563402581f620ca003c0031196001c08c8005004a04f401280070052118400188cb02322194002813b019a2e6c3b7826d117611643b2843b188a034c2af40258006232c003811908ca009402f80cc804b119400188cb000e04640028142800f028444a40038086000c4948007106600ac4918005004a0e3c58680270012249c1738469019d009601280031252124c0418009124e0efc08485cf0056248c01380430df224bc0f58041122d010e02189248083000c00388330056248c01881f1122a0ebc5a7402b8006009449484930012030c4934027804a000c49484930106002449383bf005221941a08027124600ac171839107c219b43278c8c804f010c49283410006001c41980251252124c084802910ca0014020809b01d62c32001c0270012249c0018923004a0efc084804c808710a4012402783c600940218077068200141e5842b112a009c03740438006248c004871b06b22dcc49683cb067a13c427a892f160e07ec0fb81f11242127448a40278012249c08f8c9f00b5000e012804500860d040138009124e00941df810900ae22ec08f800308862fe41f5805d115a1234023405d800a078c03783cf125e07dc0f888c91241000e514892500ae22ec09580030012249c021807b0682009c01283bf021222b42f5848d0cbe111c1c783f88007029408f8029000a078c03783cf125e07ac0fb81f1122e248448a8283169a000c2a8405780f600a443280270012249c01283bf021211141f9860d0c0e018430881e302620b2c1088aed122d010e01380431176015c08f8009124e00941df810900522194002801f00f600ec2eb85dd0ca6192c0b8861703c604cc03783cf079624bc49282e5196a11bc2a6837e80af0094022c895086a0112021c0250012249c0148865088a11ea020c01f0546284c5f440278052219407580f307ba20ca012c009124e24ac01283bd076a24944948027192a248a013c92b0012249c01283bd124a0ed449483c1125e009c0148865003e0a8c2ee86170bb219342eb862100ba0ecc002841905c60c141c7839506ee0dd4419847b1176048c5f2806f0292245407b891701d6071460588e4804f0d0455b892306aa0102012c025125e023c013404190f224b2013c025125e010c4908107125600a44328005003e01ec15180810bb217740f481ef0bc2185c48b8be5004e03140918833092a22ec0e9892901da06943548922804f041c014886501e6001c58480c70262070c48b82cb085d00960218921020e00a443281f7008220cc01280750102015c491892b06820d34013404180ae248c4958005010a0d040208929079a0eac03e4085808624840fb81070052219400f807b0103279c151407d89320fea02bc043124207dc083804d86ae01ec4f3809c808724ac0048927000a04a402183cd166a2454026892305c60d5c03d809d0bae176c32589ad125e2b2452c8103020a110c45d889507d602941588ad880a3026445d404d808601341a68044809b01ec0148865003e24ac094800500860f3459a8915054617642f0804d106603cc01f83390386245c0fe8500809b175c31085db00f604a400283cd166a245414880090d5226b437b8ac1038624bc5b881e3122e2b240d481c502061872021c02910ca24a424a801f19ad01061a08351068e248c013cab71249001e014886501e6001a005c02910ca025404b804080130024495808510660dcc013809f125201f403b4009810a20cc1d383d30052219400488bb0132021441980050746248c005805300a203ac0088a97034a0e1c2fa805708862ac2005c02910ca0e8c491802b07a6002445d8099010a20cc00281c300860044017838718662394221852306ae11ec465812d03c606bc48a814b034e18942ed800b0e6e00ec170892900fa2492021c3a3124602144198005009e03ac021802910ca002445d8099152e17e408181b91252020409380e0801302144198005015a24ac1e98455024601bc00480eb17ce0394009800d002a02ac026832b162606b44d681fd063216e2004c0871252021441980ad12560f4c22a8b8f12460d440148865083200ac091800500de02bc44a8097152e17d42fd86210ca210b4492899d090e0e3c1828009016a141407a88cb092a12ba05ac52303c609cc0db81ab122902be056892b024611541e98005014a0fac56c82b1146d02b61b980871252027e03f8026810f113c00280851066021c49583a1133a01da043c3a108aa048c44e8147002a004425c80e900a20b0c24c855713ed02160148865000a009404288cb00ea03cc05a80071256021c45d84550246266450089230832027c44a8855091a040204fc455191e03e42328782810f021446580b5125600a443280f3000e026408180e1024e02042fc8a9701de248c30989990c121952040c61501010216014886500e602b4492834d0826021c45d80f1034a021400380d71245021e1b9809f1256115443f8373013e24ac22a80ad124a0f4c00380eb191e26ac0438894815b0dcc04f892b023a001409683d300520bbc05688bb08aa121c06d800701d6263c07180e5001a02ac0db82d1015d02b6177802910ca03c405680d8810f10d404340b586e6027e039802680fb0e844da8365125a01f448b81d71061009e493802910ca007c01380b71251) (ReplayFast.packedGroup 6 0x15d4027882b008e00040fb8107078e1fda00ec2dd04da2f7405d83410aea0b74052826d059620ac023811500b22c8c06681331002296c00081270386007455f812c80b3217c214805881eb021c22c846108ca1abc069826d093e03d40c48bd901ae056c61a813706dd03d6069826d05ae02ec3bf80bd0a3605d2043c0d308c2119405d84590d5e02941368bd7010e0b5c24f80f50aea21b207ac0bb0682166428d85470e3205bc5ed8ce90032070c0f3802f0aea00044058b62810f029407b826d01ea021c16e40f788c21abc24c88250a361c64674814706d1021e22c884903ae118423280bb0d5e12841f7838d133e14dc043871917b603dc674833f0196142c0a58bd30d41021e25083ef0a6e1abc5eb81610a36166c2bd8577050e140c08780bb0e06286c3168675010e250c391872f0ea20de439d408796461f4c39e8129080e021a094c4291041043e05d81350e061cf429f86fa81eb034c357826d17ae058423084650176123405282cb05220b4c50a80f509420fbc1fb810f054a2a643818a1b0c3a089c31688890c7609e40d0891f03ba05bc2ea851b067e235c0cc86e7026a0f0c3fb40f588b21184357849902522094245851b07ae1c6407a4005829e2f7400240d7831601b464b40a588c60292056c88b0e35029605680d7028a02940b7414581ae051435780ad08ce09b444386f50e8e1efc21b86330e5a1b745ef872e828b146c58e40d788ce09da030c19900c221b2056c46704ee051406b845d038611ac233838f01a60d0405685990a36151c0b9802f16c620b2056c14501ae058422e846b01a609b42cd80ad0af615dc2c7831117ae271c5ed82fb075e0c4c1d4801906fa0b241b7815105ae0b4c0358c290d02181438180b3044e13243ab417596fa31ec39a817503da06362d18202826b250c0f6884081af1174235814508ce09b406b8caf090226c44e2899b023a060c09a827683070b742fb8085055904d622e8467028a11ac06b8481175e146413680d3136227144cd811d05a608543bd89db187e1a4c09187b3000e04d40b8c8010da904d62e48134823b100c3fc40d7823a035c58e415d99562f740ec411d81a609b40b8811d0b1a1f246108bcf09862ecc16988230ab6001c2fb411d82e209b42ba815d023a059c2cd8473008e09dc11f8519036606220bac40b098a101a0b8c26d02e2163c08e8b7d029614340f6411d8b1e1634136815d023a059c5ee8473008d05c6069826d0b36142c0b88bcf17660b4c11f814b017905c6285826d029605740b38473008e09dc0cd851917ba21c20aec4e710c1052e5be8c7b16ce1b4a0a4c58d0cc1051e1eb8abd0a3226ba0a2c46719d9050e069826d05ae1fbc4e08185066e17da09ec065149104ee3e8871a82730d9448840a58a3602942cd41378b32160a09ac3ad06d104ce0658077001a3342098c62b0e0504be0b38720825b06444274127909a210c3f28cbc823f000400e883c823b02f44c581d882331f94010411793162f6416d828682270abc4c9410f81160eb4605410d86ae1712084c80b07621ba2081c80f0d89040619d8639173103ee25984f1133a14d207cc9830c72202207bc71919d2271a07acce906d103be21c871a81d70d5c1ad897e81c32f6c59b40db86ae0d3449b40d986760cf400b818c81af146c13b40d381a619143a940d381a61914136817b00060b6c5ee82d881a709b437a40cf8f121b6a063c59518360ad460c8c070246211c2e040c5943a1c0a061c575017903062978566817b198c0cd819510b102de2788ab5176502d60ff884a81671d3436787fb0de102be36186d9025e1b7a056c30d0e3102ae2cd82710b4102a6252870902ce14345b740a58aee0c42050cbd710c501d60538074813f1a8c282409d89720cc204dc0b30812034c27f8c3109dd02662c683f4812b21cc566408f85fe150c28a816709961c22043c6d109521b12042c3d71009020e37d86fc8103304415a8229177e02a42ac407d857e03044594077951a1ad416e40758492032a030c1f5065a07b202fc52d00f601cc4178435102d017626982f91109016e63888fe80b30644441405782ce058c3bb40518aca162c097876a809b05ec001404790c206444354045832a254a021c68f0d1a18dc11a857104a9010613480c901521092015c3630c7100a6479842d1119009e2b88676804b238c47688f1149a2232005c8b7032a22e2004c18b0b262e1a003c90104662fca002c005033e066c489400592ba067447b40038012249c00188cb000e002c002892306c224a4012838f07260d4c419402580160d040148865003e001c002892306c224a403f803b0bbe19bc00483e3124d001600583410052219400f80070006232c0048927083201c44948365000a176420980250179001601488650832002449382e3000e002c00f834100e224a41b2892d033a239400188cb000a19342e68305071e0e544198c0b01d603d40288a9680171c6c00583571245002e00382e7066e0f5c4958a291252307431c800311960024493800b004e01645cd8a8d04c622ec4de8457088a24b41ae8714804f001c1eb892b145224a403f892f0766136c0048927112a044c0158027122e07ac17a8b6b13fa24842d78951174208ec3e28a1909a600dc577402b80fe24bc004891516e207c41538b82804f24bc00383d71256))) (q (q (ReplayFast.packedGroup 6 0x9ba03fc0011675009e2d5802680fb033c3f4407b8b1a01de067875a80e30fe40234061848a276a02fc63f0b6d01262798c54808f2ec438d4023948a078200fc1670ee900260c88906800f1d4c286874e8003001c0008747086e1cca003c469000e034c00f803700121664269817302a6055420e85828013001c00f803701a6002422d8001014a09b4165859b175e163c5eb842300462f6c0b7871902e60c8c06581510682139c03b804714522a44033806b13822c3439580e311a2187c169810b00fe0462023c26d01a6166c2c78bd717b6032c5d780770002139c01b817302a21c6405283230aee15ec1b7836d108226641be853b05ae0b4c58188d1050e250c07680f301ce20543794023803e03542cd858f0002239c010c0f90e35007e06983d1000e058400080a50012116c136801f0d5e03540f389c717ae1a6c5ed850b0b32109406588110afa00842738077004614d43e9804706d20cfc033806b1382302c20682550165011e21287b506ca011c1ff8b570f76018c2fe840d032a1e62023c841084a01ac1d989c1081a207c410879900be10b44c384e31151008e2be85631202214c1474021814a204461087030106089c33b84a50ea5007e1e8800700120004052871b003e1a6c42e802117662ee43e740218e36002422d800109ce03ac00080a507f1007e5f08022800f002422d8001014a09b41658007008e139c00f8a21029a0124010888717c20182011c33b0f9d00864488909118a10b403d810500460d5c486871b00421abc09c89c6803f116c273841710ba10942be8c3909b2221c43088911212007c2168357121a1c6c4ce8365121e01c4488406181aa0cec02cc3f9112d0126069889b029a09b4510800105ae1fbc4e08143030a1abc19f85f6808f108c13680d3014a011c02482d700c20c5c668845b000e016406a800100ee200406884e705f6021433c808700fa18cc345844b0e72131c39d4087800209b4376878a810b275c344807d0de2131c379407d8e121d3a03bc6cf0dae1b2c36886c50b46102c101406180b209b405280470092001c004845b0c72000413684e70e3604ec21e8745065a05ec49e405984da02940238049000e002422d80010d5e0fe4273881d122206444a0404997ba288c5f086af1535011e00380d30012116c00080a504da0164023804900c2166403b8be10d5e0fe444380ac80ef09b406980490002029464d818b05b6045c051806500d21fbc29480e5161a1c0c2fe81030336186a030c00101a609b42cd8c1f0b1e201c41f818a8093035c2c784f90b35011e02c80070012116c000826d0efe012402385f714520d8c273871b06b6244202cc26d00ed01263bf8a8d1382046c2fb404781a61dfc2cc8009000209b40bb804702ce012402c85f70c722f843a140599872288403a8857099a160a024c0d50fa9011e21e8491092a1c6c0b386af01aa0d9c3a686f102f6250200ec4910969001e00480d304da2ebc2c68bcf176630843e482d3047e17dc04284f1000d002600080a504da116c4d884810f52166c023801d104613e400486af0e36107443382f2808f000422d89b10b36142c06989c50f521204052816100920b4c3bd8c3f13b6048c0c38ad1071a0a2c02c8719000a1c0c408804701060bec12840598b362f84269816902d61a4c5cb814d0f2d01260528c0b02c2266c5d182dd05221bdc15683d70e06089c50d862d0c7609e40d081dd02de30ec452401d8002116c4e2899b090226c41368caf0306000422d89c51336012400b8011029a00745cb40498002116c069848105a602943bd8187187e00140248423008d0126002800108b6120406982d3014a1dec0c38c3f138a266c00e804786d21fb200ec00101a6271424082d30ef6048c0528b0d02e100160a38ab4800311842328001014a09b400280cd151a32bc031806b07fa1282002c26d014a00040028be10e3610e4375871d011e1cb2002c0bb000202941368005136a0cf406c8639067620a40338011009e007438d87fd02f631ec08440058002001400ec71b08721cba002c0d301760004052826d000a011c38d8049065a30bc00e8439031205ec14f86c910d220d4453875f01e60b5c466404980020294136871b003a05ec06d86c70315011e052826d01160f74027800f03121c6c06d817b003b10e43754005800202941368005112e02ec6178b0d031202242fb88a700c1001606980bb00020294136800513a230bc0c4871b01f20cb43fa88a70ebe203416b8801003a1282002c8970003118435780a50002163461d800501ee1c646748bcf18fe1e6c0898368800b0004136858d0d5e208c230846501761164002879b010a00541338c21056e0aa424d847d00de0b7440d808902e10016069800118762ebc052826d0b1a1f24230846501761abc41188110a1611642fb82d705a62f3c4ed8c3f093211f42a4836919020bec02a809f100202cc362807d0da10006069846108ca02ec22c86af014a09b4165808701ea000424c8995104a142c2cc851b023a001426b8369150605c400ec123103500164ca8caf01760d046538abd07ae2a44008809d0916013c0a58123101604bc08f400181ea021c23084650d5e123405280d304da12841f783f700020b4c50a82db0bee01243bf40018176029413682cb05ba2f744cf801d00920cfc32d80050022) (ReplayFast.packedGroup 6 0x119c02c400d88ce107454d800d02e601dc02a859d0b22163c2338cad083a003454d801905ce11a440c898b174200540234055883a11a401ac07700420004230803501aa047c09a826f04e213340798582806b00d403b800d0042000421180f508c2119c2c68baf04de057c02a8173103207040418ba507460a6a041c0770b1a0704356851d0612316400c8127013e14bc07288030b8100d6233800d004203d4230803500ee000444c8811027e169c2c786af0b360c8c65683f9103a142c13782e90666039c12d8421011100d603b84671022003401080f50b4e001c018859116f2057c18481730032206415581a102ca1c0c12d827d0d9d00c6041807680471d54385809d0de5008603b846108ce1094234800100420604016876100462c2c0f0402d80ee03541fc4021884a11a4010802d006a00c209bc06710e61caa01ac07701aa1a6a018c077006a1672016c07700421094234800d005a04d42cc829d199100b603b842501aa0dc42cc8cc6804301dc016859b0b1e0dc4010402d80ee00b42128469006200d62c78893029a0cea018c02d112600c44de81788063109400684690afe3322016c07708ce11a421286af006205f4033802c806301dc3578469084a00040f08873005b224c0a6833e801b01dc0008011001a1abc18b8425006600b40f081df03f22bb4439833f1125003603b846108ce0044000800d084a00cc016803503c2077c19b81f914c10036230846707f201dc01b803103be07840fc8423063a03d42348461001a119c00081350a1628bc5168cb9017e04da00ec01d020504de2d380eb0f7a096c3b1413580ee166c2c78020806b00d402c41338042134c449406980d21a0a097cc470392191a083c1070031028e27d80a3113104b604388da81e31d3c601875680af20ec45e80f110e901463b5858b00ae1d9c0288292817f044c30f408991be237422288b480f3059c293825480c3199c21085a7017e0224030807908e2125a095cb65025304fc2108176824f165462841238bda1caa090c53b07aa196208ec06b00ce0e2a063c0c705f904560008076811f2f3c61f869300d213ea03ec08f00fa045404783150a1d023e230811f023a08ec242850b08ce061c3c18baf000215ac16381210fbe1eb43f382970316023a090c0010a162ebc11d81870f060b1c11d8aed0316143444087eb052e1ec208fc3150fad047608e8115062a001a08ec78f0a16211208dc001015504661e684fa822f021c3af403b868200ea08ac5110e35044e1ad871a821f110c20a40e588860392074c44301d1039e22180e6821b0e0c39f410988a21cfa083c3850e7d03ee227873e81bb11fc39f40db89a621ea05bc519016d0076095801c8183081406040d780160372063c4bf044102fe3cf858b0df502ce06b87de813308a42c1408b82f61e52044c7c30f3a1db435887aa80ff1de410987b080df1e8414c878c80c31f8c3bb87a303461eba02ac2b51836165404c89db179e031c22980b2804b13b427b8582802b02540008520801701fc0058baf002a00ac1738363016d00565d7800b0e0a16340128461019219940068015099a118c193402581120004012821b179e002c382808b08ca01bc231849900aa2ebc04980610bed01be012849b179d01864ed8c3f09e601ba012c0890002269c1258a15011602e2005c9a7000209bc5d7858d017e002c03085be801702fc04480010436269c137870501162ebc22c873f0b1a146c35781490456091c03a824504522cb423081bf110e1c0c371800b0e66026c01240bf8112000410d89a704de1c140458baf0b1a224c3ed871b0a361abc1fb83ef00de02fc150855d0e0217da05fc71b0e0a264a030c23d09e201840fd40b9843617da037c6ad02fe01ba045cbaf011205bc269808b017e224a045c089175e05bc61d871b0002086c2698be10baa0b543718b04811300044d380b9011602e404484991765022605c849901720f3c4d380010b1a170c04483f70211022605c8baf134e16342e18af30112036c38c8bdb03ba14745d2849d0bfe13a206dc0db01722ebc4d3858d0b862bcc0ee846508b2048404484611876133c269871b0b96043421c86c881b7127c05cc0b901122ebc05f8719000a036c5d940bf97c230ec3e640b99126022401b8baf09a61c642318461064d0226083810f01120244046806700c616345d7846508c611840ef80b90a361abc41c80bf0f360da4541830101f502fe2308015017e03ee40d81708173118c05c87cd144e03ea05cc71b08c2118c17989d10172206c1a586d4821f041c05a8001043d041e0f0846308ca11840ec810701762d84061410b80de2cd4620408b8b1a022c24c85c317660f3c084c2b304dd041e357823d17c20c7c34b80fb8d5e1c6c11e8baf08b2163417984f101f613ac27c89db0a0e12742c1410588b21cfa081c8c51156111446140f988ba1cfa07bc45f0e7d03d622d873e81e70c3c18e8c5881db146c42240eb887a1c6a071cbed0f8d036e1ec8aa081af1f842a587e6813b02742d6405b80b6240a069c7cb086e1f62067c2030b5602a2059c229042d01ee03d85c0815b2074052cc131299028e2e183db0b81023e04784e0813f165415e87910b85027614b82250c9218dc2e982cf0f7e063c121408f89ba1ada043c34d0e3502165eb815c80bf017c55740838002)) (q (ReplayFast.packedGroup 6 0x1ce53982870af600b2015c003007e0144015806f913e10b44af406d892a123c46c402b815a05ec08a400f806a044c003807d012a00d40898007105204a403e80610a3a11941ee84d303c1003601a806d009a01cc0c482db17ae04d453f8ca9001e06cc0158061001a252c0cd88fa801b00fc0288145001a02b408f854b084e00bc03780cf0f2501ce06a80db14dd01b60268035014100fe039806d00a200fc0268bdd0006022c3f5407380da01cc0898007012b118c04a407380a203ac3ee406d806a01443f58061028201cc036804d0166062400b833f195217ba059c073040e01b40268189002e05641048b6100a204440d9828701420cfc6548143005e02cc4b78145885a228a059c0b30f4e12dc29241438a3a04e4258846502260f74003407380e60506001817b00a201343ca413f800601142718b9e827700bc0304073809a062a01fc03f00e504e601a807d80fa044c003407d90520fe413b8129063601f428e808712d904de38c80370646119c3b841358312062c00b8784820b11dc082412b80d22c7a094c087007a2592091c03d010e2552011c201099a008a004c0091271045608a86e4811f04540914077811e01da093c1150d71042e08580768017002c03b40b5816a01da076c0ed00ed01fe08a807e8237046c03b411f822a074208ec1150ef9009e0138076800b001403b40b7816e01da08cc14900ed044608a8602812b045404a4103822a1b8a057c115015d020604080768203156403b40f3822a09c2078c1150d75039e08a827481cb045454240db822a21ca06cc1150ddd035e2f8807681ab045451740c9822a137a05fc1150d7902e606b8076815b04543874039822a00e2055c1150ed5029608a8ca4813b30fc03b4097987601da044cbcf00ed02165d7807681072de403b4079822a2bb203ac6af00ed01ce2cf807680c3168403b40598b2201da02bc1150281015608a87ac80a7045409f4047822a1c32020c51700ed00fe28c8076807704543c34033822a086a017c51b00ed00b62ce807680530454447401b822a12aa003c0770082001c47e801b0a36221a00dc973000e067447e400780aa01dc4d38007173601dc020802d12e6146c38c88a1003610ac03b804112e6146c4b88abd12d210c4014401b914201dc2c8823b0e322f6c0b0800701a201041328581045231646638703003600bc43a861d107601cc04b811113d600ea016c0770a161682003c0770082011c01681c3000e146c3a7816711fa273c0b9801b005e00cc41d805700e600fc51d803a800f014c02a800712e6011c58d828d16c2000c0cb8193129a273447e400792e601042bf802d0616001a02ac077058a0102029c07700820b1408a8013009a0624023823100a200b4144828d0b6a06b410f80a4808f011c028c9a700ed011e023804d8d8201da023c11500720b02020c041010e25a2020c035007a18e44b340358c8a01da016c1150dc6154a015c017036100a63ae86f50ea606343a74023989a313a010c5b1129d00560018195129610a44a7400d91f2066c4a4400180ee00040558077001a0354357850b01ea169c2338001002a269c2ce85790b2200a4010808505f62044011804d0e821bc2014c07701ea003406a8467005602c42938028805701dc00680d508ce149c000821b002a16742c8857908c2269c28580f50b4e11a421282fb00a205bc47789bb0d75005603b800d01aa119c2348015083e00d429380b101ea00a62d3801d910e1dca00ac077002a00042348461001a0354357850b01ea119c5cc84250afa0074313833f000a01ac08e840d0f8200a4443813f0b4e040c12a8420805301dc00a8b99001a1abc00e833f01aa10942be811d0a160584078401d80ee00540008461001a0354357850b01ea169c2338893030e1d843c180411022007437f85f702c209543a7401d80ee0004230801508ce224c0c3804101ea04643b086e30bf9005603b8599000211a4230800d01aa1abc28580f50b4e119c17d841d005600d410d8c370a4e00942c184a304de0054127812a802b01dc000821b0dc6221c014400d80ee11a42308467001a2f8401680150b32007420e802b099a036c01a8583004b01d45ec8070803b0f4419d8892802b01dc006846108ce00b45f080010b3a15e42c880470042224c10d80d90159003603b8025001a11a423080f508ce0f4402a8425002a189c6358337000a019c0358053081a007202ac077001a11a434c84670002009428580f50b4e11841fc821b0a3a224c27c8054802b009400a401d80ee05bc000813f110e186c00e4025801a119c02380db004a016403b8075000209bc123807080b301dc02380250afe0034234800108ce1074230850b01ea169c0158a2705ce02dc08e826f182201e40304025883a00944de802a804b1074023846701b6003428580590a3a0094038c077000202e202cc07708d200042338cad08c203d42d380cb0192093c4f7805580f204a200ec01d0d99011e03b859d0b1e00ac230846700e100360068077000211a4230813f0042103c20f8047002a040419b84f910e612ac0bb4047804211842338161008e00bc02c80770af2107c207800108d2118409f850b01ea169c2338aa70202307419b84f90a1201ac3e0840d017e0954367404780ee0084207846908ce00042088151002a04dc19b401588c2) (q (ReplayFast.packedGroup 6 0x242d9842909c9003e017811a801b000439940098056046c5018009001a136c2a4808319162c645b083290066040c09186ab022d0036004811b0a16168c017874f0a8a096a004ca030a92011c0068703052a002464581a10262017c3a3846508c215d2004c7030e9e059c292881108c60022006c2290dc22c6c0da829101a214e431880fa80131c0c235801b0ba1001e11d802a800b00ac001c00b000e000c03a851f001a039c03c80050036044c09640038006001c0428059016e13c4178824500f50016003851f001a01e406a800b00ea02140208015000a004c234846b005a031c40e831f01ee00245ed80e8801b001c03a80850082004c005800d001e11a423580c707f220744ab400f801a0054381800b000e01d404280410026142c029801b02ee1c6405b864111260fe43a784670736034a006c00700ea004c0068117010a001c0208075026d0036003808505ce02da003c0150e06001c235800d012e00644438a1a801b00040058276800f000c0038245023200543818227052202140068161046a18b431d86d504f603e400c800f005e04ca007c0850016006401783f8801b000c003824502320aec1268291002601c40938015034204c40008574800f002c002801300f6001c10280010e66003452080e5017a10dc071400d802a022404e807b000e030400e8a470016014c0028bd500b208140098101177e330c658800d01ba042c07c808500222d04007809306ca21e2008c05302e1003e111808502c2017400c8234801b000400a80590e661c0c04d86d4800f005c00e8001010a003c017807b013a002c0098059067a040411580210022001c006813301f2049c032808e802300bc06a85610266045a007c00b00b20044007807701e9003e008807b001e021400a800b0026142c38185a503e6034c00f839b02c22df43b94011802e0044653853a8023004c00b801d0202088c00a801101ea14ec0868019018a08d40b38b7c8033005438185a910221aca008c0190026005c00e810104460224236800b00b2028c06a801108ce14ec1b980230096076c0b082350c5a1ccc33a8af0804700a42058ceb046e1122008c0190022005c090807a8033000c0098017003a04041158089001601640b980230146018c06a80190702013c0ed80248047041c29d401d8006004c02c822d039e09aa00bc07b013a002c02980050026021402c857f013e09ac0188bf3020203d443e8029002e1c042ae8127006633ac0578851109e063c4264017810a002c02c802f099a12b4349813d11250056009844c800b000405d80b9000a005c04b80150162151437d87730f4215bc0134005800202ec235800517fa005c04b80e101fa078402c8075060221dc03c879b112500160008017012e038403a8bfd1856004c02c84bd0e2202046278c3d038200740ed80db016a01e406b8005112500760098017012e01d40008c2b17fa12f404080b10a56169400e401780022ff4005808500b2008c00b889319da0fe200bc08500b202dc3cd40138002000c1258059010a01ec02489e1011213cc104869302b6055c00b8013021e042429d4031800601641268125001900b600580e7016a039407f400d80160032015c031000500a60238575038602ec109802900a600cc00d88508053000c023821302c615d40e180bb006200a4076802a8053011c10981630aea070c05d8029005705bc019885a8053000c00581c30aea058c11c86350ce2011c10980bb01e600c401987f10daa1ccc0b181c30b2e1d742a0812f095a1c0c04c8405007a106a010c0bb0066040c010816f02da00dc2ba886d10de00bc01e40218176030a00fc0bb0e0602f45be839b0da5003e06d87b8801b028c04440078a7a1edc200400380060034030802f02de001c1b2804d001e00d400a8ba111f632a421680de802b058c00f400d801a04e2007c003006500360038499010e001c01a882912d6041401f4007806a001c0898003007e00cc026800d00c2142c017816f020a00540b388ef00fe003c2318526801f1a3c3438991001e02a401d400f842616243b4400d800e013409d800f001a000c0b78033007e014400a816711fe23bc034812b00fe062c321401581e21e345d38054801f000c0198135001e0cfc2ea8ba0801f0f641eb8051019204ec001803f02de016c3b380ab0b160a5c2478962801b000c0b7848f0b1610a447d4003809a00540078b23001a000c06580cd014e03541448020802b1ad4007c00f006a00340288015019200a4001802b067e06542f74015802a014401a8563014a0034001802d0af62c4c010c051007217a200ac00f006a0034028801500420cfc030802f0e32209c01c806d174100ae4a88ba1005e1c62010c015001a036c1e583d7000e0084001805118a617a424780d880430f5c1e584a108ca02fa00ac00d000601bc0398021002a01ac0338073001a00d4007802b00a20f341b78893005e01f444c80f70006015c022867e80fb118c016857b01160a2200ac073001a00d4007802b00fa0184231802d005e15ec1438289035a00544c9889301171184541881a802b00b42bd88f5002901f6039800d006a000c037805100422264544867f01ee011609f811c804300fc0228195004101ce0068035005601bc036c0d501b601cc06d80d500a20234048800710260144244806d01b1) (ReplayFast.packedGroup 2 0xc00080750ea5000e077800c8003000c3a780010e66003c0774003801a000c002800917ea001c2358728800f059c2868006801314342d1800908d60c0c39240098aaa000a003c5430085000e00380090016000c21b878a801314340b3862f094a1d7435f86910b0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20009 : (runProg 6 (evenMask 217) (s20009,get4 s20009 0) p20009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h44 h56 h64 h68 h76 h84 h90 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s20009 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6890,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1167 71),(R Z2081 u120 120),Z3427⟩,⟨⟨(R u7 Z342 7),Z7158,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1485,(R Z2448 u107 107),Z3756⟩,⟨⟨Z705,(R Z7529 u28 28),Z705,Z705⟩,Z1726,Z2656,(R (R Z4822 u12 12) u76 76)⟩,⟨⟨Z956,Z7810,Z956,Z956⟩,Z1903,(R u121 Z2963 121),Z5426⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6925,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R Z1234 u84 84) u120 120),Z2171,Z3517⟩,⟨⟨(R u65 Z421 65),(R Z7252 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1579,(R (R Z2505 u108 108) u128 128),Z3830⟩,⟨⟨(R u71 Z745 71),(R Z7588 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1760,(R (R Z2718 u84 84) u120 120),(R (R Z4853 u12 12) u76 76)⟩,⟨Z1023,Z1954,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R Z5574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z7050,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1359,(R u44 (R Z2268 u12 12) 44),Z3610⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z7400,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1601,Z2576,Z3886⟩,⟨⟨Z808,Z7624,Z808,Z808⟩,Z1818,(R u62 Z2781 62),(R (R Z4882 u12 12) u76 76)⟩,⟨(R Z1075 u69 69),(R u7 Z1993 7),(R (R Z3259 u125 125) u128 128),(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7092,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1388,(R u126 (R u110 Z2386 110) 126),Z3665⟩,⟨⟨(R Z646 u69 69),Z7486,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u1 Z1663 1),Z2623,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z864,(R Z7736 u28 28),Z864,Z864⟩,Z1845,Z2869,Z5013⟩,⟨(R (R Z1128 u94 94) u118 118),Z2052,Z3373,(R (R Z5857 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6894,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1174 71),(R u57 Z2089 57),Z3443⟩,⟨⟨(R u71 Z363 71),Z7199,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1496 u94 94) u125 125),(R Z2452 u107 107),Z3778⟩,⟨⟨(R u7 Z714 7),Z7543,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1740,Z2665,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7852,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z1920 u69 69),(R u57 Z3031 57),Z5453⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6938,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1274 121),(R u44 (R u43 Z2194 43) 44),Z3524⟩,⟨⟨(R u65 Z428 65),Z7291,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1583,(R u57 Z2518 57),Z3866⟩,⟨⟨(R u71 Z751 71),(R Z7592 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1764,Z2738,(R (R Z4858 u12 12) u76 76)⟩,⟨(R Z1047 u5 5),(R u110 Z1961 110),(R u62 (R u57 Z3131 57) 62),Z5597⟩⟩,⟨⟨⟨Z289,Z7061,Z289,Z289⟩,Z1370,(R Z2316 u46 46),Z3619⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7412,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1605,(R Z2585 u58 58),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z7688 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1824,Z2825,(R (R Z4887 u12 12) u76 76)⟩,⟨Z1080,(R u71 Z2007 71),Z3319,(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7100,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1392,(R u126 (R u110 Z2393 110) 126),Z3689⟩,⟨⟨(R Z651 u69 69),Z7499,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u65 Z1692 65),Z2640,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z897,(R Z7749 u28 28),Z897,Z897⟩,(R (R Z1866 u68 68) u108 108),(R Z2875 u120 120),(R (R Z5219 u56 56) u120 120)⟩,⟨(R u7 Z1137 7),(R Z2056 u56 56),Z3382,(R (R Z5866 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6899,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z1187 20),(R u121 Z2119 121),Z3469⟩,⟨⟨(R u71 Z370 71),Z7212,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1553,(R u44 Z2461 44),Z3786⟩,⟨⟨(R u7 Z722 7),Z7558,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1750,(R u20 Z2676 20),(R (R Z4838 u12 12) u76 76)⟩,⟨(R u20 (R u4 Z973 4) 20),Z1925,(R u121 Z3048 121),Z5502⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6960,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1280 121),(R u43 Z2204 43),Z3566⟩,⟨⟨Z440,Z7299,Z440,Z440⟩,Z1590,(R u121 Z2542 121),Z3875⟩,⟨⟨(R Z779 u12 12),Z7598,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1792,Z2761,(R (R Z4864 u12 12) u76 76)⟩,⟨Z1054,(R Z1973 u118 118),Z3231,(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7071,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1376,Z2332,Z3641⟩,⟨⟨Z599,Z7420,Z599,Z599⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2596,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z7695 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u44 Z1829 44),(R Z2848 u56 56),(R (R Z4894 u12 12) u76 76)⟩,⟨Z1103,(R u71 Z2016 71),Z3333,Z5827⟩⟩,⟨⟨⟨Z334,Z7125,Z334,Z334⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2404,Z3713⟩,⟨⟨Z657,Z7513,Z657,Z657⟩,(R u65 Z1700 65),Z2645,(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z7760 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z1870 u68 68) u108 108),(R u57 Z2944 57),Z5292⟩,⟨(R u7 Z1145 7),Z2067,Z3388,Z6127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6918,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R Z1229 u84 84),(R u44 Z2151 44),Z3475⟩,⟨⟨(R u1 Z392 1),(R Z7238 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1566,(R u110 Z2482 110),Z3822⟩,⟨⟨(R u71 Z736 71),Z7579,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1754,Z2700,(R (R Z4843 u12 12) u76 76)⟩,⟨(R u20 (R u4 Z980 4) 20),Z1940,Z3106,Z5516⟩⟩,⟨⟨⟨(R Z87 u68 68),Z6990,(R Z87 u68 68),(R Z87 u68 68)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u44 (R u43 Z2244 43) 44),Z3579⟩,⟨⟨(R Z488 u76 76),Z7309,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1595,(R u121 Z2550 121),Z3879⟩,⟨⟨Z799,Z7607,Z799,Z799⟩,(R Z1814 u67 67),(R (R Z2769 u118 118) u125 125),(R (R Z4877 u12 12) u76 76)⟩,⟨Z1067,(R u7 Z1986 7),Z3254,(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z7082,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1381,(R u126 (R u110 Z2377 110) 126),Z3649⟩,⟨⟨(R Z621 u5 5),(R Z7450 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1654 u94 94) u128 128),(R (R Z2611 u118 118) u122 122),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z7715,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u4 Z1834 4),Z2863,(R (R Z4900 u12 12) u76 76)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u71 Z2022 71),Z3352,(R (R Z5847 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7146,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1469 u30 30),Z2425,Z3737⟩,⟨⟨Z689,(R Z7522 u28 28),Z689,Z689⟩,Z1706,Z2649,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R u20 Z924 20),Z7781,(R u20 Z924 20),(R u20 Z924 20)⟩,Z1879,(R u121 Z2956 121),(R (R Z5304 u56 56) u120 120)⟩,⟨(R u71 Z1158 71),(R Z2077 u120 120),Z3415,Z6886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6891 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1169 71),(R Z2082 u120 120),Z3428⟩,⟨⟨(R u7 Z343 7),Z7173,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1487,(R Z2449 u107 107),Z3759⟩,⟨⟨(R u7 Z707 7),(R Z7530 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1729,Z2657,(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z958,Z7825,Z958,Z958⟩,Z1905,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5431⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6927,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1235,(R u110 Z2180 110),Z3519⟩,⟨⟨(R u65 Z422 65),(R Z7256 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1580,Z2507,Z3833⟩,⟨⟨(R u71 Z746 71),(R Z7589 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1761,Z2719,(R (R Z4854 u12 12) u76 76)⟩,⟨Z1032,(R u110 Z1955 110),(R u62 (R u57 Z3125 57) 62),Z5576⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7054,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1363 u28 28),Z2295,Z3611⟩,⟨⟨(R u43 Z506 43),Z7405,(R u43 Z506 43),(R u43 Z506 43)⟩,Z1602,(R Z2581 u58 58),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),Z7630,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1819,(R u62 Z2789 62),(R (R Z4883 u12 12) u76 76)⟩,⟨Z1076,(R u7 Z1995 7),(R (R Z3260 u125 125) u128 128),Z5742⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7096,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1389,(R u126 (R u110 Z2388 110) 126),Z3666⟩,⟨⟨(R Z647 u69 69),Z7490,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u1 Z1666 1),Z2632,(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7738 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z1847,(R Z2872 u120 120),Z5036⟩,⟨Z1129,(R Z2053 u56 56),Z3375,Z5859⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6895,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u71 Z1175 71),(R u57 (R u43 Z2095 43) 57),Z3445⟩,⟨⟨(R u71 Z364 71),Z7202,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1497 u94 94) u125 125),(R Z2453 u107 107),Z3780⟩,⟨⟨(R u7 Z716 7),Z7547,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1741,Z2666,(R (R Z4833 u12 12) u76 76)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z1921 u69 69),(R u57 Z3033 57),(R (R Z5491 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6939,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1276 121),(R u44 (R u43 Z2196 43) 44),Z3531⟩,⟨⟨(R u65 Z430 65),Z7293,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1586,(R u121 Z2535 121),Z3868⟩,⟨⟨Z758,(R Z7594 u28 28),Z758,Z758⟩,Z1765,Z2741,(R (R Z4860 u12 12) u76 76)⟩,⟨(R Z1049 u5 5),Z1963,(R u62 Z3181 62),Z5602⟩⟩,⟨⟨⟨Z292,Z7063,Z292,Z292⟩,Z1372,(R Z2318 u46 46),Z3620⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z7413 u28 28),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1606,(R Z2586 u58 58),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z7690 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u4 Z1825 4),Z2836,(R (R Z4888 u12 12) u76 76)⟩,⟨Z1082,(R u71 Z2010 71),Z3321,(R (R Z5783 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7104,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1393,(R u126 (R u110 Z2394 110) 126),Z3690⟩,⟨⟨Z652,Z7500,Z652,Z652⟩,(R u65 Z1694 65),Z2642,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z909,(R Z7751 u28 28),Z909,Z909⟩,(R Z1867 u68 68),(R Z2876 u120 120),Z5241⟩,⟨(R u7 Z1139 7),Z2057,Z3384,(R (R Z5867 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6900,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z1193 20),(R u121 Z2128 121),Z3470⟩,⟨⟨(R Z386 u68 68),Z7216,(R Z386 u68 68),(R Z386 u68 68)⟩,Z1554,Z2463,Z3801⟩,⟨⟨(R u7 Z723 7),Z7566,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1751,(R u20 Z2681 20),(R (R Z4839 u12 12) u76 76)⟩,⟨(R u20 Z974 20),Z1928,(R u121 Z3055 121),(R (R Z5503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6961 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1282 u90 90),(R u43 Z2206 43),Z3568⟩,⟨⟨(R u26 Z459 26),Z7300,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1591,(R u121 Z2544 121),Z3876⟩,⟨⟨(R Z780 u12 12),Z7603,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1794,Z2764,(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z1056,Z1977,(R Z3232 u64 64),Z5646⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7074,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1377,Z2334,Z3642⟩,⟨⟨Z609,Z7421,Z609,Z609⟩,Z1637,Z2602,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z7696 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u4 Z1831 4),(R Z2850 u56 56),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z1105,(R u71 Z2018 71),Z3339,Z5834⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z7126,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,Z1447,(R u43 Z2407 43),Z3729⟩,⟨⟨Z663,Z7515,Z663,Z663⟩,(R u65 Z1701 65),Z2646,(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7761 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z1871,(R u57 Z2946 57),Z5299⟩,⟨(R u7 Z1146 7),Z2069,Z3390,(R Z6411 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6919,Z35,Z35⟩,(R (R Z1230 u84 84) u120 120),(R (R Z2161 u46 46) u58 58),Z3501⟩,⟨⟨(R u1 Z398 1),Z7241,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1569,(R u110 Z2484 110),Z3823⟩,⟨⟨(R u71 Z739 71),Z7581,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1755,Z2706,(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z1949 u46 46),(R (R (R Z3118 u108 108) u122 122) u128 128),Z5531⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z6996 u28 28),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,Z1341,(R u44 (R u43 Z2245 43) 44),Z3589⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7322 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1597,(R u121 Z2551 121),Z3880⟩,⟨⟨(R Z805 u76 76),Z7613,(R Z805 u76 76),(R Z805 u76 76)⟩,(R (R Z1815 u67 67) u107 107),(R (R Z2770 u118 118) u125 125),(R (R Z4878 u12 12) u76 76)⟩,⟨(R Z1070 u69 69),(R u7 Z1987 7),Z3255,(R (R Z5690 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z7084,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1384,(R u126 (R u110 Z2380 110) 126),Z3651⟩,⟨⟨(R Z625 u5 5),Z7469,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1655 u94 94) u128 128),Z2613,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z7716,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u44 (R u4 Z1836 4) 44),Z2865,(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R Z1125 u118 118),(R u71 Z2023 71),Z3353,(R (R Z5850 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),Z7147,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,(R Z1470 u30 30),Z2435,Z3750⟩,⟨⟨(R u110 Z693 110),(R Z7524 u28 28),(R u110 Z693 110),(R u110 Z693 110)⟩,Z1712,Z2651,(R (R Z4816 u12 12) u76 76)⟩,⟨⟨(R u20 Z926 20),Z7796,(R u20 Z926 20),(R u20 Z926 20)⟩,(R Z1893 u5 5),(R u121 Z2957 121),(R (R Z5307 u56 56) u120 120)⟩,⟨(R u71 Z1161 71),Z2078,Z3420,Z6887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6892,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1171 71),Z2083,Z3430⟩,⟨⟨(R u7 Z344 7),Z7179,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1490,(R Z2450 u107 107),Z3763⟩,⟨⟨(R u7 Z710 7),Z7539,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1734,Z2658,(R (R Z4825 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z7830,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1914,(R u57 Z3029 57),Z5438⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6932,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 (R u26 Z1239 26) 57),(R (R Z2186 u108 108) u122 122),Z3521⟩,⟨⟨(R u65 Z424 65),Z7258,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1581,(R u57 Z2509 57),Z3854⟩,⟨⟨(R u71 Z748 71),(R Z7590 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1762,Z2729,(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R Z1044 u5 5),Z1957,(R u62 (R u57 Z3129 57) 62),Z5580⟩⟩,⟨⟨⟨Z287,Z7055,Z287,Z287⟩,Z1368,Z2310,Z3613⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z7408,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,Z1603,(R Z2582 u58 58),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z7631,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u4 Z1822 4),(R u62 Z2790 62),(R (R Z4884 u12 12) u76 76)⟩,⟨Z1077,(R u7 Z1996 7),(R Z3263 u125 125),(R (R Z5747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7097 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1390,(R u126 (R u110 Z2390 110) 126),Z3670⟩,⟨⟨(R Z649 u69 69),(R Z7491 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u1 Z1672 1),Z2634,(R (R Z4799 u12 12) u76 76)⟩,⟨⟨(R u20 Z877 20),(R Z7741 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,Z1850,(R Z2873 u120 120),(R (R Z5054 u56 56) u120 120)⟩,⟨(R u7 Z1132 7),(R Z2054 u56 56),Z3376,(R (R Z5860 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R u121 Z2115 121),Z3446⟩,⟨⟨(R u71 Z368 71),Z7204,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1498 u94 94) u125 125),Z2454,Z3783⟩,⟨⟨(R u7 Z719 7),Z7549,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1744,(R u20 Z2670 20),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R Z969 u67 67),(R Z1923 u69 69),(R u121 Z3045 121),(R (R Z5496 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6941,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1277 121),(R u44 (R u43 Z2198 43) 44),Z3563⟩,⟨⟨(R u65 Z431 65),Z7294,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1588,(R u121 Z2538 121),Z3873⟩,⟨⟨Z773,(R Z7595 u28 28),Z773,Z773⟩,(R u43 Z1773 43),Z2757,(R (R Z4862 u12 12) u76 76)⟩,⟨Z1051,(R u110 Z1965 110),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7068,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1373,(R u110 Z2323 110),Z3633⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z7416,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1614,Z2589,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z7692 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u44 (R u4 Z1827 4) 44),Z2838,(R (R Z4889 u12 12) u76 76)⟩,⟨Z1088,(R u71 Z2012 71),Z3326,(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7105,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1427,Z2401,Z3691⟩,⟨⟨Z653,Z7501,Z653,Z653⟩,(R u65 Z1695 65),Z2643,(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7752 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z1868 u68 68) u108 108),Z2877,Z5262⟩,⟨(R u7 Z1141 7),Z2058,Z3385,(R (R Z5870 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6901,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1210,(R Z2131 u107 107),Z3471⟩,⟨⟨Z387,(R Z7217 u28 28),Z387,Z387⟩,Z1557,(R u44 Z2472 44),Z3818⟩,⟨⟨(R u7 Z725 7),(R Z7568 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1752,(R u20 Z2682 20),(R (R Z4841 u12 12) u76 76)⟩,⟨(R u20 (R u4 Z976 4) 20),Z1931,(R u121 Z3057 121),(R (R Z5507 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6964,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u43 Z2207 43),Z3569⟩,⟨⟨(R Z462 u12 12),Z7302,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1592,(R u121 Z2547 121),Z3877⟩,⟨⟨Z782,Z7604,Z782,Z782⟩,Z1797,(R (R Z2766 u118 118) u125 125),(R (R Z4867 u12 12) u76 76)⟩,⟨Z1058,(R u7 Z1981 7),(R Z3233 u64 64),(R (R Z5651 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7075,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1378,Z2336,Z3644⟩,⟨⟨Z615,(R Z7434 u28 28),Z615,Z615⟩,Z1640,(R (R Z2607 u118 118) u122 122),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z847 65),Z7705,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u44 Z1832 44),Z2851,(R (R Z4897 u12 12) u76 76)⟩,⟨Z1108,(R u71 Z2019 71),Z3341,(R (R Z5840 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7132 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1461,(R u43 Z2408 43),Z3733⟩,⟨⟨Z680,Z7520,Z680,Z680⟩,(R u65 Z1703 65),Z2647,(R (R (R (R Z4810 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z915 u90 90),Z7779,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1873,(R (R u57 Z2948 57) u58 58),(R (R Z5300 u56 56) u120 120)⟩,⟨(R u7 Z1148 7),Z2071,Z3412,Z6884⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6923,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R (R Z1231 u84 84) u120 120),(R u110 Z2167 110),Z3503⟩,⟨⟨(R u65 Z415 65),Z7245,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1574,Z2489,Z3824⟩,⟨⟨(R u71 Z740 71),Z7586,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1758,(R (R Z2715 u84 84) u120 120),(R (R Z4849 u12 12) u76 76)⟩,⟨(R u20 (R u4 Z986 4) 20),Z1951,(R (R (R Z3120 u108 108) u122 122) u128 128),Z5536⟩⟩,⟨⟨⟨Z247,Z7039,Z247,Z247⟩,Z1352,(R u44 (R u43 Z2247 43) 44),Z3593⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7357 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1598,Z2556,Z3881⟩,⟨⟨(R Z806 u76 76),Z7615,(R Z806 u76 76),(R Z806 u76 76)⟩,(R (R Z1816 u67 67) u107 107),(R u62 Z2777 62),(R (R Z4879 u12 12) u76 76)⟩,⟨(R Z1072 u69 69),(R u7 Z1990 7),Z3257,(R (R Z5735 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z7086,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1386,(R u126 (R u110 Z2382 110) 126),Z3661⟩,⟨⟨Z628,Z7474,Z628,Z628⟩,(R (R Z1656 u94 94) u128 128),Z2619,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z7732,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u4 Z1837 4),Z2866,(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2030,Z3355,(R (R Z5851 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),Z7149,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,(R Z1472 u30 30),Z2437,Z3753⟩,⟨⟨(R u110 Z696 110),(R Z7526 u28 28),(R u110 Z696 110),(R u110 Z696 110)⟩,Z1723,Z2652,(R (R Z4820 u12 12) u76 76)⟩,⟨⟨(R Z943 u3 3),Z7798,(R Z943 u3 3),(R Z943 u3 3)⟩,(R Z1894 u5 5),(R u121 Z2961 121),(R (R Z5311 u56 56) u120 120)⟩,⟨(R u71 Z1163 71),(R Z2079 u120 120),Z3422,Z6888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6893,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1172 71),(R u57 (R u43 Z2086 43) 57),Z3441⟩,⟨⟨(R u71 Z362 71),Z7193,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1495 u94 94) u125 125),Z2451,Z3775⟩,⟨⟨(R u7 Z713 7),Z7541,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1735,Z2659,(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7831,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z1919 u69 69),(R u57 (R u43 Z3030 43) 57),(R (R Z5440 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6933,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 (R u26 Z1242 26) 57),(R u44 (R u43 Z2191 43) 44),Z3522⟩,⟨⟨(R u65 Z427 65),Z7262,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1582,(R u57 Z2512 57),Z3861⟩,⟨⟨(R u71 Z749 71),(R Z7591 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1763,Z2735,(R (R Z4857 u12 12) u76 76)⟩,⟨(R Z1046 u5 5),(R u110 Z1959 110),(R u62 (R u57 Z3130 57) 62),(R (R Z5585 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,Z7060,Z288,Z288⟩,Z1369,Z2313,Z3616⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z7409,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1604,(R Z2584 u58 58),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z811,Z7632,Z811,Z811⟩,(R u44 Z1823 44),(R u62 Z2792 62),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z1079,(R u7 Z1997 7),Z3318,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7098,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1391,(R u126 (R u110 Z2391 110) 126),Z3677⟩,⟨⟨(R Z650 u69 69),Z7494,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u65 Z1689 65),Z2635,(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7743 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z1856,(R Z2874 u120 120),Z5216⟩,⟨(R u7 Z1135 7),(R Z2055 u56 56),Z3380,(R (R Z5861 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6898,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1183 20),(R u121 Z2117 121),Z3449⟩,⟨⟨(R u71 Z369 71),(R Z7205 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1499 u125 125),(R u44 Z2459 44),Z3784⟩,⟨⟨(R u7 Z720 7),Z7554,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1746,(R u20 Z2675 20),(R (R Z4837 u12 12) u76 76)⟩,⟨(R u20 Z971 20),Z1924,(R u121 Z3046 121),(R (R Z5500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6943,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1279 121),(R u43 Z2200 43),Z3564⟩,⟨⟨Z436,Z7298,Z436,Z436⟩,Z1589,(R u121 Z2541 121),Z3874⟩,⟨⟨Z774,(R Z7596 u28 28),Z774,Z774⟩,(R Z1788 u3 3),Z2758,(R (R Z4863 u12 12) u76 76)⟩,⟨Z1053,(R u110 Z1968 110),Z3211,Z5642⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7069,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1375,(R u110 Z2330 110),Z3635⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z7418,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2590,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z7694 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1828 4),Z2842,(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R Z1098 u30 30),(R u71 Z2013 71),Z3328,Z5817⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z7120,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u43 Z2402 43),Z3696⟩,⟨⟨Z654,(R Z7512 u28 28),Z654,Z654⟩,(R u65 Z1698 65),Z2644,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7753 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z1869 u68 68) u108 108),(R u57 Z2942 57),Z5264⟩,⟨(R u7 Z1143 7),Z2061,Z3386,Z6031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6902,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1222,Z2136,Z3472⟩,⟨⟨(R u1 Z389 1),Z7220,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1560,(R (R Z2478 u46 46) u64 64),Z3821⟩,⟨⟨(R u71 Z733 71),(R Z7578 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1753,Z2694,(R (R Z4842 u12 12) u76 76)⟩,⟨(R u20 Z977 20),Z1937,(R u121 Z3059 121),Z5509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6969,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u44 (R u43 Z2243 43) 44),Z3570⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7307,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1594,(R u121 Z2548 121),Z3878⟩,⟨⟨(R Z783 u12 12),Z7605,(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z1813 u67 67) u107 107),(R (R Z2767 u118 118) u125 125),(R (R Z4876 u12 12) u76 76)⟩,⟨Z1064,(R u7 Z1984 7),(R Z3234 u64 64),Z5662⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7077,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1379,(R Z2347 u125 125),Z3645⟩,⟨⟨(R Z620 u5 5),Z7442,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1649,(R (R Z2608 u118 118) u122 122),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z7707,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u44 (R u4 Z1833 4) 44),Z2862,(R (R (R (R Z4898 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z1114,(R u71 Z2021 71),Z3351,Z5842⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7145,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1464,(R u43 Z2413 43),Z3735⟩,⟨⟨Z683,Z7521,Z683,Z683⟩,(R u65 Z1704 65),Z2648,(R (R Z4812 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7780,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1874,(R u121 Z2955 121),Z5302⟩,⟨(R u7 Z1149 7),Z2074,Z3413,Z6885⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6924,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R Z1233 u84 84) u120 120),(R u110 Z2169 110),Z3505⟩,⟨⟨(R u65 Z418 65),(R Z7248 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1578,(R u110 Z2495 110),Z3825⟩,⟨⟨(R u71 Z742 71),Z7587,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1759,(R (R Z2717 u84 84) u120 120),(R (R Z4852 u12 12) u76 76)⟩,⟨(R u20 (R u4 Z989 4) 20),(R u110 Z1952 110),(R (R Z3121 u108 108) u122 122),(R (R Z5569 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z7045,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1358,(R u44 (R u43 Z2248 43) 44),Z3596⟩,⟨⟨(R Z491 u90 90),Z7398,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1600,Z2560,Z3882⟩,⟨⟨(R Z807 u76 76),Z7616,(R Z807 u76 76),(R Z807 u76 76)⟩,(R (R Z1817 u67 67) u107 107),(R u62 Z2780 62),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R Z1074 u69 69),(R u7 Z1992 7),(R (R Z3258 u125 125) u128 128),Z5739⟩⟩,⟨⟨⟨(R u7 Z316 7),Z7088,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1387,(R u126 (R u110 Z2384 110) 126),Z3663⟩,⟨⟨Z635,Z7480,Z635,Z635⟩,Z1659,Z2620,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z7734 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u44 (R u4 Z1838 4) 44),Z2868,Z4931⟩,⟨(R (R Z1127 u94 94) u118 118),Z2041,Z3359,(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),Z7155,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,Z1484,Z2443,Z3754⟩,⟨⟨(R Z699 u94 94),(R Z7528 u28 28),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1724,Z2655,(R (R Z4821 u12 12) u76 76)⟩,⟨⟨Z954,Z7809,Z954,Z954⟩,(R Z1897 u5 5),(R u121 Z2962 121),Z5419⟩,⟨(R u71 Z1165 71),(R Z2080 u120 120),Z3425,Z6889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20009 ok20009)
