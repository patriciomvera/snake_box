import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s9549 : Store4 := (node (node (node (node (node (lf 286739) (lf 140754200363224) (lf 4161011732) (lf 286739)) (node (lf 7583834161) (lf 3424633) (lf 7583834161) (lf 7583834161)) (node (lf 48934106505241) (lf 1008892084880998428) (lf 48934106505241) (lf 48934106505241)) (node (lf 7047274597) (lf 15704342600) (lf 7047274597) (lf 7047274597))) (node (node (lf 14631010459) (lf 3383707) (lf 127550328651798) (lf 14631010459)) (node (lf 1441187619047702576) (lf 12885426187) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810525) (lf 11543314476) (lf 1810525) (lf 1810525)) (node (lf 109412288167125515646877738) (lf 136353669906516) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 53330676293657) (lf 3440955) (lf 118753161887780) (lf 53330676293657)) (node (lf 12101532535098593321028) (lf 1026926274868150296) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15101304989) (lf 14630469690) (lf 15101304989) (lf 15101304989)) (node (lf 16175177957) (lf 118755510911008) (lf 16175177957) (lf 16175177957))) (node (node (lf 1917099) (lf 3408225) (lf 118753161936958) (lf 1917099)) (node (lf 5839167571) (lf 7527046286976412385308) (lf 5839167571) (lf 5839167571)) (node (lf 59930162274341) (lf 981901273039798344) (lf 59930162274341) (lf 59930162274341)) (node (lf 140753663541480) (lf 5368971276) (lf 140753663541480) (lf 140753663541480)))) (node (node (node (lf 614411) (lf 761917) (lf 118753161642004) (lf 614411)) (node (lf 34638576050203) (lf 3391869) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 116558702215196) (lf 66526426865737) (lf 66526426865737)) (node (lf 62129454227529) (lf 116561923440716) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 18143888236557) (lf 3326223) (lf 84667764310042) (lf 18143888236557)) (node (lf 46734412161093) (lf 14630469639) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869853) (lf 105557948629046) (lf 6241869853) (lf 6241869853)) (node (lf 7584194667) (lf 125358956118106) (lf 7584194667) (lf 7584194667))) (node (node (lf 7046750245) (lf 3440961) (lf 118753161936934) (lf 7046750245)) (node (lf 15705145547) (lf 123151745351704) (lf 15705145547) (lf 15705145547)) (node (lf 53332690034775) (lf 981890277923422272) (lf 53332690034775) (lf 53332690034775)) (node (lf 15906676909) (lf 3221389324) (lf 15906676909) (lf 15906676909))) (node (node (lf 24741897609229) (lf 3424613) (lf 972886377069330494) (lf 24741897609229)) (node (lf 102762974726248130400632900) (lf 8486276978811053899804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 107598678076771388835266596) (lf 14227767368) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 1007715) (lf 93462649454604) (lf 1007715) (lf 1007715)))) (node (node (node (lf 46731190542357) (lf 1941725) (lf 4161060884) (lf 46731190542357)) (node (lf 4362575931) (lf 3506557) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769369) (lf 11543167020) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121098345) (lf 117661971955796) (lf 8121098345) (lf 8121098345))) (node (node (lf 85837127663781805736280076) (lf 3457321) (lf 4161142816) (lf 85837127663781805736280076)) (node (lf 1753287) (lf 16643981323) (lf 1753287) (lf 1753287)) (node (lf 6241820749) (lf 14227767350) (lf 6241820749) (lf 6241820749)) (node (lf 7584194637) (lf 136354072559706) (lf 7584194637) (lf 7584194637))) (node (node (lf 162734700544036) (lf 3547567) (lf 972870983906361386) (lf 162734700544036)) (node (lf 129757137707210) (lf 14227767320) (lf 129757137707210) (lf 129757137707210)) (node (lf 12986944727638820388896) (lf 12885491776) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 13503516619794991923246) (lf 84666556301324) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1417386) (lf 3457387) (lf 1044953867785797694) (lf 1417386)) (node (lf 1769685) (lf 85766739279900) (lf 1769685) (lf 1769685)) (node (lf 1900773) (lf 14630469704) (lf 1900773) (lf 1900773)) (node (lf 958549) (lf 118753161936908) (lf 958549) (lf 958549)))) (node (node (node (lf 48930482233365) (lf 17248952545) (lf 1044953867785797652) (lf 48930482233365)) (node (lf 4362575901) (lf 10469212171) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930389) (lf 105564659515436) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905372803303) (lf 123159530176596) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 4228112411) (lf 3522861) (lf 93462649454628) (lf 4228112411)) (node (lf 48933703852103) (lf 10469212184) (lf 48933703852103) (lf 48933703852103)) (node (lf 14832853205) (lf 12885426234) (lf 14832853205) (lf 14832853205)) (node (lf 16175177963) (lf 136354475212896) (lf 16175177963) (lf 16175177963))) (node (node (lf 58827831877675) (lf 3391829) (lf 130849266188336) (lf 58827831877675)) (node (lf 62127843418185) (lf 1026943867054456856) (lf 62127843418185) (lf 62127843418185)) (node (lf 140752589652184) (lf 123158187999296) (lf 140752589652184) (lf 140752589652184)) (node (lf 13577312605488510992464) (lf 972862187813158924) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7449600047) (lf 3441009) (lf 118753162035268) (lf 7449600047)) (node (lf 48934106603593) (lf 105563585773596) (lf 48934106603593) (lf 48934106603593)) (node (lf 15571148998) (lf 1117018059967332424) (lf 15571148998) (lf 15571148998)) (node (lf 2039929) (lf 84666958954516) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 106507) (lf 1007723) (lf 4563664916) (lf 106507)) (node (lf 1396180759832092710) (lf 3449251) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 53332287332425) (lf 1035913683047874588) (lf 53332287332425) (lf 53332287332425)) (node (lf 7584161895) (lf 1117024657037197384) (lf 7584161895) (lf 7584161895))) (node (node (lf 1786011) (lf 3260685) (lf 84666556350490) (lf 1786011)) (node (lf 1441187619047702560) (lf 13690830859) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321755) (lf 116559775957036) (lf 6510321755) (lf 6510321755)) (node (lf 130857723322570) (lf 119861129461846) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 6778363941) (lf 3350935) (lf 122052099424292) (lf 6778363941)) (node (lf 1663051) (lf 12885426200) (lf 1663051) (lf 1663051)) (node (lf 14832804045) (lf 15033172026) (lf 14832804045) (lf 14832804045)) (node (lf 16175177933) (lf 7852245040) (lf 16175177933) (lf 16175177933))) (node (node (lf 1417261) (lf 3490145) (lf 122052099473470) (lf 1417261)) (node (lf 6107603027) (lf 7822194192156302082076) (lf 6107603027) (lf 6107603027)) (node (lf 107598678076773038304280644) (lf 1008922871206674504) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140753663525096) (lf 118753161641996) (lf 140753663525096) (lf 140753663525096)))) (node (node (node (lf 1206988891270258698) (lf 14020074998952721350716) (lf 93461307228180) (lf 1206988891270258698)) (node (lf 11585104751533025091626) (lf 3416479) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 48933972287513) (lf 119857237147676) (lf 48933972287513) (lf 48933972287513)) (node (lf 7584161893) (lf 119860458373196) (lf 7584161893) (lf 7584161893))) (node (node (lf 15944730714125) (lf 3277083) (lf 972862187813208090) (lf 15944730714125)) (node (lf 55530505183301) (lf 14630469643) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321749) (lf 119852807815222) (lf 6510321749) (lf 6510321749)) (node (lf 7315742821) (lf 126458467762266) (lf 7315742821) (lf 7315742821))) (node (node (lf 7046832167) (lf 3473729) (lf 972886377069330470) (lf 7046832167)) (node (lf 44535388921869) (lf 589848) (lf 44535388921869) (lf 44535388921869)) (node (lf 123710025195735) (lf 1008911876090298432) (lf 123710025195735) (lf 123710025195735)) (node (lf 15906480301) (lf 4160913420) (lf 15906480301) (lf 15906480301))) (node (node (lf 26941055082509) (lf 3457381) (lf 1044943972181000254) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 8855211860285916020764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 107598678076773038304034852) (lf 1008923970718318664) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 811091) (lf 972870983906312204) (lf 811091) (lf 811091)))) (node (node (node (lf 47832447000599) (lf 17181802716) (lf 93461709930516) (lf 47832447000599)) (node (lf 4094124077) (lf 3539325) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509781) (lf 94562832302124) (lf 123709622509781) (lf 123709622509781)) (node (lf 7584161865) (lf 8634058127770183745620) (lf 7584161865) (lf 7584161865))) (node (node (lf 1286298) (lf 3522857) (lf 118753161887776) (lf 1286298)) (node (lf 44535120453701) (lf 774704900767711256) (lf 44535120453701) (lf 44535120453701)) (node (lf 6241820701) (lf 14630469686) (lf 6241820701) (lf 6241820701)) (node (lf 7584194605) (lf 8855491120846208843872) (lf 7584194605) (lf 7584194605))) (node (node (lf 162734700625958) (lf 3490121) (lf 8560262121186212380714) (lf 162734700625958)) (node (lf 15839494349) (lf 1008923970718318616) (lf 15839494349) (lf 15839494349)) (node (lf 1153045214564942040) (lf 116561118134336) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 132507192090855) (lf 84666958954508) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 15839109290) (lf 3285391) (lf 1071975465952673854) (lf 15839109290)) (node (lf 1802453) (lf 10469457948) (lf 1802453) (lf 1802453)) (node (lf 1933541) (lf 15033172040) (lf 1933541) (lf 1933541)) (node (lf 8121147495) (lf 1044953867785797644) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 50031738724379) (lf 17248952513) (lf 4161044502) (lf 50031738724379)) (node (lf 4094009373) (lf 11543085067) (lf 4094009373) (lf 4094009373)) (node (lf 123159866687700) (lf 918828887084433452) (lf 123159866687700) (lf 123159866687700)) (node (lf 136905372803301) (lf 8855491114249139077204) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 35736342732825) (lf 3359031) (lf 972870983906312228) (lf 35736342732825)) (node (lf 57729796874311) (lf 442392) (lf 57729796874311) (lf 57729796874311)) (node (lf 14832853149) (lf 126450682888250) (lf 14832853149) (lf 14832853149)) (node (lf 15906726117) (lf 9150666049822886068324) (lf 15906726117) (lf 15906726117))) (node (node (lf 90067113590792198824411146) (lf 3424597) (lf 1044953867785797680) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 15033171992) (lf 62128917192781) (lf 62128917192781)) (node (lf 6913040483) (lf 1008918473160097864) (lf 6913040483) (lf 6913040483)) (node (lf 13577312605488510992432) (lf 4161011724) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4362477613) (lf 3457393) (lf 4362477613) (lf 4362477613)) (node (lf 48934106603545) (lf 918820090991411228) (lf 48934106603545) (lf 48934106603545)) (node (lf 15973802182) (lf 15301640264) (lf 15973802182) (lf 15973802182)) (node (lf 1693419988264583272) (lf 891797393312530452) (lf 1693419988264583272) (lf 1693419988264583272))))) (node (node (node (node (lf 221195) (lf 1007707) (lf 108856349032468) (lf 221195)) (node (lf 2040001) (lf 3473785) (lf 2040001) (lf 2040001)) (node (lf 66526963769429) (lf 1080949679992668188) (lf 66526963769429) (lf 66526963769429)) (node (lf 7047274569) (lf 16107044936) (lf 7047274569) (lf 7047274569))) (node (node (lf 1286173) (lf 3293453) (lf 84666959003674) (lf 1286173)) (node (lf 1441187618913386528) (lf 14227767307) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869909) (lf 119858310889516) (lf 6241869909) (lf 6241869909)) (node (lf 129758144315562) (lf 8634085152666482901082) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 6912663591) (lf 3375425) (lf 127550328700964) (lf 6912663591)) (node (lf 129207314784459) (lf 116553870278680) (lf 129207314784459) (lf 129207314784459)) (node (lf 14832803997) (lf 918839882200711232) (lf 14832803997) (lf 14832803997)) (node (lf 16175177901) (lf 2416082956) (lf 16175177901) (lf 16175177901))) (node (node (lf 26941055131685) (lf 3514795) (lf 127550328700990) (lf 26941055131685)) (node (lf 6107619411) (lf 8264916049926136627228) (lf 6107619411) (lf 6107619411)) (node (lf 107598678076773038304280612) (lf 1026937269984591944) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1007735) (lf 4161044492) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1207006483456303114) (lf 2105581) (lf 3221520404) (lf 1207006483456303114)) (node (lf 11585104751533025091610) (lf 3441021) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 66526426865689) (lf 8412724189696705167388) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121032805) (lf 123158993305676) (lf 8121032805) (lf 8121032805))) (node (node (lf 18143888187405) (lf 3375389) (lf 8560262112390119358490) (lf 18143888187405)) (node (lf 55531042054213) (lf 15033171979) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321741) (lf 126450682888246) (lf 6510321741) (lf 6510321741)) (node (lf 7315742765) (lf 128657491050586) (lf 7315742765) (lf 7315742765))) (node (node (lf 7046832165) (lf 3506497) (lf 118753162035238) (lf 7046832165)) (node (lf 44535388872717) (lf 963886874261880856) (lf 44535388872717) (lf 44535388872717)) (node (lf 123160269373654) (lf 1035933474257174592) (lf 123160269373654) (lf 123160269373654)) (node (lf 1957999) (lf 108856348934156) (lf 1957999) (lf 1957999))) (node (node (lf 90673421238059478307651620) (lf 3506533) (lf 118753162035262) (lf 90673421238059478307651620)) (node (lf 14765719765) (lf 85766739247132) (lf 14765719765) (lf 14765719765)) (node (lf 15839592677) (lf 14362001480) (lf 15839592677) (lf 15839592677)) (node (lf 991349) (lf 4161142796) (lf 991349) (lf 991349)))) (node (node (node (lf 18143619768341) (lf 17249018097) (lf 118753161887764) (lf 18143619768341)) (node (lf 4094124061) (lf 3383707) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043093) (lf 11543199788) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121032777) (lf 119860995244116) (lf 8121032777) (lf 8121032777))) (node (node (lf 1802397) (lf 3309867) (lf 122052099424288) (lf 1802397)) (node (lf 48933166964805) (lf 85766739034136) (lf 48933166964805) (lf 48933166964805)) (node (lf 6241755165) (lf 15033172022) (lf 6241755165) (lf 6241755165)) (node (lf 7315693645) (lf 9150639026026098540640) (lf 7315693645) (lf 7315693645))) (node (node (lf 162734700625956) (lf 3375437) (lf 5369217072) (lf 162734700625956)) (node (lf 7449747535) (lf 14362001432) (lf 7449747535) (lf 7449747535)) (node (lf 123709958095064) (lf 119859653066816) (lf 123709958095064) (lf 123709958095064)) (node (lf 131957436268774) (lf 891797393312530444) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1933485) (lf 3342703) (lf 1044957166320730174) (lf 1933485)) (node (lf 14497276102) (lf 864776895194464284) (lf 14497276102) (lf 14497276102)) (node (lf 15839592677) (lf 1053967664244621384) (lf 15839592677) (lf 15839592677)) (node (lf 8121147447) (lf 4160929812) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 85231410240267290920763402) (lf 17248821441) (lf 4161060886) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 442379) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354476007636) (lf 954857684640268332) (lf 136354476007636) (lf 136354476007636)) (node (lf 131957033582820) (lf 9150639019429028773972) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 53328528777241) (lf 3359035) (lf 4161142820) (lf 53328528777241)) (node (lf 48933703852101) (lf 475160) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101305045) (lf 589882) (lf 15101305045) (lf 15101305045)) (node (lf 15906726093) (lf 7852130336) (lf 15906726093) (lf 15906726093))) (node (node (lf 1409195) (lf 3359067) (lf 108856349327422) (lf 1409195)) (node (lf 62128917192777) (lf 774704901438930972) (lf 62128917192777) (lf 62128917192777)) (node (lf 7181475939) (lf 13690830920) (lf 7181475939) (lf 7181475939)) (node (lf 13577312604388730732592) (lf 4563664908) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7583703085) (lf 3482023) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348809) (lf 954848888547246108) (lf 53332287348809) (lf 53332287348809)) (node (lf 1908841) (lf 15435874376) (lf 1908841) (lf 1908841)) (node (lf 1693419988130267224) (lf 84667764260884) (lf 1693419988130267224) (lf 1693419988130267224))))) (node (node (node (node (lf 352267) (lf 1007675) (lf 5368971284) (lf 352267)) (node (lf 2031808) (lf 3539321) (lf 2031808) (lf 2031808)) (node (lf 53332287332377) (lf 10469572636) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528037642341) (lf 16643981384) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 18143888236565) (lf 3326221) (lf 891797393312579610) (lf 18143888236565)) (node (lf 2097345) (lf 14362001419) (lf 2097345) (lf 2097345)) (node (lf 6241869901) (lf 123156845821996) (lf 6241869901) (lf 6241869901)) (node (lf 1941613) (lf 123159932829786) (lf 1941613) (lf 1941613))) (node (node (lf 3288653861) (lf 3408193) (lf 118753161887782) (lf 3288653861)) (node (lf 14631403723) (lf 117653516124184) (lf 14631403723) (lf 14631403723)) (node (lf 14832738461) (lf 963875879145504832) (lf 14832738461) (lf 14832738461)) (node (lf 15906676941) (lf 2550300684) (lf 15906676941) (lf 15906676941))) (node (node (lf 26941055131661) (lf 3391845) (lf 108857020432446) (lf 26941055131661)) (node (lf 1744981) (lf 8412490002516081475612) (lf 1744981) (lf 1744981)) (node (lf 107598678058756990325784612) (lf 1035944469373550664) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 974947) (lf 118753161674764) (lf 974947) (lf 974947)))) (node (node (node (lf 9961593105864873558022) (lf 2105565) (lf 4161044500) (lf 9961593105864873558022)) (node (lf 11585104750433446215706) (lf 3473789) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332287234073) (lf 123155772080156) (lf 53332287234073) (lf 53332287234073)) (node (lf 7047258185) (lf 8265105231896812109908) (lf 7047258185) (lf 7047258185))) (node (node (lf 85837127663781805736280084) (lf 3490077) (lf 4161060896) (lf 85837127663781805736280084)) (node (lf 55531042086981) (lf 16107044875) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321693) (lf 589878) (lf 6510321693) (lf 6510321693)) (node (lf 7584194661) (lf 131956025983066) (lf 7584194661) (lf 7584194661))) (node (node (lf 1333122667527847972) (lf 3522881) (lf 93462649503786) (lf 1333122667527847972)) (node (lf 100344827939109294114947084) (lf 1008922871206674456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 14967062742) (lf 1053947873035092032) (lf 14967062742) (lf 14967062742)) (node (lf 62129856929895) (lf 118753161543692) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 90673421238059478307602444) (lf 3539301) (lf 127550328799294) (lf 90673421238059478307602444)) (node (lf 14765719765) (lf 10469425180) (lf 14765719765) (lf 14765719765)) (node (lf 15839592677) (lf 1035947767908483144) (lf 15839592677) (lf 15839592677)) (node (lf 958565) (lf 118753161773068) (lf 958565) (lf 958565)))) (node (node (node (lf 48930482233367) (lf 17249018081) (lf 127550328651796) (lf 48930482233367)) (node (lf 4362575917) (lf 196619) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930391) (lf 864785691287486508) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835916005) (lf 8634085149367948017748) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 4228128799) (lf 3391789) (lf 127550328651808) (lf 4228128799)) (node (lf 57729259987013) (lf 1026906483658555416) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101305051) (lf 105557948629050) (lf 15101305051) (lf 15101305051)) (node (lf 7315693613) (lf 128657893703776) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400875) (lf 3342673) (lf 127550328651824) (lf 1400875)) (node (lf 53331750395977) (lf 14630469656) (lf 53331750395977) (lf 53331750395977)) (node (lf 140752589668568) (lf 8412724209487914467392) (lf 140752589668568) (lf 140752589668568)) (node (lf 16040935654) (lf 84667764260876) (lf 16040935654) (lf 16040935654))) (node (node (lf 3288719403) (lf 3408241) (lf 972888576092618820) (lf 3288719403)) (node (lf 53332287348821) (lf 8412580074508629049372) (lf 53332287348821) (lf 53332287348821)) (node (lf 131407277777095) (lf 1080989262411497544) (lf 131407277777095) (lf 131407277777095)) (node (lf 7986798647) (lf 84666556301332) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1278107) (lf 3482023) (lf 118753161887766) (lf 1278107)) (node (lf 1581121) (lf 475147) (lf 1581121) (lf 1581121)) (node (lf 104576584816600607743361050) (lf 1053936877918814252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136355549880548) (lf 128657088397396) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 53330676293661) (lf 3391803) (lf 118753161773092) (lf 53330676293661)) (node (lf 57729796874309) (lf 105557948629016) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101305037) (lf 14227767354) (lf 15101305037) (lf 15101305037)) (node (lf 15906726061) (lf 8254783520) (lf 15906726061) (lf 15906726061))) (node (node (lf 15704883371) (lf 3318163) (lf 5369266238) (lf 15704883371)) (node (lf 12396644407632502292552) (lf 774704902646890524) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 57731139018789) (lf 963886874261880904) (lf 57731139018789) (lf 57731139018789)) (node (lf 132507124990184) (lf 108856349032460) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 62126769446957) (lf 3408249) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348761) (lf 981870486714122268) (lf 53332287348761) (lf 53332287348761)) (node (lf 66527500755045) (lf 1080992560946430024) (lf 66527500755045) (lf 66527500755045)) (node (lf 16712016089) (lf 972862187813158932) (lf 16712016089) (lf 16712016089))))))
set_option maxRecDepth 524288 in
private def p9549 : Prog := (q (q (ReplayFast.packedGroup 6 0xe60d6806c800300e400041a1833206820e2c1c500e9033e09680ce84470b040fe40c1844602ac06041e1851e07ea074c13101d1060e0c1830281ef07bc0f8836481bb03dc0f08363059e04041c7401b8036025401d809d01ba00ba140c1bb02e507a604e835082c70a040f48162862308440b941f583ea0cca16dc13305fd0b560e4817285a3083c01a42c385860f1a045c09101150b0e1e2804707910aee18c8311013a0c5212fc2bb04be0b0a166c331067e02741a942c586a2026404882f0844b081c19e4113812e026416f406982260b12033c06900ce103202dc05b04490a0e0e2828284430c2c09783a68437026c097825083b702bc10d4153835e076a0a5c14b02a507de04e8175840e024423e406d812601b20b5c1c902dd03fe07f816a806f071c0ba400f806e003a041c1f7008a020a045c08b013a0882111c0ab04450b260f8813304a100b6016802b004e0f72016c3d3005a1092112c22507990b161e783ff0052102215fc3f90052100a112c40500520fea0eec22503b90af60c783ba8573085c0ac403d85720d64161803d05f10ae615c830f00760b6a15cc041007e0ae2100c217040109d609d828284db04bc04a8275013a037611682730119032e06e81af0195089611281fa81070274041421b83560f2a100c117040101b602c806c840b0814103834083a70af422783e900d610e2082c105073204c41c641a183a6077a032c06508a20fbc034843e80cb0684032806b07d506861f38067087505460488314828f086c05340a1812e02820a0c093012e0ce2088c26504d9035e020812d01ae0542082c12b025a0e2207ec0fd020a044207ec3870742040c1dc40f781ee03f2047c091011d03ee0a081ea81a3051c0684033804600ca07cc2d702160dc2061c0c301f60b2c07c82d481f7042c07d836c81870da41c8810105a1004e1a3832900260afa02bc0570186068213cc04302d1089e11380de84db0e9c092839884cb04ac091839484a7025c101410783860a0a07fc26503b9032e13c8106818309b412980c0815302a423c847701960fc207ec0fd06be03fc16241e1859a0dac07d82c88323064404081e086f307c411f42d381020c5a11fc097008208fc10542cd81f2042c16940fd81fa043c166420380820292084c20306f104160828109021a0b22088c39902220b42050c07b014105160a280f2872707041414379840a0eb2126c12b02460e4a117c22f04990b66092812b07490b1e0928131071503a605780e8847f093c11f427788da11a4059846082cb11fc0b24263807e00ec16c420d84c60bda0edc18703b505b60cb816c83b30374106410784ee076207bc10701ed0b06074827e82f702c40bd4289835e082a131c03d058107ce0c4826281ef040c07b82c682ff05fc0f94169835605a2017c095005d098e0d583d6803b051c00e425d84b207ea115c181008606dc14441e183ba08940fe4169815e05a2089c1e1022610aa0e7c37d039e0e020c9c19303220de2017c129005d088e0da816283e707cc0ad825d03f50836131815083c300b401383d881a701fc04b80a4811305740d5816480ef05cc0cf405b80b6109c01583de80b700b401383d4803b072c069400b81020292000c08900ce002c00e800100b5002e11582230015016e03b805a83bf077c10681e084bb09fc13381628063097401843d7815a0f2e0ae816284f306bc0958103031202b40744073839601ca037c1b7012e010c03d806e809f09bc119804e84cb099413c40e18266004407040ef827a03ba15ec2bd00d201941f642bd87ca019c21e40eb832207ea070c0e101f603aa149c28d04d6058a148c2930522100401583da85270a4c2114295805a009c1eb429387ee00b41e84291804e00a41e5411380560f8a077c11301dd05a60ae8168851f076c112c21f0509016e033800b044a016a131c263051d0a2e0a380348513056c0b24213842e04f41094283842a084a11ec28d043e07720f5c217042506c609c80ee81d308f4133816303d603a2067c0db0362033a13ec12f000a000c04c8275807e00c20abc141006903460e580d082ab055c1078154834b06f40d2423b84760282006c0cd001909a60d782508147082c12780a28343080c0d0416783de059a0b4c1ef02d10076002801c8017000c005400d80060032075c1f101d507ee0f681fa823f081408f408f840e023a046c207011907f60f681fc81d307c4074416b83de05aa0b1c1ef02c505960f7816484cb0a0c134425185160a2211bc28b046d093e128824e8473094411c423384a208ca131c26504c5094e1328252845f0994117427184fa09c2135c27d04d5090e121827484af090c12b420b8526082a147c29104150a26144820a851b0a3c1054281851a082a114c1450909003e114800e84bf027415e405b800e016a11fc09700f6029211ac28b047d089e12b8243044d089611a825f044908c613e823084f70204050425985060a0211ec28b04b108860508221047909ce14a823c845709cc115421f843e09ea0a1c14301d900be00d802e849b09340514245842a120a110c2210489121608a80ee8477091414a823a84b70a0c12d425d84ba0a54116448383320802240c119042e080223fc20b04d20a0c146447d84160284144828b048d099e145826688f7072c09f82128117081c04e80910115) (q (ReplayFast.packedGroup 6 0x3ec00c8067010f02441a04067837a03ec1d383af0102019c123820305ad02161d78081035e019604c82c9048e00c605282d680530ebc04082c7035e07bc19981f70681001e0d9803f0436001a011c355075e008c1d381b300f60b5c020802902460ef41df823e80530ccc01183a7008206cc02d8395003207c403683408047025c03d833300460eac04183408047085c027837103fe065c1d4804300ca05641c5400986aa06640d08245009e01a416b8109075a0e9c00c8395035a0de2003c24701a5001604b8086800702f40148023010a0014004800305560a641508099000e0a940718030800f0ac400382ad00460a6404282a1013200a415580050012000c09e8485054e0394018c03100760a5a003c02305320214150827d000e08b2014c29f00460a64158808f0052018c1564029811e0ac415682a501a20a9c014824104b6038414b4029811a0014014829c811f0234002800304da0a72046c0850541022e0f7828880470ac4042815700460a7c14d82a10282001414e809d011a08d412380a08047022c011800500060f44150829f013a0a72045c28b02760a0c15682a3055e002400180cf04aa001e1398005000e0a7c04782a0810b0214158408782b6060401b407d838a0b540ce407782ee031c0d14071870a01f4169406d840e02441604069822a004a033c1ef04d1012e0c0807b0086012a032c1af031202ac06c4063823206c202fc18900ed016e114801280b3036c0794057832e05aa027c2010025012605e8386805b04fc0f54027804e10da006c0cd044e003200cc05b009e00b40248059003201ec045404980be000402b8163020a02e40d4804900da070c13a405f809e0064016805700b601fc045805903d1016e000815080af041401680630222031405b404f868604ac19f404b809e08aa024c39b02560eca023c07d0086062c01c402d819202e400e810480330cc40958334802f019c05d4015817e005c0ff80b50032012420880150839006620780150835005e00c8015002e105200cc3f50032107a013c431009610ba010c1ab03de0a341388056802700cc0008087004207fc01380128043004c0108027816205e2010c001010e004c1228197004203c4030801f02f6037402e81cd00d2019416f82e305d60b9c06582e48043000405980868027009c0a280270026000404380b101e204e401081ff00bd009e019801300e2000402380b100ba007c013802d01ba046c032814f05ba0114174402d8162007c043805b03fe00b202dc02701d2029a023c1c500e1004e03881c5006601c402d80130002021c0ff811f008e00b408d4047890204e40a6814908c610d423a80a90885004e0198001010e016c07880f7023e026c11280b301ba049420f8441088e11842198013008e052c0b0847c8167055409b82b880e301c4019c035027600ca038c00100b60674058801f00be067408f8291060a0ad40c180b480bf01c401380e880b70004043805b03fe05c202dc0ed00020b54043817103360a0402f81730422016c15c80dd0162019415d80a680b707540fc811f018611ca016c21901f9009e016805b0166009c2148027052a0ff2036c39d02560ed2035c06d04c2035a033c2c300ce01ac20940d981b203fa064c32702560c8a01bc1b7006d02560f6824704920324128407383da01cc0f381e5052500be04a802e806304a401840fd83be08740eb40f3825a08f2064c1e504b902fe0008086817b00040b14037808600da016c02d057e0b0a05dc067081502e609981b4816b105c2108015086d029e13b80a708be02e422e40a7816a02f42334071814e01c422e80bf08cd029e23580a708dd02de02e81a48153057c0a540a781661192038c0bb016e117a01bc1ef02c900060ca814700c201740fd801f010a00041068281006e03f408e80c900ca01a417082df01520b8a030c07100ea06fc0304001810a067c0c6805d014e07ec00f8085041e03cc07e811d08b610b42298471083200041f9421d8372078a106c31101e503b618880ec83f70b44053414f88961124059844c826f04dc0a7414986e205241b941f9839e0e12060c043007101de06c80c080e707ec13f825904ce01ca01bc1c700ee00da0b1c1f9010d052e10e8263041a0d5a068c117029501ce0f7816280af01cc02b80d0843b0bdc15b8041061907a61db812b073d048e110812302520c3a0d4c2d9049a0e5a0a8c35902560d4a0a0c14102a20c62099c13302560c3a092c12505fa0494097836282b304fc0ac4195843a029a044c08903520bf2089c113032a0dda0d4c13302520d8208fc11f0652047c0f48336823f0cf404e832e806300c408f4135835204d4097835a83530c0409682fa832b044c0d483748127024c19b80970625029604c803b0149044e0d581af06fd026e08982f501360c5a092c13302560c02044c12505b500e6044803904dd024e0498091062d054e0408152827304e4079402b839601d2014c091051d009e013802b0052101a013c2c3004e0f820c9c043007308e401c418d845e06340c9819506ed08be11782bd070508be0c58192829704dc10b814a81d303a4179414982920db2033c0670585020e04e823b0105032e0c480ca805f08bc017400180560002074c0e905f10b0604e80a2851f027404641b5861204bc1cc40e9813a0bba036c1b501d1) (ReplayFast.packedGroup 5 0x8540cc81e2801b00141be400981320022002c00d0092001400e838500120c8403f8097067a020c1974005801e0dec0048225000a0c82007c20900020d44197800d064201ec041833c801b01d4001c00d0092084414183850002000c0408350800700340e48001023e01241088283070a0dec0c581ef0396069c004835d067a02440ba800f024e04c4001806306d10036190800d00320dec00080710086047c21e401980020d4419081b9070200341bd8019067a01ec0218049007205f40274019804606e41088049020e0034000837b03de024c0d38225023e0064146802504d600a4010802b00f60c6c18f81db009a05a2015c317068a09e41a740298092084424280128033012409a805b00310096006837b03de000404981a7044a11f41058317069e064c19b4023801a00041bd81ef0126069c0248225070a01c40c5811f0046115c0de8025003211f418b834f008e0cda012c1ff028500360008093042201241c981c700e20034011c001070a069c112811f07861154009802308fa0d1406d834a8047012409a822900310036108804907260e140dd800100e2047c00681d5039e1162010c31d00f60d4a007c22506ba01641b9400d832e013a004c00106a1000e1b8800d000200940018057064a00240114003801e0ea40f78021075e06bc000835500060e540098069045203bc1858123007a0e9c04c83c103b100860108025048a000c0348394804b0eac0128029066601141d4815b001e0ebc02f838b00020d54025802b064900a601481c5064900a601283a907560614021822b04de08cc02a807b00410096000801d075e0b5c1d5818506aa0204199804500a608c412580a500660c2a010c00106a900760e0819b02dd003e16b80f9021e04041ca83a701de0e8a001c371001a003c0018043031e0c9400e83a702060b5c035802b071500760098201033201f2007c00d00060dc4056818f001e07fc222400f831e09141d5833302b601140b3826f04660142006c0bd0761000e00180e705520ebc0d780210762061c040800d0412099409881f501d607740f0827f050e0354133824f001609ec03c800f04ae090c06f80ad03e605fc0e8400d875e020401083b1030e06bc00e838b001a0c2c04c8095006100761d780210762061c0d780af010e01ca006c025075e020401083b1030e06bc16b810d03fa088c0c8827f050a0a1c0568237043e093c00e8153064a0354129800d00dd008610283af010206bc0108065061500861d7818b00ce0eb4040802901ce008400c82170682030423d832480430ebc0c58067075a05740148087004200dc19240678052039c0de80850616))) (q (ReplayFast.packedGroup 3 0xda40f8800d066e0cec1788009033200ec08980a2801b000401982c50016012400380d1001a003c0088306801701240008007006603441008005044a0dbc1a482ff0012066401d837b00160e12007c03300020d4400d8306801b00cc000832905da0cac01d8011005d001e0008351001a01241b9832f001e0dec0f78007003206841c082cb03560104036833c8033001c007837b03de0cbc1c28081035e07dc19e4007800e048401a400f801a0026001816d0091001e1b9809f001a01241128307007e00241bd801d00ae0e141908071077a001a004c03f001204bc112800b001e0e12005c00b049e022a007c0490006) (q (ReplayFast.packedGroup 2 0x7fc219400784be0b3407482bb0022005a002c0bf022a03c2001c10b001200cc0248001000e004c0688003022e084c0448201059600b4162800b000a01dc07a400580660004002834d06ce0cec181832d0022006a004c001023e01240098003000e084c165800100660b14024800701a2080400282250112) (ReplayFast.packedGroup 0 0x2fc00080130066001400f806100ba001c14881d305660b8c00a8003004e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9549 : (runProg 5 (evenMask 217) (s9549,get4 s9549 0) p9549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h68 h76 h82 h84 h90 h93 h94 h100 h104 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u89 := (R (R (R u90 (R (R Z1339 u74 74) u82 82) 90) u94 94) u122 122)
  have u92 := (R (R (R u90 (R (R Z1340 u74 74) u82 82) 90) u94 94) u122 122)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u95 := (R (R (R (R (R Z1605 u79 79) u87 87) u91 91) u93 93) u127 127)
  have u75 := (R (R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79) u91 91)
  have u83 := (R (R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87) u91 91)
  have good : Claims4 f s9549 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3118 u122 122) u123 123),(R (R (R Z7073 u74 74) u80 80) u95 95),(R u1 Z15 1)⟩,⟨(R u20 Z1200 20),Z3860,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2251,(R Z4995 u100 100),Z2251,Z2251⟩,⟨(R u20 Z2670 20),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z3341,(R (R Z7263 u75 75) u95 95),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z4467 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2348,(R (R (R Z5257 u63 63) u100 100) u127 127),Z2348,Z2348⟩,⟨Z2744,(R (R Z5788 u63 63) u127 127),Z2744,Z2744⟩⟩,⟨⟨Z777,Z3593,(R (R Z7535 u82 82) u95 95),Z777⟩,⟨(R Z1844 u4 4),(R Z4832 u76 76),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u126 Z2390 126),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z2809 126),(R Z6335 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93),Z3759,(R (R Z7772 u95 95) u98 98),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93)⟩,⟨(R u57 Z2086 57),Z4926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2579,(R Z5664 u100 100),Z2579,Z2579⟩,⟨(R (R Z2929 u88 88) u104 104),(R (R (R Z6941 u70 70) u80 80) u104 104),(R (R Z2929 u88 88) u104 104),(R (R Z2929 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u62 Z3193 62),(R (R Z7078 u74 74) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1461,Z3874,Z1461,Z1461⟩,⟨Z2256,(R (R Z5020 u63 63) u127 127),Z2256,Z2256⟩,⟨Z2678,(R (R Z5716 u63 63) u127 127),Z2678,Z2678⟩⟩,⟨⟨Z654,Z3390,(R (R Z7302 u80 80) u104 104),Z654⟩,⟨Z1723,(R (R Z4645 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u62 Z2358 62),(R (R Z5431 u91 91) u100 100),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z2774 62),(R (R Z5827 u63 63) u127 127),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u20 Z974 20),Z3616,(R (R Z7608 u83 83) u98 98),(R u20 Z974 20)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R Z4842 u76 76) u100 100),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨Z2402,(R Z5590 u100 100),Z2402,Z2402⟩,⟨(R u126 Z2816 126),(R (R (R Z6890 u70 70) u74 74) u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z1082,Z3778,(R Z7778 u95 95),Z1082⟩,⟨Z2157,Z4932,Z2157,Z2157⟩,⟨Z2585,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2585,Z2585⟩,⟨(R u57 Z2942 57),(R (R Z6973 u70 70) u95 95),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨Z453,(R u126 Z3207 126),(R (R (R Z7098 u74 74) u83 83) u95 95),Z453⟩,⟨(R u62 Z1504 62),Z3878,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2261,(R (R (R Z5221 u63 63) u91 91) u127 127),Z2261,Z2261⟩,⟨(R u20 Z2684 20),(R (R Z5760 u63 63) u127 127),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z676,Z3512,(R (R (R Z7435 u80 80) u88 88) u95 95),Z676⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R Z4731 u63 63) u127 127),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R u62 Z2365 62),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z2786 62),(R (R Z5837 u63 63) u127 127),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z3620,(R Z7639 u88 88),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R Z2480 u64 64),(R (R (R Z5597 u63 63) u100 100) u127 127),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z2851 u63 63),(R (R Z6923 u70 70) u95 95),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),Z3806,(R Z7792 u95 95),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),(R (R Z4967 u93 93) u100 100),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122)⟩,⟨(R (R (R (R Z2610 u82 82) u98 98) u113 113) u122 122),(R (R (R Z5686 u63 63) u100 100) u127 127),(R (R (R (R Z2610 u82 82) u98 98) u113 113) u122 122),(R (R (R (R Z2610 u82 82) u98 98) u113 113) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7012 u70 70) u98 98),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨Z559,(R u126 Z3304 126),(R Z7168 u74 74),Z559⟩,⟨(R u62 Z1516 62),(R (R Z4119 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2280,(R (R Z5246 u63 63) u127 127),Z2280,Z2280⟩,⟨Z2697,(R (R Z5773 u63 63) u127 127),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z719 7),Z3534,(R (R Z7503 u82 82) u95 95),(R u7 Z719 7)⟩,⟨Z1823,(R (R (R Z4750 u63 63) u76 76) u127 127),Z1823,Z1823⟩,⟨(R u126 Z2380 126),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z2800 126),(R (R Z5852 u63 63) u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z1032,Z3708,(R (R Z7704 u88 88) u95 95),Z1032⟩,⟨Z2042,(R Z4883 u76 76),Z2042,Z2042⟩,⟨(R (R Z2506 u80 80) u104 104),(R (R Z5637 u63 63) u127 127),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨(R Z2899 u64 64),(R Z6928 u70 70),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z1149 7),Z3828,(R (R Z7808 u98 98) u104 104),(R u7 Z1149 7)⟩,⟨Z2244,(R (R Z4990 u63 63) u127 127),Z2244,Z2244⟩,⟨(R (R (R Z2663 u83 83) u113 113) u123 123),(R Z5696 u100 100),(R (R (R Z2663 u83 83) u113 113) u123 123),(R (R (R Z2663 u83 83) u113 113) u123 123)⟩,⟨Z3071,(R (R Z7060 u74 74) u98 98),Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 (R u57 Z3129 57) 62),(R (R (R Z7074 u74 74) u80 80) u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z3861,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2253,(R Z4997 u100 100),Z2253,Z2253⟩,⟨(R u20 Z2673 20),(R Z5705 u100 100),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),Z3376,(R (R Z7298 u80 80) u95 95),(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z4551 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),(R (R Z5276 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z2766 u113 113) u125 125),(R (R Z5795 u63 63) u127 127),(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩⟩,⟨⟨(R u20 Z877 20),Z3613,(R (R Z7536 u82 82) u95 95),(R u20 Z877 20)⟩,⟨Z1871,(R (R (R Z4837 u63 63) u76 76) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2391 126),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z2812 126),(R (R Z6497 u88 88) u95 95),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z1076,Z3762,(R (R Z7773 u95 95) u98 98),Z1076⟩,⟨(R u57 Z2089 57),Z4927,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2581,(R Z5665 u100 100),Z2581,Z2581⟩,⟨(R (R Z2930 u88 88) u104 104),(R (R Z6942 u70 70) u80 80),(R (R Z2930 u88 88) u104 104),(R (R Z2930 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R u62 Z3194 62) u64 64),(R (R Z7083 u74 74) u82 82),(R (R Z268 u2 2) u8 8)⟩,⟨(R Z1469 u25 25),Z3875,(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨Z2257,(R (R Z5035 u63 63) u127 127),Z2257,Z2257⟩,⟨(R u20 Z2679 20),(R (R Z5731 u63 63) u127 127),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z657,Z3446,(R Z7303 u80 80),Z657⟩,⟨Z1724,(R (R Z4647 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u62 Z2360 62),(R (R Z5446 u91 91) u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z2777 62),(R (R Z5831 u63 63) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u20 Z977 20),Z3617,(R Z7614 u83 83),(R u20 Z977 20)⟩,⟨Z1928,(R (R (R (R Z4848 u63 63) u76 76) u100 100) u127 127),Z1928,Z1928⟩,⟨Z2428,(R Z5591 u100 100),Z2428,Z2428⟩,⟨(R u126 Z2818 126),(R (R (R Z6892 u70 70) u74 74) u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z1088,Z3780,(R Z7780 u95 95),Z1088⟩,⟨Z2159,Z4934,Z2159,Z2159⟩,⟨Z2586,(R Z5673 u100 100),Z2586,Z2586⟩,⟨(R u57 Z2945 57),(R Z6978 u70 70),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨Z503,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7107 u74 74) u88 88),Z503⟩,⟨(R u62 Z1509 62),Z3879,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2269,(R (R Z5223 u93 93) u100 100),Z2269,Z2269⟩,⟨(R u20 Z2685 20),Z5764,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),Z3515,(R (R Z7457 u80 80) u95 95),(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94)⟩,⟨Z1819,(R Z4734 u76 76),Z1819,Z1819⟩,⟨(R u62 Z2367 62),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z2787 62),Z5847,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u28 28),Z3658,Z7683,(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),(R Z4869 u76 76),(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨(R Z2501 u104 104),(R (R Z5616 u63 63) u127 127),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z2852,(R (R Z6924 u70 70) u98 98),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),Z3823,(R Z7793 u95 95),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122)⟩,⟨(R (R (R (R Z2611 u82 82) u98 98) u113 113) u122 122),(R (R (R Z5692 u63 63) u100 100) u127 127),(R (R (R (R Z2611 u82 82) u98 98) u113 113) u122 122),(R (R (R (R Z2611 u82 82) u98 98) u113 113) u122 122)⟩,⟨(R u57 Z3020 57),(R Z7032 u70 70),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨Z609,(R u126 Z3305 126),(R (R (R Z7206 u75 75) u82 82) u95 95),Z609⟩,⟨(R u62 Z1520 62),(R (R Z4251 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5247 u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2703,Z5783,Z2703,Z2703⟩⟩,⟨⟨Z770,Z3572,(R Z7508 u82 82),Z770⟩,⟨Z1824,(R (R (R (R Z4812 u63 63) u76 76) u91 91) u127 127),Z1824,Z1824⟩,⟨(R u126 Z2384 126),(R (R Z5527 u93 93) u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z2803 126),Z5860,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z1044,Z3710,(R Z7728 u88 88),Z1044⟩,⟨Z2044,(R (R (R Z4888 u63 63) u76 76) u127 127),Z2044,Z2044⟩,⟨(R u57 Z2509 57),(R Z5656 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z2900 u64 64),(R (R (R Z6937 u70 70) u80 80) u95 95),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u20 Z1193 20),Z3829,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2246,(R Z4991 u100 100),Z2246,Z2246⟩,⟨(R (R (R Z2665 u83 83) u113 113) u123 123),(R (R (R Z5697 u63 63) u100 100) u127 127),(R (R (R Z2665 u83 83) u113 113) u123 123),(R (R (R Z2665 u83 83) u113 113) u123 123)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7061 u74 74),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u62 (R u57 Z3130 57) 62),(R (R Z7075 u74 74) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z3862,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2254,(R Z4999 u100 100),Z2254,Z2254⟩,⟨(R u20 Z2676 20),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z652,Z3378,(R (R Z7299 u80 80) u98 98),Z652⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z4587 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),(R (R Z5291 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R Z2770 u113 113) u125 125),Z5819,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩⟩,⟨⟨(R u20 Z926 20),Z3614,(R (R Z7544 u82 82) u98 98),(R u20 Z926 20)⟩,⟨Z1905,(R (R Z4839 u76 76) u100 100),Z1905,Z1905⟩,⟨(R u126 Z2393 126),(R Z5587 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z2813 126),(R (R (R Z6887 u70 70) u74 74) u82 82),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z1077,Z3763,(R (R Z7774 u95 95) u98 98),Z1077⟩,⟨(R u57 Z2095 57),Z4930,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2582,(R Z5666 u100 100),Z2582,Z2582⟩,⟨(R u57 Z2938 57),(R (R (R Z6950 u70 70) u82 82) u95 95),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R u126 Z3201 126),(R (R (R Z7084 u74 74) u82 82) u88 88),(R (R Z269 u2 2) u8 8)⟩,⟨(R Z1470 u25 25),Z3876,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2258,Z5036,Z2258,Z2258⟩,⟨(R u20 Z2681 20),(R (R Z5737 u63 63) u127 127),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z663,Z3451,Z7393,Z663⟩,⟨Z1726,(R (R Z4671 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u62 Z2362 62),(R (R Z5449 u91 91) u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z2781 62),(R (R Z5834 u63 63) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u20 Z983 20),Z3618,(R (R Z7623 u83 83) u104 104),(R u20 Z983 20)⟩,⟨Z1937,(R Z4859 u76 76),Z1937,Z1937⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5593 u100 100),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z2825,(R (R Z6894 u70 70) u74 74),Z2825,Z2825⟩⟩,⟨⟨Z1098,Z3782,(R (R Z7787 u95 95) u104 104),Z1098⟩,⟨(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R Z4954 u91 91) u100 100),(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R (R Z2183 u98 98) u105 105) u122 122)⟩,⟨(R (R (R Z2607 u98 98) u113 113) u122 122),(R (R (R Z5679 u63 63) u100 100) u127 127),(R (R (R Z2607 u98 98) u113 113) u122 122),(R (R (R Z2607 u98 98) u113 113) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6983 u70 70) u88 88) u95 95),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨Z547,(R u126 Z3301 126),(R (R Z7141 u74 74) u95 95),Z547⟩,⟨(R u62 Z1510 62),Z3881,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2271,(R (R (R Z5234 u63 63) u93 93) u127 127),Z2271,Z2271⟩,⟨(R u20 Z2686 20),(R (R Z5767 u63 63) u127 127),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),Z3524,(R (R Z7458 u80 80) u95 95),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94)⟩,⟨Z1820,(R (R Z4739 u76 76) u100 100),Z1820,Z1820⟩,⟨(R u62 Z2368 62),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u62 Z2789 62),Z5848,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z3671,(R (R (R Z7700 u88 88) u95 95) u104 104),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u7 Z1987 7),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2502 u80 80) u104 104),(R (R Z5631 u63 63) u127 127),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6925 u70 70),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),Z3825,(R Z7794 u95 95),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R (R (R Z2239 u75 75) u105 105) u123 123),(R Z4979 u100 100),(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123)⟩,⟨(R (R (R Z2612 u82 82) u98 98) u122 122),(R Z5694 u100 100),(R (R (R Z2612 u82 82) u98 98) u122 122),(R (R (R Z2612 u82 82) u98 98) u122 122)⟩,⟨(R u57 Z3022 57),(R (R (R Z7044 u74 74) u75 75) u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z620,(R u126 Z3306 126),(R (R (R Z7218 u75 75) u83 83) u95 95),Z620⟩,⟨Z1554,(R (R (R Z4367 u63 63) u91 91) u127 127),Z1554,Z1554⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5248 u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R (R Z2715 u84 84) u100 100),Z5784,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨Z771,Z3589,(R (R (R Z7513 u82 82) u88 88) u95 95),Z771⟩,⟨Z1829,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z1829,Z1829⟩,⟨(R u126 Z2386 126),(R (R (R (R Z5531 u63 63) u93 93) u100 100) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z2806 126),(R (R Z6305 u80 80) u88 88),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R (R (R Z1070 u69 69) u81 81) u87 87) u93 93),Z3733,(R (R Z7769 u95 95) u98 98),(R (R (R (R Z1070 u69 69) u81 81) u87 87) u93 93)⟩,⟨Z2047,(R Z4922 u91 91),Z2047,Z2047⟩,⟨(R u57 Z2512 57),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z2904 u64 64),(R (R (R Z6938 u70 70) u80 80) u98 98),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u20 Z1195 20),Z3830,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2247,(R Z4992 u100 100),Z2247,Z2247⟩,⟨Z2666,(R (R (R Z5701 u63 63) u100 100) u127 127),Z2666,Z2666⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7063 u74 74) u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u62 (R u57 Z3131 57) 62),(R (R (R Z7077 u74 74) u80 80) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R (R (R Z1445 u76 76) u84 84) u91 91) 92),Z3864,(R u92 (R (R (R Z1445 u76 76) u84 84) u91 91) 92),(R u92 (R (R (R Z1445 u76 76) u84 84) u91 91) 92)⟩,⟨Z2255,(R (R (R Z5001 u63 63) u100 100) u127 127),Z2255,Z2255⟩,⟨Z2677,(R (R (R Z5707 u63 63) u100 100) u127 127),Z2677,Z2677⟩⟩,⟨⟨Z653,Z3380,(R Z7300 u80 80),Z653⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u95 95),(R (R Z4619 u63 63) u127 127),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u95 95),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u95 95)⟩,⟨(R u62 Z2356 62),(R (R Z5297 u63 63) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z2772,(R (R Z5822 u63 63) u127 127),Z2772,Z2772⟩⟩,⟨⟨(R u20 Z971 20),Z3615,(R (R Z7601 u83 83) u95 95),(R u20 Z971 20)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R Z4840 u76 76) u100 100),(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩,⟨(R u126 Z2394 126),(R Z5589 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z2815 126),(R (R (R Z6888 u70 70) u74 74) u83 83),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z1079,Z3776,(R (R Z7777 u95 95) u104 104),Z1079⟩,⟨Z2136,Z4931,Z2136,Z2136⟩,⟨Z2584,(R Z5667 u100 100),Z2584,Z2584⟩,⟨(R u57 Z2939 57),(R (R Z6955 u70 70) u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R u126 Z3202 126),(R (R (R Z7086 u74 74) u82 82) u95 95),(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1472 u25 25),Z3877,(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨Z2260,(R (R Z5041 u63 63) u127 127),Z2260,Z2260⟩,⟨(R u20 Z2682 20),Z5754,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z675,Z3456,(R (R (R Z7414 u80 80) u83 83) u95 95),Z675⟩,⟨Z1729,(R (R Z4727 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u62 Z2364 62),(R (R (R (R Z5453 u63 63) u91 91) u100 100) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z2783 62),(R (R Z5836 u63 63) u127 127),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z3619,(R (R Z7634 u88 88) u95 95),(R (R u20 Z992 20) u28 28)⟩,⟨Z1948,(R Z4861 u76 76),Z1948,Z1948⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z5594 u100 100),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z2826,(R (R Z6897 u70 70) u74 74),Z2826,Z2826⟩⟩,⟨⟨Z1102,Z3783,(R (R Z7789 u95 95) u104 104),Z1102⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z4965 u63 63) u91 91) u127 127),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨(R (R (R Z2608 u82 82) u113 113) u122 122),(R Z5682 u100 100),(R (R (R Z2608 u82 82) u113 113) u122 122),(R (R (R Z2608 u82 82) u113 113) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6988 u70 70) u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨Z553,(R u126 Z3302 126),(R (R Z7143 u74 74) u95 95),Z553⟩,⟨(R u62 Z1515 62),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2274,(R Z5235 u100 100),Z2274,Z2274⟩,⟨Z2694,Z5770,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z713 7),Z3528,(R (R Z7459 u80 80) u95 95),(R u7 Z713 7)⟩,⟨Z1821,(R Z4745 u76 76),Z1821,Z1821⟩,⟨(R u126 Z2377 126),(R (R Z5509 u93 93) u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u62 Z2790 62),(R (R Z5849 u63 63) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z1023,Z3696,(R (R Z7703 u88 88) u95 95),Z1023⟩,⟨Z2041,(R (R (R Z4882 u63 63) u76 76) u127 127),Z2041,Z2041⟩,⟨(R (R Z2505 u80 80) u104 104),Z5632,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z6927 u70 70) u104 104),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z1132 7),Z3827,(R Z7804 u98 98),(R u7 Z1132 7)⟩,⟨Z2243,Z4985,Z2243,Z2243⟩,⟨Z2645,(R Z5695 u100 100),Z2645,Z2645⟩,⟨(R u57 Z3033 57),(R (R Z7059 u74 74) u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),Z3335,(R (R Z7261 u75 75) u95 95),(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93)⟩,⟨Z1606,(R (R (R Z4419 u63 63) u93 93) u127 127),Z1606,Z1606⟩,⟨Z2320,(R Z5254 u100 100),Z2320,Z2320⟩,⟨(R (R Z2718 u84 84) u100 100),(R (R Z5785 u63 63) u127 127),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨Z774,Z3591,(R (R Z7518 u82 82) u88 88),Z774⟩,⟨Z1830,(R (R Z4826 u76 76) u100 100),Z1830,Z1830⟩,⟨(R u126 Z2388 126),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z2807 126),(R (R Z6307 u80 80) u88 88),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u93 93),Z3756,(R (R (R Z7771 u95 95) u98 98) u104 104),(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨(R Z2052 u8 8),(R Z4925 u100 100),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2576,(R Z5663 u100 100),Z2576,Z2576⟩,⟨(R (R Z2927 u88 88) u104 104),(R (R Z6939 u70 70) u80 80),(R (R Z2927 u88 88) u104 104),(R (R Z2927 u88 88) u104 104)⟩⟩,⟨⟨Z1197,Z3859,Z1197,Z1197⟩,⟨Z2249,(R Z4994 u100 100),Z2249,Z2249⟩,⟨Z2668,(R Z5702 u100 100),Z2668,Z2668⟩,⟨(R u92 Z3117 92),(R Z7064 u74 74),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9549 ok9549)
