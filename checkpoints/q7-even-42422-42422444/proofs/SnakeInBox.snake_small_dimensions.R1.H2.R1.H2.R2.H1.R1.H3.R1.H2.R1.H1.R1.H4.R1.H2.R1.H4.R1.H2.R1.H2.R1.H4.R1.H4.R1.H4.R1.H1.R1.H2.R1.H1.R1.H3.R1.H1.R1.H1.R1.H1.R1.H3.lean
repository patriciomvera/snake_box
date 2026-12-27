import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s15361 : Store4 := (node (node (node (node (node (lf 1204357) (lf 12148170899) (lf 131407277777095) (lf 8855355984270085161004)) (node (lf 14161240211) (lf 14161600707) (lf 2023651) (lf 112162668904506)) (node (lf 120409073885339) (lf 7583965261) (lf 3514795) (lf 123158993305676)) (node (lf 100617059360931) (lf 122060489244874) (lf 8043600157037493141532) (lf 100617059360931))) (node (node (lf 9740061028098951421956) (lf 4228309031) (lf 109412288176133265261609002) (lf 117659824472116)) (node (lf 117108257235077) (lf 6912925767) (lf 3080310) (lf 117661435084876)) (node (lf 88521223348365) (lf 6107619411) (lf 3408241) (lf 131955623329876)) (node (lf 102816082665643) (lf 123710025195735) (lf 8043735265026314502172) (lf 102816082665643))) (node (node (lf 112711552966797) (lf 450585) (lf 7315497005) (lf 8265123228703135580212)) (node (lf 118209782145171) (lf 129206509478091) (lf 3227927) (lf 125358687682646)) (node (lf 14966579351) (lf 14295916693) (lf 3441021) (lf 972859992011096072)) (node (lf 11812577450) (lf 15101321433) (lf 102265856147496) (lf 11812577450))) (node (node (lf 11879456909) (lf 4094124061) (lf 1657386792527724592) (lf 123157516910646)) (node (lf 119307280507017) (lf 14027432077) (lf 3391821) (lf 1867876)) (node (lf 1008894837687255184) (lf 9076770979996205891734) (lf 131951596797976) (lf 127556636950564)) (node (lf 16040583343) (lf 15504007363) (lf 98967589650476) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 12550824099) (lf 9076870068535266394310) (lf 116559775957036)) (node (lf 46731190542357) (lf 15369609411) (lf 1859763) (lf 126456320278586)) (node (lf 837756402579759250) (lf 123709085573325) (lf 3506533) (lf 8855491109851092566092)) (node (lf 1035927981531652258) (lf 6510321755) (lf 116558702215196) (lf 1035927981531652258))) (node (node (lf 83572548509828) (lf 105015642742935) (lf 130857656139946) (lf 126455917625396)) (node (lf 117110136283269) (lf 117661570228418) (lf 1007709) (lf 126457528238156)) (node (lf 87971467526284) (lf 14295916691) (lf 3391859) (lf 128657222615126)) (node (lf 129205167038635) (lf 123710025162911) (lf 116558702215196) (lf 129205167038635))) (node (node (lf 1216014783430770704) (lf 1405152774043533336) (lf 132507192090831) (lf 119858847760436)) (node (lf 963870386017198226) (lf 120410416439491) (lf 3277089) (lf 1753174)) (node (lf 10625756950164884619280) (lf 122610110882003) (lf 3383707) (lf 972865490374623252)) (node (lf 4228259887) (lf 15101272225) (lf 123156577386536) (lf 4228259887))) (node (node (lf 14026940553) (lf 1564735) (lf 132507191877809) (lf 131953610063926)) (node (lf 720660063086346376) (lf 14027448519) (lf 3375445) (lf 1917034)) (node (lf 15235113123) (lf 119311441764505) (lf 92369446043676) (lf 15571025956)) (node (lf 132503030849709) (lf 1876069) (lf 116559775957036) (lf 132503030849709)))) (node (node (node (lf 1409392645) (lf 4094074917) (lf 132506789404901) (lf 8634103141776224976940)) (node (lf 99516071190675) (lf 15369609349) (lf 974951) (lf 7822338323837052616762)) (node (lf 981886983952621714) (lf 1080987069898670284) (lf 3359083) (lf 8412697198885266473044)) (node (lf 128104984289447) (lf 6510321749) (lf 125354795368476) (lf 128104984289447))) (node (node (lf 9887652997286160605188) (lf 855784546461073558) (lf 7315742821) (lf 8855355988668131672116)) (node (lf 7822230220957683957892) (lf 5436399625) (lf 1711434935858593852) (lf 119860995244116)) (node (lf 10805829787) (lf 14698569923) (lf 3424633) (lf 126458870415456)) (node (lf 837765199746654370) (lf 1008928926708973726) (lf 125354795368476) (lf 837765199746654370))) (node (node (lf 1433759) (lf 105015911276699) (lf 131407411994799) (lf 128654940913716)) (node (lf 1677910025) (lf 1053955576194228418) (lf 3178809) (lf 131956025983066)) (node (lf 88521223381137) (lf 122609976631447) (lf 98966247473176) (lf 972868789043773462)) (node (lf 11879702695) (lf 6913040483) (lf 1376296) (lf 11879702695))) (node (node (lf 7674638256168252833928) (lf 105015844192414) (lf 1085498367650955440) (lf 8855355989767643299894)) (node (lf 972865490711117960) (lf 14966972619) (lf 3490133) (lf 8855392030659290234956)) (node (lf 55528894341157) (lf 1008925627905638552) (lf 7527046286976412385308) (lf 127557845778480)) (node (lf 132503030833297) (lf 195719848542244) (lf 125355869110316) (lf 132503030833297)))) (node (node (node (lf 10000375941) (lf 12148162708) (lf 131957033582820) (lf 100067638165556)) (node (lf 86321931657349) (lf 125358017364100) (lf 16577781975) (lf 126456320278586)) (node (lf 33537050976269) (lf 1080987069898653840) (lf 3506539) (lf 123159530176596)) (node (lf 127555161366694) (lf 6241820701) (lf 1277980) (lf 127555161366694))) (node (node (lf 112711552868493) (lf 1107989974220062870) (lf 7584194637) (lf 8634031088580233429044)) (node (lf 100615582834835) (lf 1663051) (lf 3514795) (lf 128657088397396)) (node (lf 10671579287) (lf 1531274456545771540) (lf 3187075) (lf 131956831289446)) (node (lf 1053944579064422562) (lf 53332689952801) (lf 94569274638376) (lf 1053944579064422562))) (node (node (lf 2214731789) (lf 104466155389082) (lf 1080995317645164718) (lf 112162400469046)) (node (lf 84122774184073) (lf 12249124504285802504266) (lf 3506491) (lf 1835104)) (node (lf 725166411895472272) (lf 135804116066455) (lf 100065759117336) (lf 127554086535200)) (node (lf 12819226795) (lf 15772459235) (lf 7527082324569524437036) (lf 12819226795))) (node (node (lf 12013707411) (lf 1663171) (lf 1007715) (lf 125356540198966)) (node (lf 102815008792731) (lf 16040845519) (lf 3490139) (lf 8265123241897275113548)) (node (lf 127004935774371) (lf 104576584825608357357961290) (lf 8486313007608072929308) (lf 127558248759390)) (node (lf 3959857203) (lf 61029808136231) (lf 1409068) (lf 3959857203))))) (node (node (node (node (lf 1335429) (lf 12550856883) (lf 131407277777063) (lf 112161729380396)) (node (lf 7748434236364146507923) (lf 15235342531) (lf 2023635) (lf 116560715481146)) (node (lf 120407194820755) (lf 62128917192781) (lf 3391845) (lf 8634112166567665778764)) (node (lf 127005875298467) (lf 122060489244826) (lf 102265050841116) (lf 127005875298467))) (node (node (lf 92918464454789) (lf 4228309015) (lf 109412288176133265261412394) (lf 119858847760436)) (node (lf 117110136316053) (lf 118211393151171) (lf 1007723) (lf 119860458373196)) (node (lf 87971467575444) (lf 14430150867) (lf 3457393) (lf 119861129461846)) (node (lf 129204361732267) (lf 123710025195727) (lf 8265096193911231774748) (lf 129204361732267))) (node (node (lf 774704907479523460) (lf 434217) (lf 1957999) (lf 8412697181293080428596)) (node (lf 118209782210711) (lf 120410282221763) (lf 3522845) (lf 126458199326806)) (node (lf 14966841503) (lf 14564368533) (lf 3473789) (lf 972865489569316872)) (node (lf 96768634470540) (lf 123710025179297) (lf 112161460944936) (lf 96768634470540))) (node (node (lf 14026940557) (lf 4094074925) (lf 16175194345) (lf 125356540198966)) (node (lf 88520954912905) (lf 114362968260748) (lf 3440973) (lf 128658296356966)) (node (lf 2617548835) (lf 9076798002144061472918) (lf 1245208) (lf 118761215098916)) (node (lf 1450033) (lf 15504007331) (lf 100067101294636) (lf 1450033)))) (node (node (node (lf 1597603) (lf 12550824083) (lf 9076870068535266394278) (lf 8634040091381441675308)) (node (lf 46732801155093) (lf 15369674947) (lf 1728691) (lf 128655343566906)) (node (lf 981871590655615122) (lf 132505178595533) (lf 3539301) (lf 128656551526476)) (node (lf 1384489) (lf 6241869909) (lf 117658213859356) (lf 1384489))) (node (node (lf 92368641532036) (lf 135802505322663) (lf 130857655943338) (lf 128654940913716)) (node (lf 6641530511650192507012) (lf 126457663250626) (lf 893021) (lf 131955086458956)) (node (lf 1302559) (lf 14698602707) (lf 3252619) (lf 131955757547606)) (node (lf 102816082649251) (lf 122610245099727) (lf 8265123215508996046876) (lf 102816082649251))) (node (node (lf 1302673) (lf 94905178124558541550665770) (lf 132507192090799) (lf 8486511179185817124916)) (node (lf 1253401) (lf 129207314800843) (lf 3162407) (lf 123159932829786)) (node (lf 88521357631641) (lf 119311441748119) (lf 85772107743256) (lf 972891878654083092)) (node (lf 7449485359) (lf 15101206689) (lf 125355600674856) (lf 7449485359))) (node (node (lf 11879587985) (lf 105015911309487) (lf 16175145169) (lf 1490998)) (node (lf 972865490711134356) (lf 14966989007) (lf 3391829) (lf 1966192)) (node (lf 1017911383730471075) (lf 123709622509721) (lf 7822176177757792567324) (lf 127558247759908)) (node (lf 132503030849705) (lf 59930162520101) (lf 117659287601196) (lf 132503030849705)))) (node (node (node (lf 9463472261) (lf 4094074901) (lf 128108608659625) (lf 8855464070661142249516)) (node (lf 117108257235091) (lf 15369674885) (lf 974935) (lf 7896125300132025040954)) (node (lf 18143888187405) (lf 1008921229322190992) (lf 3391851) (lf 8855419056655101018196)) (node (lf 128104447402121) (lf 6510321741) (lf 126454307012636) (lf 128104447402121))) (node (node (lf 112709673787525) (lf 1107989974220161190) (lf 7315742797) (lf 112162266251316)) (node (lf 7822230220957885309060) (lf 22012362822) (lf 1974497) (lf 123159530176596)) (node (lf 10805829783) (lf 14698569875) (lf 3449251) (lf 8855491123045232099428)) (node (lf 1053937981860438178) (lf 1008928926708908190) (lf 126454307012636) (lf 1053937981860438178))) (node (node (lf 1695903) (lf 105015911211163) (lf 1080995317913796814) (lf 131953475846196)) (node (lf 1677893641) (lf 1053962173398221003) (lf 3359035) (lf 1785946)) (node (lf 123705863938201) (lf 118211661586583) (lf 8855247886883911794712) (lf 972881983183503382)) (node (lf 12819243183) (lf 7181475939) (lf 8265096200508301541416) (lf 12819243183))) (node (node (lf 1204243) (lf 105015844126878) (lf 1007735) (lf 8043735279319965663286)) (node (lf 1269787) (lf 16040714443) (lf 3490135) (lf 116561923440716)) (node (lf 1368103) (lf 119311374647448) (lf 7895981168451274506268) (lf 127557845958726)) (node (lf 132503030800529) (lf 195720318328868) (lf 126455380754476) (lf 132503030800529)))) (node (node (node (lf 1155205) (lf 12148162708) (lf 128108541542568) (lf 102266661453876)) (node (lf 99516339658901) (lf 125358554235012) (lf 16577781943) (lf 128655343566906)) (node (lf 85837127663780156267462668) (lf 1728595) (lf 3539307) (lf 125358553464916)) (node (lf 127554691580040) (lf 6241755165) (lf 7822338307344378200092) (lf 127554691580040))) (node (node (lf 95118293049477) (lf 9076653868811560468630) (lf 7584194605) (lf 8855392017465150701620)) (node (lf 118207768879251) (lf 58829979623499) (lf 3178761) (lf 131955623329876)) (node (lf 12819095707) (lf 186922681647124) (lf 3375485) (lf 131957099724906)) (node (lf 1417261) (lf 1585320401457348688) (lf 98967321215016) (lf 1417261))) (node (node (lf 3288604689) (lf 102816283967642) (lf 1076488969238724782) (lf 116560447045686)) (node (lf 119307280507029) (lf 12249124504285601153036) (lf 3547567) (lf 126459138850916)) (node (lf 1008894837821505688) (lf 9076798002144061571270) (lf 112160387203096) (lf 127557845647392)) (node (lf 16040452267) (lf 15369789635) (lf 7896017206044386557996) (lf 16040452267))) (node (node (lf 14161191059) (lf 1728707) (lf 1007699) (lf 126456051843126)) (node (lf 120407194837147) (lf 8781650092566125297862) (lf 3408225) (lf 8855419052257054507084)) (node (lf 100617059377319) (lf 104576584816600607743361050) (lf 8855247889082935050268) (lf 130857454731374)) (node (lf 12282405043) (lf 13208400242012121219142) (lf 7822338316140471222316) (lf 12282405043))))) (node (node (node (node (lf 1597573) (lf 12282388643) (lf 128108608413863) (lf 8634031084182186917932)) (node (lf 1220629) (lf 14161633475) (lf 2023603) (lf 117660227125306)) (node (lf 120409073901723) (lf 7584096337) (lf 3424613) (lf 8855473095452583051340)) (node (lf 127005875364007) (lf 122060489179290) (lf 7822257242551085383708) (lf 127005875364007))) (node (node (lf 92919001325701) (lf 3691307031) (lf 109412288167125515646877738) (lf 123157382692916)) (node (lf 99516339626117) (lf 127007486173379) (lf 1007707) (lf 123158993305676)) (node (lf 87971467575436) (lf 14698586323) (lf 3482023) (lf 123159664394326)) (node (lf 102815948431523) (lf 123710025195679) (lf 8412670146501176623132) (lf 102815948431523))) (node (node (lf 918820095555379332) (lf 434201) (lf 62129856929895) (lf 8486484157588052852788)) (node (lf 819742003801809042) (lf 129206375243971) (lf 3178785) (lf 128657222615126)) (node (lf 1318945) (lf 118761551708308) (lf 3506557) (lf 127557845450760)) (node (lf 11611226252) (lf 15101321377) (lf 116559507521576) (lf 11611226252))) (node (node (lf 10805715081) (lf 4094074909) (lf 16175194321) (lf 126456051843126)) (node (lf 119307280490633) (lf 7449747535) (lf 3457357) (lf 1884262)) (node (lf 11476983971) (lf 9076798001593970114710) (lf 8855392002071987912728) (lf 127557308121124)) (node (lf 11215841098488869093392) (lf 15772442819) (lf 102266124582956) (lf 11215841098488869093392)))) (node (node (node (lf 106663500726404) (lf 3557187621) (lf 9076843046387410583718) (lf 8855401020266358947884)) (node (lf 46732801187861) (lf 15369674957) (lf 135255098540210) (lf 131953878499386)) (node (lf 981886983952629915) (lf 123709085556881) (lf 3359079) (lf 117661971955796)) (node (lf 2751782949) (lf 6241869901) (lf 119857237147676) (lf 2751782949))) (node (node (lf 1155085) (lf 135802505322647) (lf 129207784521898) (lf 131953475846196)) (node (lf 7822122132367603810436) (lf 126458200121538) (lf 892989) (lf 1671244)) (node (lf 2214846487) (lf 14430134467) (lf 3375481) (lf 123159932829786)) (node (lf 129205167055019) (lf 122610245099679) (lf 8412697168098940895260) (lf 129205167055019))) (node (node (lf 1433745) (lf 94905178115550791936065562) (lf 132507192058031) (lf 125356405981236)) (node (lf 1677910037) (lf 129207314768067) (lf 3522861) (lf 125358956118106)) (node (lf 123705863954589) (lf 135804653084887) (lf 8855139800492854706200) (lf 999917874464931860)) (node (lf 7449468967) (lf 1013431976446263456) (lf 126455112319016) (lf 7449468967))) (node (node (lf 14027071633) (lf 105015911309471) (lf 16175145137) (lf 7822338321638029361206)) (node (lf 972861642219094152) (lf 16040730831) (lf 3424597) (lf 8265096220299510841420)) (node (lf 55528357437477) (lf 123709622493337) (lf 8264898035527627112476) (lf 972881984257245222)) (node (lf 97318390276241) (lf 195720318328930) (lf 119858310889516) (lf 97318390276241)))) (node (node (node (lf 10000343173) (lf 3557072917) (lf 132506789404841) (lf 8855491092258906521644)) (node (lf 117108525670547) (lf 125358554316994) (lf 974903) (lf 116560715481146)) (node (lf 33537319477269) (lf 1080978823360118928) (lf 3441003) (lf 119860995244116)) (node (lf 128104984289417) (lf 6510321693) (lf 128653330300956) (lf 128104984289417))) (node (node (lf 95118293082253) (lf 1107989974220161174) (lf 7315742765) (lf 8412670159695316156468)) (node (lf 10256632915856673923090) (lf 22012280840) (lf 1966304) (lf 125358553464916)) (node (lf 12819112095) (lf 8043744303020015894674) (lf 3473785) (lf 8855491124144743727206)) (node (lf 1053944579064430763) (lf 1008928926440472734) (lf 128653330300956) (lf 1053944579064430763))) (node (node (lf 1695919) (lf 104466155454634) (lf 1080995317913796782) (lf 102266795671606)) (node (lf 2214797321) (lf 1053962173263995074) (lf 3391803) (lf 126458870415456)) (node (lf 123705863938193) (lf 122609976533143) (lf 98966247473176) (lf 127557845565462)) (node (lf 16040468655) (lf 7181492323) (lf 116559507521576) (lf 16040468655))) (node (node (lf 10134659219) (lf 105015575691422) (lf 974947) (lf 8634031089679745056822)) (node (lf 50031738724379) (lf 14966972615) (lf 3359067) (lf 8855401037858544992332)) (node (lf 10846928735012546469922) (lf 123159866687640) (lf 8486276978811053899804) (lf 972891882277961802)) (node (lf 1080961229026328720) (lf 15638241507) (lf 128654404042796) (lf 1080961229026328720)))) (node (node (node (lf 1220741) (lf 1482900) (lf 131957033582760) (lf 112162266251316)) (node (lf 117108525703317) (lf 125358554316932) (lf 16577650871) (lf 131953878499386)) (node (lf 88521223397517) (lf 5839167571) (lf 3285391) (lf 126458065109076)) (node (lf 127555161366664) (lf 1826911) (lf 8265060165114212745244) (lf 127555161366664))) (node (node (lf 112710479093893) (lf 450613) (lf 7315693645) (lf 116560312827956)) (node (lf 100615985504407) (lf 113813212455107) (lf 3260685) (lf 1736788)) (node (lf 14966579355) (lf 186923151433748) (lf 3391869) (lf 15571026043)) (node (lf 90673421238057828838834188) (lf 1585320401457348640) (lf 8043591156435308150824) (lf 90673421238057828838834188))) (node (node (lf 9731940489) (lf 4094124085) (lf 1657386792662171728) (lf 117659958689846)) (node (lf 88520954929289) (lf 12249124504285802504204) (lf 3408201) (lf 128658162139236)) (node (lf 1008894837821505680) (lf 8191327264458147414166) (lf 116558433779736) (lf 127555160375332)) (node (lf 12819226791) (lf 15369789603) (lf 8043591158634331406380) (lf 12819226791))) (node (node (lf 10403111059) (lf 1859779) (lf 811091) (lf 128655075131446)) (node (lf 102814874558611) (lf 1712209) (lf 3440993) (lf 119860458373196)) (node (lf 127005338443943) (lf 122610245001371) (lf 100066027552796) (lf 127005338443943)) (node (lf 12550840499) (lf 13208400242012121219110) (lf 7896125292435443646508) (lf 12550840499))))) (node (node (node (node (lf 1335443) (lf 12282388627) (lf 127008828350631) (lf 8855392013067104190508)) (node (lf 29139004497941) (lf 14295867587) (lf 1859795) (lf 125356808634426)) (node (lf 120409073868947) (lf 6510223377) (lf 3457381) (lf 126457528238156)) (node (lf 1035923583082487970) (lf 120410617757850) (lf 112160655638556) (lf 1035923583082487970))) (node (node (lf 92919001391241) (lf 105015642841255) (lf 130857656139978) (lf 125356405981236)) (node (lf 117110136348821) (lf 127008023044291) (lf 1007675) (lf 125358016593996)) (node (lf 86321998758028) (lf 14295916739) (lf 3359091) (lf 126458199326806)) (node (lf 129204227498147) (lf 123710025162959) (lf 8855392004271011168284) (lf 129204227498147))) (node (node (lf 918828891648401540) (lf 335897) (lf 132507192090855) (lf 8855419039062914973748)) (node (lf 963857191877664914) (lf 129207314784459) (lf 3244321) (lf 131955757547606)) (node (lf 10625473221738958618640) (lf 12618104422856248672326) (lf 3539325) (lf 5903633724897170210836)) (node (lf 11812577420) (lf 15101272273) (lf 117659019165736) (lf 11812577420))) (node (node (lf 11879456905) (lf 4094009373) (lf 16175194289) (lf 128655075131446)) (node (lf 119307817394313) (lf 7449862223) (lf 3490125) (lf 131957099724906)) (node (lf 12013887651) (lf 123709622509781) (lf 126454038577176) (lf 122060286967844)) (node (lf 97318524526761) (lf 15772442787) (lf 112161729380396) (lf 97318524526761)))) (node (node (node (lf 2483101701) (lf 3557187605) (lf 9076870067985174806694) (lf 8486511174787770613804)) (node (lf 86321931657363) (lf 14295867525) (lf 2023543) (lf 1523770)) (node (lf 981886983818403986) (lf 132505178579089) (lf 3457383) (lf 8265123246295321624660)) (node (lf 22542605918217) (lf 6241869853) (lf 123155772080156) (lf 22542605918217))) (node (node (lf 42334217805837) (lf 135801968320663) (lf 7584194667) (lf 1474612)) (node (lf 7822230218758660702340) (lf 126458200178887) (lf 761917) (lf 117661971955796)) (node (lf 6375612447) (lf 14430134419) (lf 3408249) (lf 128657491050586)) (node (lf 129205167022243) (lf 1008928926708973774) (lf 8486529180390187106332) (lf 129205167022243))) (node (node (lf 1695889) (lf 105015911276715) (lf 131407411994831) (lf 126455917625396)) (node (lf 2214797335) (lf 981897982156300482) (lf 3260721) (lf 128657491050586)) (node (lf 123705863954585) (lf 135804250415303) (lf 92369177608216) (lf 972865490508840982)) (node (lf 11879702699) (lf 1859683) (lf 128654135607336) (lf 11879702699))) (node (node (lf 14027202705) (lf 105015844192430) (lf 16174948529) (lf 8043699250522946633782)) (node (lf 972865490711134344) (lf 13893198023) (lf 3473749) (lf 8486457149184428113996)) (node (lf 55528894308389) (lf 123159866687700) (lf 94568469331996) (lf 127557845696550)) (node (lf 132503030833321) (lf 1603340847750594596) (lf 123156845821996) (lf 132503030833321)))) (node (node (node (lf 1122437) (lf 1482930) (lf 132506789388457) (lf 128654404042796)) (node (lf 117110136283283) (lf 116561924341892) (lf 7986798679) (lf 119859250413626)) (node (lf 33537319477261) (lf 1080987069898670224) (lf 3457387) (lf 8486511196778003169364)) (node (lf 96768366002312) (lf 6241820749) (lf 131951865233436) (lf 96768366002312))) (node (node (lf 112710479126669) (lf 1107986125593821334) (lf 7584194661) (lf 8486457135990288580660)) (node (lf 87421443301523) (lf 22012362760) (lf 3482023) (lf 126458065109076)) (node (lf 14966595743) (lf 186923151433810) (lf 3506553) (lf 128658296356966)) (node (lf 1053944578930204834) (lf 1004422578034032798) (lf 131951865233436) (lf 1053944578930204834))) (node (node (lf 113261375897744) (lf 104466155454618) (lf 1080995317913600174) (lf 102266795671606)) (node (lf 88520954929301) (lf 1053962173398212802) (lf 3440955) (lf 131956428636256)) (node (lf 123705863905425) (lf 135804653068439) (lf 100065759117336) (lf 118757993512992)) (node (lf 11745452199) (lf 15504023779) (lf 98967589650476) (lf 11745452199))) (node (node (lf 10403094675) (lf 1630403) (lf 974931) (lf 8855392018564662329398)) (node (lf 87421711769747) (lf 16040714439) (lf 3391835) (lf 117661435084876)) (node (lf 100616656707747) (lf 123159866671256) (lf 98966515908636) (lf 127557846040656)) (node (lf 1466419) (lf 15571132642) (lf 131952938975276) (lf 1466419)))) (node (node (node (lf 1122313) (lf 1499191) (lf 109412288176133265261609034) (lf 116560312827956)) (node (lf 99516071190661) (lf 1630279) (lf 135805122822326) (lf 116561923440716)) (node (lf 86322065875085) (lf 6107603027) (lf 3375473) (lf 128657088397396)) (node (lf 1400875) (lf 53332690034775) (lf 8412634117704157593628) (lf 1400875))) (node (node (lf 112711552835717) (lf 450601) (lf 7315693613) (lf 8043744285419708792884)) (node (lf 118209782161559) (lf 120410416455883) (lf 3162383) (lf 123159664394326)) (node (lf 12819095703) (lf 14564368595) (lf 3416479) (lf 972858892499451912)) (node (lf 96768634470540) (lf 1585320401323032608) (lf 100066832859176) (lf 96768634470540))) (node (node (lf 10805715085) (lf 4094124077) (lf 1657386792662171696) (lf 119858981978166)) (node (lf 119307817394327) (lf 13758980237) (lf 3457353) (lf 131956697071716)) (node (lf 1008894837821472912) (lf 9076798002144061571222) (lf 123155503644696) (lf 127556100014116)) (node (lf 16040452263) (lf 15772475619) (lf 8855247897879028072492) (lf 16040452263))) (node (node (lf 12013756563) (lf 13624729795) (lf 13651140118577370775602) (lf 131953610063926)) (node (lf 120407060603027) (lf 6510223437) (lf 3490145) (lf 8486511192379956658252)) (node (lf 127005875314855) (lf 120410684874907) (lf 7527091322972686172188) (lf 127005875314855)) (node (lf 12148170915) (lf 13208400238163494748198) (lf 8633995055385167888428) (lf 12148170915))))))
set_option maxRecDepth 524288 in
private def p15361 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9842c440d384c2162a066c0d30e82033439f440780de01ac1e642af880e127424d82ae880f0bd4246828105520aac2038354831f1d140c7877286ab12741aa82368fab01743ea487d864a0e0a43dc13d103121e6246823910ef0f8c00644fd82ca13f21bec2f106fa0eca22ac3e5058a109a229c45300aa115243ac1a9038121ce00d804290e30e2c437c31f066d0166297838b063e21ba018c059006121be2758336897312e425042b189720cda0c7c2b10eed003e0e6818f001d0ec624e83b090db11fc296486b87a610c41f7486987ae0fda433c48709020d82432c3d107d9218e1638426908705c421f83f28e8f10fc42140d381aa034c068874690c30404091485f890e122c0b5485d85be0b3e13c82ce81af035c063485b803a0a6242cc52f0a060fb242bc32310ab12742464853887a0fb2428c3270531213e1e983ec909b02fc24e884b86560e0440a8364904f04d441348498a82139416e4847893a0d6a422c201012e086a20fc44507aa107a0e1c0410385210e0b683f290530c0422e43bd90520ef2420c4f1066d20fe051821c8987122410b44b186ce1ff208dc4b10986046a41ec517084120ee1eb848c8fdb1fb42934839901a0cda41bc4a10a5e140c270847907dd20d60eb8165030d20ce00d8046876302fc191835f06c20bd41d8483182ce05a4246482f891a05a412d43c387860ed23bdc09f04391dbe035813500ad0fe63bd876f07f21dca416c32b0fe11ede1b383230f6d20ae1e983ee905313fc2a1482783b2015a412c07f0221208e1f0849b09190abe17a82ae902b0bbc40a482184a61e9a3a8c0410251088e1118750903f0f441f7481d863a0ce240dc32b0705206603b8108902f076413a481584fe0aaa14ec041038d0a5614a80050539204e03180469023006c16f880f84f20a5a406c4f10a85202e19283448a2313ac28183ed08fa0cda211c53b0a22108a404c0bf100f12741b24805893a08d2401c4ed067920062a0851708491ffe24383f68ffb0c8c1a247fb858e0e1a3fcc49d017e08d23fbc3d9084d1fd616383808fe7127405f836906bd1fc608083828fdf0f7400647ed89da0ce23f5c1d904e51f761ee83db001914a60f4852882ab0e2c3ee414d82aa053402b47e9814e086a265c3d907ed093629d81f90996093229cc53909411f9e0fc824c8fcb029c10e47e3884a12843f0c5310a291f7e1e984248fbb0c7c1bd47db803601123ecc27905ad1f5e1ef84268fab004c02243ab87560cac1c047d3827201f408447d186560e841c040818212043404083808f8b0f9c3e2428383a607d2140c283050212323e7c239052d12ee17482aa801f058c00784bb02e91f3617b82aa8f9707ec10b414182820312189c05506250f2e03583cb0625151609b815c897b09cc0a3c2750406096a018c031097a13240a340b382861512056c0ad016601e410b479580ce00a2224c44900ad152611c829a8a8f0be429e454583c21e5229fc00b053114f60f084588a670bdc1d8452580ba00aa28ec277053508e613e827b091901b60368312846308c424282388a0b005401444238946108a212c4a3084910862518420883f128c20f424b894e092a1bdc4a506f50936253824c8a0314cc28244e18a7e14f226dc53f09c1133626d84cc8987136c26144ff8a0213fa27cc50109f113ce28084f289e3140427844e78a02139a28bc5250a2d143e292850e89cb149427244df8a4a137a283c5250a0d11fe2a4847e8a231524288450d8a921432264c51d099112c62a384b08a871514258453d8a7a12c229dc53b096115062a184b08a4f1504258447f8a4e11fa3ccc27f0f311f26009805d00511f1e09980d70f811f161f2800c8f87054c25a40dd81ba0194014478d8172020a2d7c1db08b5048609081488af3073c02b452983e2015a010c53f0a5211fa007c18f001e00822bac1d304e513560988128898f14fc26a41218242131a29cc4b10a5e14fc29e44b9897213c227bc53f09ed14c6299853089d714fc275452b82fe08ca00cc05f0031134e17680568997152426944c588fe12c43c68526898315d42bc81710b5d038e00a80e2824314ac26040198242006225dc4bb099512de29c84ca8093016c0a38049096e13123e0c075018912ee29c84ba8a2714fc289452383b206d225fc07d022112de29c84be803300640214271896e148a137c27100a209ba18cc305063112e625c85368f7f02fc11b47bd892212823ddc09b0f7307ec10c47b38f660ef23dbc0a706891ed60fe82188f6713ac29f84fa8f63054404e81228f5f0c8c1b487ad813a0d12276c53309d91eae27c850109b113d62a484f48f53095c12c820903651e9e0ec81b089fb075c0d9431989420eec298853309f90c46188804f06311e9618e83368f47000400482968f430bbc13f82d68f3f01d405540e380ca038c014479d83fa085a3cdc4b10a0a14cc2a0479985de0aa23cbc2f105ad1e5617c80568f2701ec19a47918902121c1af416180ca039c014415b82c2012c0ad436380d607d21aec36309060d721d8c27705550ebe1d88053075d1e3e1a8834901d51e362a4853a8f17076c0da478982ca06c23c3c52f0a0714fc28147858916120c0bf82368f0700f40aa801d02511e06040810a8eff0c9c194800c8efb05940eb818886f30e24252839f06420de2159c2a10565) (q (ReplayFast.packedGroup 6 0x194416b8111024e04943e186568ceb128c3f6465f84ba1a3232bc0af038e000c0e781b885af001c00481b900aa0b5a328c05100a619d2326c13b04e516de03581550dd218bc2db8783082e175612185d08b6f067c15c88a70af30974347455d8f7a193a0aac07700d6055435e437f848a15721bdc23d0cb50556374837f034a067c0aa837b0af216d612285628ac309142b041558572055436945b1847a197a2c2c2430ba915e60a987510132023c29dc27900190dee0d2804106f513e6196800c82ab055445384ad084a0f4c370442388621f7a1bfc19f06fe12b432886490c7a010415c831f02aa109423a84230941055618f80410572145428c84ed09f2055227ac14b00ad13660a880ae86ff06940cf82b90c9a227c1bf8584884714bc27584f702ab0ce40aa808501e6049a1bfc04109660dee144829105ae0034027805301fa049c092808f02bd03d615887bc80ef01dc07a8169914a22ba07ac06b00ee13d40b287a1033e0ae431781690a76128c1bf80f50af216da07ac4a309b210bc1bd8423100203d422283cf0d32103c24d823d0cad136634e80f50fce136427c81550e41165624c835a86ff067c15c86b10b1a128c046837f0da114ee03b862f0a7616d40cf82b90d3603d43f384d909f2055438f453b80d61b3a0b4c19f057205a42ca874d0e3605a42ca82b9033e1d3436685b10572067c3a6853b0d0d165638f86cf033e165415c868b0a7703d40aa87ab0fcd13d617981db0ce90dee29d880109ea0dea0b4c739037205a445b47838d0606e439cc0550fb11a0e0b483f68c9b067c15c864c8ceb06e400582d680ef01dc329c8b10c5d18d61b5835a80ef01dc0cf82b90dd61ba425185788b0b19443298579885e1384400852f08ea12822afc2f308ad152e27682130671135e3a6859086ff10bc293880109da11f419c424d87aa20020ebc26d046901de035807703ad0416197848c80ef0af41858053009e12cc12681ef03421e840cf82b902ba0414000862f07860dfc015846d07ee121c240800100ee09d4203836f031d0f0e0f788b8820b07bc0d2819f0572003414883c280ef082c12b807700fa0d940824407865e030440343c38c5e1ba41bfc8bb04ca229a126c2df038d075e03587d8820b03a41ba80cd0aba152c0eb855e81b718e431a406b857e0414020824d078601ac07980ff06fe03ec317858502ca01040cf82b90e72071c0e785790372053420380030ea202bc042883101b609cc247823109ae19d425688b30d0519d633a874b89720cf239cc1650082067c0e381cf0af2053413984070f061d44057808501b608c434584d784ba1f9c26b86748b0b093425a44d79006135a035c127024a0e0c19981c7039e01ac0dc85790006052c057452984ba1f9a1e1c041057e040409283830916095c1e181c6849b010415f852903f201040938125070601ec259824d000622fc04c81b900a2057a126c0af02960932294c0fb049b14a40e341f9808204040928383091623044138256820b04141c1881b0906121c12681f90e7218f42c2871f057e228c0b282c3033e0ae4154840f0e4210bc21184450e391ce60cf82b90e7e1c7c45b874a89d30a841fd41f9820a09340b28383090e120c18d881b057e0b0c0cf82b90dd218bc46188a30552103c45288c50f4a128c27484f10a8610bc34e873903f20f5424b847e918b1cac393842f088a108a461c8b7114a067c15c88a6916f0b7c45b48ad8552103a455c537094109361c18333049a06940cf88b105860ae4006829111551f8e11b8274849b0e0c0d283331036067c161824c8c9b1934328424d85720934256862b001a0a44313862107a6124c3f1424d857218ac3a6800d0522189a082c19f01e6041425988ad0c5e229437486eb085e093434748ad8c5e22c4161819f057222b445548c1807222fa456c1a5020e22b245fc1f1038d22f6132858e820b0b7c082480189462002326c74d0c9922ee12185689173090c2e748b184ca166233bc2650b290416082837f058619dc4588481096a22de0e3846d07ed22ce45988b58a5e1282459c4eb0a260cdc23e8424916320c40dc81cf038d19de33b829a915f186c13085768c73187c13285888c6b18d43a68638820b0afc08248ad85220032082c105038e07c425a48ab8dd2229e3a686e083af02343a4416582ca075c0dc4677800600040dc8051021119d633b88a7047a19d203bc077016104160d0810500ad229e21788a68cef08f433b48a98d721d2e251874b0d69161612e82650b09229e12686948e9b128c3a5c431114d1d263a4874b07721d32453c3d310010936253824c914b0974132858282370994046811a8ccf08f433348a383b6115a450c62b0862189a211c4a30845227e2518650913b04c40ae43b186d20ec2440c43711011dbe218884e8787074c3b74137826e0f0a1bec13d06f9035e09980d6883f10bc20f489b87222072292c0130a491e260eb8788911b223444b8046913309e416842d385a60b4400582850fe206da44bc003000a22560d9805505a10dee23e837a912704041c248918202223e1c1848b04b52236026804f0366002c168488b85f2076c02b488986060eea443c17103792216080887c9107080c119488182de0fba43fc16d087e207a3a2c43707d90636244840c82eb122c11b416382c606340ba473f8d06) (ReplayFast.packedGroup 6 0x7f43f4470f8e1e095c39bc13502451cce10582568e5f082c006872981fa06ca105c2090416003232ec4950926197203bc07706c91c3e091812700be057a367c4a509461b3a272c4e5064a2214080838705e20a3444c467d84120f7424644e589ca0a342a1c5430c0710cc21a86028a87185c220870a89cb1b642a1828d0dfa180435686d30946150427282bb05fe0b62300c2630bf1150e399872f0c2e0e2413185270a8614c427f828d0e160bfc1c487bd07761cdc1cf84a107ae1ca4387867c8bff17fc2198435085e18023f6c49b02fe0f5c209840a8a57126c2954661847a19823f3c40d08160bde17b82a88f5301440a187a88e6712943974709810a051409144e3894a138a30ac6e7087617d206bc89105ae035a2ffc5ff0e12110430a45ff887210ec2ff46118e6610ec21b86108cfb125433e47338e6610fc30a47e3818a0d923efc18104d608c23d5c2630be51e8624d83e309191e0e13a87a88df3121c24186f88367096c12b81d903651bf63c1838907261bf22abc23d048a155a16ac27905a91e6e04e85b48f071c041c6872c8e730bfc1dd471b8f0e12822c7c58d0712163a387c20310ad1be60c1840e8dbb122412a46cb871e0e5436546a587ba0fda347c5270a621ef4372465789221c1a324c4d90bf11906405827910b516ae12086188b47168c352839b0b1d168e1c983950b0d168624d88788a971c541c686f28a1314241c4838f0b45142638783950b4101ae03586bc898b07bc0e342db908214220b7c17102de16e2142c2850aed083e132868e828f0e640a3406b80d61ba20a3c38b072216aa035c4b300d5036e1c583970df901ae06d814700d6135c31782db09461b4c18f854b0bf21b9413183d50922150c26284f1041e0ce22a5c4350bf101ae0a3806b0c81138e18f883880d7036c16d86d900d6192418f84a305721ab4219883905fe152c27182d88c93036c369464181b60b6c324831f09ae03d607a864e8bc701040e244e782fe1b720a3c14701b60b6c31785f90dc2136613184e688470e2c1c8864087f70e2c1cb83910df1051e06d814700d60b6e1c583910e59051e15c86d90dc20e4436986ad063e10c419b84ef09ca145c16d8423005a067c0e2410b8216051c12c42df847a178a169c5350a1e0fea08dc3f705221fba06dc6bd02360b4c16b80db0b310b5e16b82bf020222441c1848b04ae0b7c148812509b2209a06dc4b301b5146e24d823681b7036c16983990c5e099404686e90bf21b6425184350a8608f4278866b1136080c364851b0cad1a7619588468caf0cac423849d1076205228dc37706de0cac426849d10751456028815885a71ba4259862f05a6046c16b82bf01b60ae43708657020222441c1819f0636122c21182570a2a076427681b3000613644138125024600b4042851b095e0ce228dc4230a361334218874d0722221c2f746578dc2195c347c2630add195e2b781710cae18ce1c8858e89b300dc09284d9024d0b4e16986e88bc3127405f835e85a718bc251826507321b840fcc4310a4e14043b7411b823607e416988910d390b4e448868e82371af40fc88910b321ba40fc80db05a6128c2fc84350d5a223c017811a89cf05c432b42d381b60b4c25185e104ce150c27382b90c6600bc16d42d3886a10cc2ec428584ce175a06bc285112e223427e82d3020220b4092805500a60b240068383024e1ea40b3848301ae1f8a376c2630bd11b7624d88828d9b054c057468b879e12320fcc0db03f10a160038009112907e644b880e81b7036c0fc888f020212cc142859d8dba1aca142c39107321a2a0fcc285057e036c0fc859d0d9a1b761ca85888d9b167425987188b3b036c1cc8391050a0afc0fc868a8b371674366859b0726168a366c39507361bb22cec39707220e642ce4285850a036c353c68f0d3b1a7c1cd85888d1f0e5c1cc858686f70dec30f40db81b61af2345c4b30b1d036e25980da8ca310c435340db8ca2036c31285cf0b93090c2e4465181b619442e78675917218aa328c0db00d60a142e78651117615da328c0db00d60bbc25185cf0c5e023413285190866150c1218245047a13c42df854f11360ce42e3831b1011173e0f781c0823703cc08d459f886610c42cf442589261b221e1c23d0cd5093630c823f0b75036e03580db0786067c14284d70d7218e415c86f3049a1ada1e1c06b01b6109431583c3050a090c2e784170b8706743ea81c6884b036c035862f033e0a1415c84d70d5a10cc2e1859308660f5432884248b870994046880108fa19d228cc2430b85135e1eb841107ed0b5e19981070705036e0cf806b050a0ae434780db033e01ac14282b909ae12b416b82650b22161c21185150a321404273886b05b605bc01681c703de15a226bc19f05721a2c06d819f00d60a1415c86a70dba128c21988010a8611f42788339011a135a347c63911510936219824c8d171d343744119901a0cf206dc2b900d60a140cf80db0c3a189c2bb862b1142108c3a685150a3213b4273833d02320b6a33bc20310450bbe13f82ef05a10a160808383111e0ccc14281a505a212cc0278053001a00ec09381250132057a035c06b05be07120a3c10b028d195e25183d308620fbe3cd83ee8ca31f843de45b781261e3216bc6770c550556147800c80ef014c062406b80d601dc0aa85b70082))) (q (q (ReplayFast.packedGroup 6 0x6e207bc00d01ee1b3417d40f7801a015c0a580f702451b361d780ff070d19fe36c86c9073e1b4a333c845043607fc00645c98b921892324c1db0372118c34146198efe003404a8344865b02fc2f0835d065a0aaa30bc12902a61752309c04105c5184605f82308c0b026c10e4601891608ca2eac563048a18ba2dfc153079916d633d84a080b31b9435e86d300b21ef22abc3010565030e06188068a97013c029815e89eb054427a4525826a09ca266c5d50c5d01ae122806a897b0ccc1c144b989221c9a12cc3d9035210a425c8101111e09640f08143097912e625c81a90bc512e61ec81a9085210b4126c2f3059d0336066824c81b7036c2a542bd879a0b8c3ec82bd0f2d0d6e1b0814106b506f600c84b303790b7e1e98852837b06f426682df097214943fe854f0a5e140c42788430c2d153e21284a08a4b06f43cd82de8a1b124c39544d9892a19fa211c5570845133616f81bd00320db42da42df85be18ba1fdc101070d0e2613b82ac85bf1fbc0dec1bd03fa080c16f8388863f0e2c1cb866e85bf13340de820303fa07dc16f862f07f6143216fc2df0a9e0e2c18f84d907a6128c30c84950a4913360de81fd04060dea1c4c6670c5506f60de84b3003106f60de879d0da61af41c586e9099a17e20dec79d0202096c0cf8389005a12e4374849f0c5e06f42fc45b189461c7a2d5c713071a1bc22aec38b0da5143600c8203091604043f88387074a0e8c1e282d1024a1e0c002804d008d0fee101848b02020e1c1fd855689d31114274450b874220b21c4c50b003206cc092812700061b3208ec30d0612015a00cc0190dc2047410181fd07850c9e24383270fcd047608e86d883f30f8443b411d8dd207e408e83890c91108e2d58550883f124c29c41f98a1a18ba08ec41f03f20474191849d08460404369441f83f2107c369411d83f214342ae854f110a040408e455d83f2143420f854e823b0eb408e441f864a107a286c7e903f10ce6218850c83f30ce436780c70f3a1ba424f81f887870f0c31743398dd21af41c8810104b6067c25184310f3a127c293874d09da0ae41c3889306360e7419c4555893a1efa16fc2df0bad153e2d886228a4b21b4250451f887e10c4302450d89421e1c415450b800e1ca2272c72d07161c62271c03d02510fee08082c307f6082a266c4d90c5d12e6308842f086a10c4309449f8c0218ba235c1710bf1104613185f0837b05c40de84111055108e41781b2883f04043f883870f521dda208c4cd0a150fee04c803d024d0ece2a083d310790df60b8881e86b30d7c1b082f507650b6618082d886af013c1da43518572107a1a7c42f086a17da00cc79d00310d36196848c86730ce438483bc84a30aec20f411d84b6205c12b40d78a1a147a00cc01909ca047408080d704a2122c1c3827906970bc41684349892612e43d240d78202035c1c242d78dd2128c27042758a6a143c1fe411d823a18ba128c1ab036508b6091812700be011a0d5c00300160a5a08ec019023a18041fd854309c61b4a08fc4771071047627286bc81eb104c1fb403789220f5443687bc803300dc00c83f709120f740d9401980320a241488037023a0fd407a882d06560eb408f8485093a205c12d411d84ae082439740f5896a105c20880370032139407a8485093a096c0ec8275026a048c04280cd0c3e108c0d5833c81eb12d420b841100320fd401b82910512139408f831b09160cbc12d811d09fa1efc066861f084603d20d5c4f10a6e157208fc20b09190476057870e806f0a241488037023a08b424083f6823b00dc3ff40cd848608f42df4037803212d4148828907ea11ac20b803706fa0b8c08f811d0a4a082c066848d069a12741ab834a819b0d441a4878f019a1554035c2430a9d00de25a8417003211ac272806b05c6149408e811f006e118c1fa80f905220a2416b8251045a121424e82550e5e06ac399834f06b20d2e07880cd093d0b5e292811d023e122c1a580f10e5e0b5c1a980cd0aaa1b643a482150eae1d9c1dc8762893f155c2a842d781fa03e41ae82d701890d2e1bb834b01d10b5e01b80f905f61ccc0c0849e84a303e4128848d093a09d402a81dd093e1cba00cc4e500320b5c08087a9076a0afc148838706660a24006848b04b61a0c25a841709060bd417c848709fa103c3bc80850c5e1b642c28391067a13c429b82430f7a173216bc2d711251de627280190202048c09381451022224c1c3839d0636122c12d81b30d0612d420b862f0db216141c887b3066d1dde17883b48e6700dc40882e105f6015a33ec7770eb60ee43bc449f82d606ac02b40c787220e2438a40198032139425a82910512031a19ac289023508b633e872e818f082c397800707ba0cd424684d7093d006600c83af09ca12d4035829105121cbc00380af096a080c38780f90f2604a43e48007018e0a2414883350b420ab41d787df045a1cca3c9c11d02be0c3c171473386de04a4170818e845b11ac23182fb05c600dc02b4019875e139425a806b06de0a2439987930512023c08d820305220a24235841707ea0b8c24685250032047c11680ee8e67080c14882890e5e001c1ee8335091a0f741fb846b082e0b8c29280f101da0474116c22d0e6519ee24a84910cf513963f784e48f6302743d88833024d1396272862e88430f5422284208fdf) (ReplayFast.packedGroup 6 0xb2e1d582cb0ead16be26b84cb0b5e173a3a6c42d084e076c22c407586c201d41ad4739835e05aa0d9c101036507760ee81888b070f4442942a98f8a10b212fc3930e7104f62b7825f0b05043e084810f027a0e02140c2810551145602685148237001c00581ab02360a6a2a4c01b0a9113e6293847907d901ee03d84f885d30e9c1e682e906b90b4e15082d30f791d2605186458ece0d1217ac49902fe1efc30880bf0f52122c244835f06c21cbc17a8143054e015c3a481d3004a065a179c42d038a0bcc42e4643874a1d322eec437081516f600581b1036e076c22a45a78352071222ec30308b90ece21883b28897190c2de85dd10fe19120ebc0bd0406075a224c44b08911026396821a81170f8415384088113002400280aa810f021c044808b0af5021e2d380870c751ece10187b28a13120c245823481ab1fdc284842681a30354068484d86d21ff2210c42f08412106222845c907b023c3a8483b835210b241cc2c7085920de143800c905f122424082328e9f006c29d46f988a61164179842c88d301bc234407d840e01f4114825689a7081437c87a088d30754269431788d20c5a3a1c831037100d601a81288af315e4317455b8ab6091430e461b84c6097c30d40d18e8603443a7482d87a20ffa402c7131009098e131825d0bc920ae05f836e877b0074058402b802e00aa12dc4470779095612d813b04a9053e0a783cc8ad70e441ca856a8b7716ec0b785ca904f0c0c1df4823890a1224204418d890a063240bc4a308660e6c270481389261c6a096c00906620e1c09683808d9715dc2cb88810ad1163e365858e901f0afc1d18380808b06a443a81c500c20112406c40f0f32109a22fc43708bd14f6179853c85c30b843ed480380c204a211dc49b047520060f681c68fff07dc10b47f3870e21ec1c047f18a2222d229fc0030a7d01fe03f800c8fdf0b1c44945b7864a080c08385b68f9b0c8c023c49d017e0d82009c013008d1e7e19187f28e371c6c3b7479b803a12c23c9c0bf01d91d061ef87928dfb111c3eb46018906180233fc17f0331133e1cc84e08993132426740d5819e03543a04649906206c230cc13b04a60202284c27d05310eee41887a68243012c029831480030004090412d827a0422090c009053102d609680cf024202d2173c0150f3d0b9617382e5077503d61eb80f489ab1f240cb44c380ea0322237c659047a1872211c0bf01dd10361f082a708190fbe41b847508e60fba205c71b07e50ef61ef840a835b0b341c041a1835a068400c43b587b210a21bac2b9084d0bee1c98888850b0e6419e422d8912120411b4147828e1422107c20f050908660f7819c8417007414b41eb840208620afc36d06890516026804f08ad0416028805308ad03de2148789081d01763cd841709860172060c04109890176259805c8177193411a40b781820d843b1835e80bb01742ea407f8e26041202ec05d051a1e6c02e8291082e1a94144807f090e122407b800d011e12f407f8083070e02ec05b82bf076903de03f83d700b1025605c823680ff1e6c036c41707ed01763cd84170d4a01740f785cf07ee071c244848107b60f6400d803509661f3c105864905f50176259879b082e11bc14582930d4a1fbc1a5879b082e11bc3f786a505260a2c03683d70032003430c8095045a01f403f805d08460dd40af872f100901763d7805d028a03dc0b0c49b02fe1f9a07bc6cf0cc2127c2a186fd0cfe0ef202ec12901d2011e02e804680db1e6c23787ef082e0a4c352828b001a0254036877f09aa03da036c06d03e6057a07bc09d068a1ebc15680f70f9a06740b0812881ef07cc0f580f68fdf1e6c3efc417099511be26b879b082e11bc2a546618cc218922a5c3f707b60a5a26ac34b05a911be259879b082e1a9400b819d033607440c481f307ee0f64244801d0036001400c84d50a9611bc15684890032063c1bb854b06dd01b63e6812900da01340af47d98912120411a446782ee05aa07bc46f08ce03da0afc047045a04a4098815e8f9b011c409845a8e1f050c139454b817e201429280e889ab13542a5812889ab015c26a812687570e041c383ab027a015a384c49b0819082e10587088d070a4c34147098efe1c3c006444d888e11340dc411182620442036c54b00da1c22057c01d015d1ece103811086970d2c00647a9840615521a6c49d069912e624984b883d307140e381e903711e6e26685d1048e08fc2b187bb0cd5146628c861c8f2f0e8440d469b894e128c34d4697894a129c34b4793888e10a222dc45b08e11c061cb87008f1f17a41c885ee85d70bac1da44bd81fe12f23c3c32b10a9073e0e781d508511e0e0e781b08ef304e403e80c48eef07640dc4767891608622a8c0bf0aaa20140c3c1dd030d01ae0358551048e16ea3b1c2f5055512ee25d87cd08e10d2e19980ff0ec60d2c1c34763870603fc006475780ae0eb61d6874d81f60e0a387c619012a03f4041812301be1c3a3a4c49b0e261232399c2770019171e13b872c8b0b188412185c689cb161430f40c7818e1392397c04d009609ca082c49d0209130e26183f68e5b07fc100800c8d070a2c3414713840a1c4a394c3810221116e026804f08b51c4e103800c8e13116c23846cd83be061a341c0a70ccd0c4e1c9831285f71a0c17d847086270bfc1df42fb8626)) (q (ReplayFast.packedGroup 6 0x14bc28184bf013a1dbc10e88668b770ddc1ad456585420ffa1a3c53b0c2507c602681f1068e07022a6c16f0b7605b42eb402f805e2002043c54d010e1592400c30105b90c1618288288f7310bc3d5c4330d551df63d5862885bf0b7c3c844d583de13520e8c1d1031100863ff80208e93111412b44d58382071c3be84d48e5f188431484970c5905e60bc820e861f0f5c187465586da1d221b0c43710c9053e1d4814e83a7074c1b1424f849e0d82158c39105610bce179842889d30e4429c42cb86560b2a1d9c4a30765046e001811a892f125c274457d803a02b2130c65504c215f2069c0d30d0919e62f487a50bd5099e2f482670b11136624a84d9086e19e2282c17d03ce065a0e2c039100106e60e381b903890bc62f1829d0373079c0dc42d18fe60b44029881905e10d060f381988473087410b80a9050e1cb206cc0f501b107ee24682390682082a09fc43f0bf1036643e850503f6126c0bf8233046e04fc3ce87b90aea03640cb450590fa1e740fd849b02fe08cc11b813f0aea1cbc3dc8505032d21f6370866b092a1f8e250852f0dd2140c3b745d3854e174a2c5c4950e35133e35784cf0b151eae12e86888ddb1eac31446878dda187a0bcc01904c505ae0bc816a8b231644343465f8cbe18b222bc10508ae1f8a43dc6c1103a1ad22c8c2610b2118de32583910c6d1bee1c586fa90db028c25847d3874212f239bc0c909860ca41a246658e5a085a0b5c1a502d5164e046881c84cb18a413285928cb71cdc2c844c5807613122b4c86d0ad10e06332823d0c510d76195881b07021f4c177835c8cb31af41cb86ac8483158c120865b072e196243cc6d907221af225ec3ad065612f43f145d3891608041ad40a5842e0874052872c897f12fc335456d90e21e9439144bf8482158a131c263097e175a2b5c56d0ad6174a22dc1ef08b6071a43bc217109b0a2c0ff85ac8ce70a1c30d884c8cdf0e6c1c7866e8c8f21c4323466d8ce60e34336487388f60cda2b6c399072215b2436c2670b711046208862690cf08f43134857802604a239ac1ed004e0672382c4f502511bfe37f873508661c123dfc0bf0f7d1c5e19780b681ff023c07f470386660e0237fc42f08721c0a2b3c5670dfe0e5c38b473b89461cea429c277069920d63bf815e8df70e5c37d437f86fe187a333c5ad0ccd057e30d815e8fc31124238445b80c6116a366c8350d9a10a222dc7db00c2116a136c0bd04da08c234ac4a70d2902de24e80b6830f122424081868ddf0a24006464f83e61f820c3c237046a1a940c3430f87b608a2185c30f0616015a2f2c04f00a605722b3c39107261bba09ec13d04c2099c2f242458c9e09142b342f190fa0bc43f943ad86560eb23f9c3250fe50d5e0258356909f006c094484b864a12322d6c0a90b5920c63ca880b868a0a1c30d4795851e1dfa1f0c3e3090e0f8430d83448a931524171474982a6215a34ec3a10d3916b604b800c89930e641c585ac812b081c04a40ff81fe132239bc2650c4d1b761b687488aa70e842a9413982a6048c09c80ea8857113c2288056870b20c40db42db81461ee20acc1e703da015a093c04f00a60562088c111024d0b0e14788368553066c3ca81988503121c2458280827704ec39b42538f32103a040c0810709041e1cb87f108ea11dc16d885281ef0b0c45a40b387be03da019c7fb020e1fd41638253055210ac059830f00660b8a0d4c1a90dba20ea3f7c7ef04a61fea3f7c2c7107210ac1ef85468c331fd43f78487058e20e430c8384835b0ccc0d6800c8fd309e414c478186d2202a088c111025113a61ea84e88063029c3c087e88023004401848498742212a01bc4a3006d1fc621e87f090830e643d2427587a209d2414c42f10811e06245834486f3109c21681db0c910d860ec834685731bf415c837884af10e4414414f86d6053a05ac78104ad016e02d80b4869b12741b08867091601fe1a6807e86670ccc198800c8cc7198c11f85ca8fc304d40ae41e587b207943a647918c3a09942c34071804e055c03843e78efa065a0d3c3e7034e10a2264c333010510863de87e1084108a6264879083bb08a40ee455386560d7a2a6c0870a9a02342a9482d90e60b8a2f3c43f087a179a233c1a707ce119a140c281081d1e36103878c8faf069c1f3816a8f9b213420682770c35140621e85008e870aac061463383c209ca27dc009000a02c2264c76310cd0efe335823f0ba1079622887d68293016c0f284c9029104663d183bc8227133c27d82ff02320efc08988488b3b1674279c3990c6506fe0c88165037d0e7e3be818903be0ed21a3c48509161d0a190c49306420e7c1a384f31155186e04980a100190b0e21e884e825b0b0c0964317892220b20dec3e9037901be03783168117126404544bf8376186a173c0d905cd10361b487cc85c312642064139827212fa031c06305c10eae19583aa8f4308143d0405f80be1f6a0bac48302e91fc61c987f090d7028c42645018a4e14e4280847510a521761c8811f0a7111e6281839310a610f423c84e0904f0e4c41348598a72128423c885888bb10e422e485b830605aa42bc09d01e121561b687ac88af0be422b484f872e14423e2c2ad0ee51efe1b5835c850b02341424767860a0aca334c62d047a19a218bc2ed062d17d6218843f0be91d5e35e808d0b31) (ReplayFast.packedGroup 6 0x14dc2da409f8dc21af419e84ef09e2141c29b84a108ea13641f6404b809612d40f785cf0b86071c20a87d507cd00d601a8250812f051c0968664812306740e8819a80bf10b40ed84268097085c0ff8489090a122c00a821d013e024400880238a760de200ac05f0052008c177801500be038c0148069012e0f3402780230096087410b879d108a122c242884d0e5a0a1c2e3821906b60eda04bc05f0052008c15182ee80bf1e7402f4075826607aa02fc2bb002a025c10b821d0966122c242848903fe02a42d682a3109a0a1c2e3821900ea1cdc1a88141024e017c0e381e30796063c0c8840f08861a5c13786e10cba1284110853504c20544138850108be19c20a0c2a3043a085c24584850152171c03a8140812f0a8c32280a9047221dc14c853f04fa09e404b8515036210b400841418e6e0e0204bc0970546005411c83810f8205041e684b302410a8e1a1821c843319043f941fd890a174a00ac015002106260268188802b00540ad84b509aa105410c415b80521f2403381c6815b01d413f82a3054e1d3203cc1fd0e5a16f41bd401582b6087410b879d00f2122c24281ff065602b400a835906ee0aac2618380855702b400a85bb05560d743c1874086b30cac10e80ad002a056c1ac84c306e20e06068856286b30cac10e80ad002a1e7410b81ff09121214245807906b2012c062815b07150d660ad835907020e2e2b1837701a10e063bc814110350d661c080c506ee0d621c0c05100a606c40fa8429033a065c20184588657085c0ff848b091212143ce832b06f10d4620c835105510dee244835f0e590da6096800c844b06c4112435f858a10b2164c3ad05920eaa014c029002a08721aec19d080a065a155c377015a00143b182ab06ba0d7a0f5c7c703d60312167c2cf0e990d7602987c086a307440ce40b3888e02ca067c75b019e1d52195c2d504f2199a164c2c900ad0c7e068855886070b1433242fb8a7610b2112c6f90851076e0ed81b081c7038c10e4223803a0a6a110c223044a08843a9422384461db2177c0ad04390b963d2860c85ab007410e42d1888a1c9a15dc57d04390ac624e836b017e154a12fc6fb0b55028e05186a3071e161a128c589071e1ac211fc59907321af211ec09d1031086e2648711071e16920e5c203025a1c4a0a8c66f0afe0e342c0413d863e19b2008c0110cd504be29785310a0613e208ac69b0a71004600886e880930c0c21c845d104e0bec23082e5039604bc02440cd863a0ac2008c4bf00220f0c06680d981b2027c144866481b30a241488408819b162c3704035873208f2010c151006900460668021097e00441b584a3022a196c30286a704a208fc3dc85410a2e0efc06c813c822b033401084bf00220dac24a8115043609443ce873f094214bc27588710da509461d0879d06b908fe25980108437194c08ac4bf0c0a00440668021092a12fc42a805d09420dac257852f09d6144c08a86bd10de1b4a0d2c6bb10e21b4209ec13d0d5904563e883a1065604541778594827b1b4c37582510dc9045628587d10cbe0d443be40cd8022008425f886d0cb5028e1cd838d0b19004625184950022180c1bd85a30146033429c8495027a099c250852f09d608fa066c0a3004221ac25f40a386f6168c0088603094612540bc8538814314e41c5869f07261aca008c4bf04360044051837b0b46125443d401186f6168c251849507021254250853709fe14d4138852f09d6136c1bd85a30376086c01084bf01961e4408a80a10c72004419e40a18f22045417f84bf06d2028406680f501a6099416a831110521dd415d86d0822b22f43124011895a097c17f831305ba045400840a18f02024c05084b50516003416886a5034a11b40e043d38d3e21c4351438b89c213a438043818a7210cc237437b85be086a008c12f00210b7e02e84b4843712541bd85a305be0dec10d858b0f3a16421bdc21b0c0a12fa10dc21b092a1984433837b0fe211ba10dc021092a12fc3d785a304360b7e25184a10a7214bc328859e843712fc01087af092a1284297850305bd028e051821a847f1ed4042833c81a703d420b845a806f105c262854a80431254341872f004200dc36e84bf0942034c297423d87161632069c21d042e207404f872d05121a9a01bc0cd004221fc07a8495047a19a41c08621088a0f54169402190aa21f401086c10cc61ad418e80d90db61ffc01b4021847e21f442a8683092a21fc1e988b50862128c010831d099e1e7406943d387a61abc35d85c501b21adc22282d290ff12cc397402187a6128c010487d90aa1cbc36ec6dd097d215624a871b10cd1cbe3418495097e196c42a872f0b3a21ee250852f103b13ac3ce8217043a08040ff8085013e003419e82890b121cfc40b869e8e5f12842978503103a13ac2ce84a30e5e087429c8085086221ea42ac65b107e12fa10dc21b05160a4c396481d8ede1b02397c21d0f3a021440e873e8cb708f431746518946138440b865085bf0b7c32d4683897e181411e8683092a033438d88670966128429a850f0e5d20660a9812900761d4442888548d07125425f8683047a21fc250852f09d6206443e8391043a1e94310487f897e1814330487d8c0a0dea40cc085013608f430f889b0c411a0e24a84a10a6a143c11e881900ba1a0c066872f81ea1cba40cc4950942)))) (q (q (ReplayFast.packedGroup 6 0xbe2ff84a10a7214bc017873a8017036402c809b035613340058417002e066c0ee80d9023213340058417002e077c32780e880b303640ad84b3011a127405f884900b1026e04380d9041e056c084859b031217fc04687f904061a6c04d852708ee13b40ab41898212036408c815b0266002c20b806d03be005c3ec81f3036e02f40ae413381b21332084c7a30356036408c815b0966023405f836b0a12076a053c0bf06d603b2043c0d90212029c099859b041e062429784eb02ae11ec3478087019d04ce06c81090fbe01aa084c109014e0f64265815b01b2005426687df011a127405f81330916080c40383bb0a8e0ed2099c0bf093a15543c3819103260b3c2f281ea82130f64265815b01b202d420e82190406080205ac0d90fbe1332011c78700461efa053c0d9014e042405a81330fbe023406c80a7021202d40ad820307b21274246831b031214bc27586a702ad04260d583d90f4e12cc216853d076902d606c81190996056c0ff87df011a1ea41b581930f25029e1ec80d9042e01ac3ef80b50f4606ac11280a700a204243cb808c816b03640ad821700d61f7c1ec808d040612743c3848d059e014c05a421781b20f64265815b042e12cc20e8219814a1844046421782b6080c06c81ff0fbe08063fc808d89721a9c250852f09d6083c0ab847b011a14e20ffc4cb096610720fec42f08721c2a0fdc79f081a0a2c3b14187883a061a08ac4b9022906de078882b01d106d6209867e82cf081442d40b78936148c27e81b7036a1e2c1c2816700aa134c11d8353050102ae0b283f70d4a1ddc417408989621e6c1918367011202dc055403181ca00c20f5c0e9032e089c0fd41df833a005c2a541db817e03b402380170e65061e0c383f683131ef412240878312021c19e414d887205320e8c6e50d5a155c36441c98d021a142ab8688831f191c31d418d831a177c2208630831b10e421d85d8805f13ac26d84e108f60cdc30485a9005e1bca0c4c0cf087210ec2b882850bb1012e23d833700950236067808d028f1e940a34081858e218c41d874d05f2014c0404149839205220bec2a10dc90116022801b0b4d019634887a50d2500ae015806501d5051e0a386f4809b0b1c431874d009a0bb4416415b81b20f0a0abc3370d790236255843b067a1e942b9808d0bb5054643984e0829b12ac067843b0f4a17f20a3c0cf08820b920a0c7c3025104f605e87ea81b31f2c06c4139800a04ce2e882470ac5036600283be81671e6405940d187be2032067c0cf0de2110430340cf887610e42fd40c9887a10dc35540c5823a0b8a056c64d0a4a0492053c22500aa0b3a002c7cb000902960bb817b044902861f28298813f12ac218843f0f4a182a04dc59b0a71025e2248428812319343878382811712e429c407987a20ff203bc2f90e9901d6050852e805300a421d843f0dbd00a62fb84370be1008e1d382ce802b2054299842680230d143fe8483064d002e20b854a800b002c259879d0022085c00a8605043a021400a87e5040201d406480230912029400281ff04de00a4144839f06e609e4213874d04420be40d6813d012d00a600a8023014a00140ff80290046106203ac0150c0a087400a800b0916121403a802309120294002820103fe00a420c828904ee0b3c05683c100ed00a604882a9031200a2011c79d042e00543028015014a087400282010046032403c800b002a029c04582a506e60aa40be814d0135022e07a80791046022c00a814503fe00a40538145033a049c1788294811701e4411818d03be005405380050402008c0ff84890016113c0a6808a8137033c2b1408b81920dcc2b180d102b61e2417d4079802a1814052821d0826005404280a700f2004422a80d880f300442018015014e0014209820103fe122424580230016113c228814d00f2190c02b82fb052a07140d8407984de080406480a706e608840428005011601e40ad831e811709bc1b98221027a027a011c79d042e12640058015091601d404d8015014a00540058499091601d4011820101160a9c0fe82e103be115c09984cb018904ce0028079058a0f1c30940c58f6e0a5203ac7d10742029413f86350979008e00580150136005405280750016104c00a87b7043a008c04280d880eb104c24584990016005420080a500ea1f4c1d0863480eb01d404dc09b06d604e203ac0050402122c24c87b706b60a5403a83c106c901d6100848b0ef201d4062812500a20414020864906f50366120809e80171e74005406f82020cc416683868017005400580a4807b0e4436c402388aa0042005c01100160f9413c8426801700540528277002a008c06c84b508ca0b8c01e80a50022002c004827d00be0d1c037829c81c70f942de835e81b3005401180a5058a0042026c04d009e1162011c0150c0a008a018c01301ce04a2011c023042e07fc25a85cf089a1352011c01501b2008c018805d0529008e01180e2824f07540fa40e3802a03640188311031e0a5401484cb0289008e00a80d900620a543d182d507ea0a5c0d5827b0022085c242802281b300543f283768153009c0ab80ee8097129438a40158f3a005410e883f010a012c07a80d90cb2025e35e867b0e95012e00a883f043a021402584b3047e027a025c21d010a005441f877b0096025c25a86bd00220c0c19e86fd09e2) (q (ReplayFast.packedGroup 6 0x13ac02c40db817a03ac09a823080cb019420a803b096a00be1b6828702fe126c1f080cf00aa0364101802f0f2a123206cc2730a4a02f406c405580aa078445640d982fe146c07780d3804a1c4a067c17f0a561804102815e81770c9409687a102a901961f48419096600ec1f4841903de033c2c78065032605ec0bb828f0176034c2db883681a705dc0c98325025a06fc1b4861b007202e43c6889d01d1019625c81ef032e009c01280650fc5033e00284b9094214d4287803b07d210640f780d302e6064c0bd81770176011421880ce81770a3c43a877f1016024c1178287001a186c3c680e90bca04dc09887f50219024e3bf8837040e02e404980bb0f19034e00284b903de065c013802500ca011421886e880cb21d403282050fad01963bf880b01ca03841438231045a0034032864d0f19033e36286e307a21592066c6d70d76033436340af897212842978503015e219431b40af8a5e140c29684a9014a0e4436a86bf07a2207c18e820d08fd029629785030d6e0d8435d409f901e015a04cc62d012f165c36385930d75021e1ef8741088e1bf404381a1058213d2037c06f01c501de03b8426810f020c04380fd011e048a045c10508d2157c309408788aa10a40d7800c81070264271407f813e147a03ac0750e0d016636c86bd00b2226c364402d858e20ec0d48487005901d639881070e3901ae0bb85548077002c370815b0f96194c01d86ac80d3107c310403b80760e6c2cc4067894a1b4a032c05103b2025a01dc43d0075012e0b883ee807704bc25084730a0100de0348314805f0f8c017400980121c5a019c3e302cd00be104816a805b00cc3f78618804701540f2401b882e16ba00cc49305a5002e06c800b01ea133200ac15b001600540994017809e0514140401589ae104c0da817f0fda066c0338126801700bc052801500161ebc04140158032002c06c801700d60dfc2ad8245006e0e5c24884a10a5e14d42758271067a005408c809b042618ac3a4862c802b036400b800b003201ac01b84b500320f6400a800b04b2036400b837f0ab60e5c0358037048a1244250852f09d60cdc23d853504e2136c3d180af0356056c01d83c5079201fc04540178096006c0d587a3001600640ad80d900ba054c00b8119022612e414b854b0a76128413d841d0a5e14d426384db09d6137c01181b9005a01d40d280db00ca045203ac153022614ec00e83a5070e0e8c07981590382067c08485290221008e25c84a10a6a137c29784eb02320fec06d81a50146008c0a683d280471e9419e8871042618fa00dc00b00ba12d40ad800b00ba006412c83d903561e8c06c808702a612e408984a10a7614bc3fb874d09d60be408581ad0d2e036c2bc85388033036401185430016056c052801b02f2006434d80750922159c08f401782a6005a00dc01b04c61a6c2a180cf02a6005c25c86590a71007629d8702802f06ac1b580bf084603ac00b88530415006e0d5820303661b3c2a180d3003a006c30b40d384061f3c24784a10a5e127c06d84e0814b0174005407580ea1282011c15b0016017406c802304c60f6426580a5019f0dfc2ad80d3072e026a011c02300970b7c00540238016056c06c85d507b20054259820302a6008c0a384b9059e1284027852f106613ac0a080cf010a036c250852f09d6012c19e86870a71022e085808a80cb200403241138132213a088c1c90d19042608486208117022c32f811300c901fe1ec869d108e0444245807e80771e8c1ec8129024600ec40882970fee1d3413d805305f21ca20a6c6af0aae1ada052c41d03561e8c052822500aa073c3a68197004a14ea0a3c06f04162182032c06504ba1872089c25705b2110c1ba410b8956042c21c86f30f4a1bda085c7210f4a1caa067c4ab019e05340a3400b81b2002c2ea40d38ab6063421c8560808b194c051400b808a002c25a40b58b9a090c31440a38a72128c374400b8016056c02280d90112020e25c84a10a6a137c08540458016056c06c81fb0966011405a85a302d21a6c069404581b2002c0ad81fb008a020c36780a30ca6034a041c15b00160364089848100da1332022c15b0016011404140d3897214e406985428227080c2db884b05261f72044c3b10111042e0e886ea821318b430e85570c5102360bb873881071f7c14582930e260f64265808d0212001c194809301721b340418231104210b412683b482131c4c0068739035e060412a810a811b16dc0068463035e0ed2005c0d9011a002c08c810909721a9c3298539013616c2005c0d9011a002c069c0d309990426005808d01b21a9c0ad811302d21a6c084811909c214bc3de811f81361c72084c1ab03d204240f887da82270234005815b01b2080c0848112823307f43d586e682271a9c329811301361af2089c6ff0f7a14bc0fe85990dce205c355409b813614bc2508473023d04260d580d30aa201aa04dc4eb02a1023606c800b008a05a435380b5021212e404d808d0d2a14e204dc4b9094214bc27587a5066e11ec04d84e0821302d4005804502b6036425a80870ba9026e36384390d41023635d84390d3d01fe00d807e810f0f6405f849d06d6154c17981a3002a1efc023870f0a1101663ab862e8017002c017c0d90ba9002e04380d9041e01642cd800b0bfe00bc23984910cae16cc38e81130e61) (ReplayFast.packedGroup 6 0x126c0bf809501c6013c0cb8051067e007408980df03a608c200ec53f0f62027424d81f90532168413b8677104a103c00e812703aa0be4030870480a302743d680f103a61802027c09d0026009401881290f5a03743c2404980020fa406584b9083200ec02480210b91012604e8049004a00c442887ac8093066c0ce817b03ea0d8c40140018f9600042ea402b805603b2000c001099900be24d836d050e0f843f3818310610086250853709fe14d4138852f09b61464064847907260bfc189840b04220b7408b80490c590006000805102fe00840f78198804300040bf805100420b8403c40218002126c0bf809500a20fa425a802102a608f4017808303f21474384402f80420fa425a823d0529008625a800102fe126c01d80390042025c06c804e804300bc01d4001899a00042598001004202fc1b580a900a201640a982e9065a0ea4029805680b3000401082b106d60144044803500761b9424887bd0ed214bc28184eb00ea030a010c001096612e400083e9004201642c280b5047a139425083490a5e12ac281886480b30004010815300a20fa411e805900821d440418125011e014c08d829b0a760d1c13e80c506121d3407c81b880b3000401083e9047a12e4064854f0a5e140c4328058804312e4000805100421614250852f0a0613ac01d80b507a20a84365807110821392038c36d050e1f12010c03b097200842a7852f0a0613ac03880750d8e1aec18e8841067608542bd40758e3610dc3a28361079e099442c803501021b8a038c4b90d7a177436383f309561e9201cc30d007207b40384021851e0144000836d050e0ab441a871302ee119c0cc845303c6008440983f90dc50086362876f0a06148436382d108bd00062668021096a030400080210f5e12d426281ef00a201d4250852f09d61cd4045819907a605dc02982cb05920d2a03cc55501a6066a010c4cd00021274028803b096a07bc01087a903ae05cc0bd830b00f211c2010c051000200ec25a81ef017e014c0ce8199038200940b98165004201e622186e5092209d43de405382f60d02010c1a708aa2014006832f04e61c3c029874280030004266401f8ed20fc419f868a8003007c01081ef053a000407740598d5203dc35b4021800212e4250852f019a10dc05785110149007e00080590a9d0006070801f096a07bc010809d00a200043a881c30296068c18587e08003007c25a84c50972128429a850f03de01441f48199038e05cc0bb80010e9e035422180790dc9024e1028466803f153c2978503003e1dbc374402d80ce163c270401f807612d40f78051003e0c943fd82c70fea00b4087810306ae0bac3f0401f8a9e14d428784df0a5e00ec25a81ef0316032c02881bb075e0a3c0ce819910ea007c0b9817702d2024c3bf822b10160a1c07280e7001a1e34086812b015a11c422180b100ce12e42c784e107d60ff437240b18eb21d743af876b0eca0ee40a440ad85fa0ada049c093106e05ec04a40518f96014426640658936146c119840f017a18ca028c06509660fa420c800500a201942ea80a186d60bd2032c0b1015a019402884b5082a07bc05081730326071414e859d0d7a1b943de852f0a6a13ac2878337067a0c5c18d8085053e06dc2a288088143014403284b5082a00140f787a90c22155413481f7053a07040b4819f0142137426f84c70a6a092c3de86988187063c10a833d0d7502b60328051000a1754206879f07620a1c14784050e260d52050c0bf0c2205d40cb81d90fd6007c38780c3053e0ad2045c07501ee1af203ac49100e90196077803b00a21ebc0584051800a1754050806501820fa4050806501d2054c3a8808f010602b40208419093605fc0fc805101b60a74282808b04a60312074c0c1096902b60ca829c80a3014413680bd015a08c2050c065000a0fa4050849b082a05fc06480e9047a153c297850309d603cc1f983ed0ede11f408281ed01b203f2082c17f093613ac281800507e6065c01380d907da1dbc23e80fd8c56085419d86b881e700141f4823d0a9e14d4138852f09d60324028826d017a048411881750276050c04885bf00ce03940cb81e301e6118418083d281e7143432f825f0a7103be1f4829481d3028420a84b481c7027405e813b0461008604e8020814301941f48419098a0284070c4b90fc5028605084630fd2109a06cc42b01a102c600285d480cb00142ea800500ca038424d841502fe02c401d809701b6013e0718035009e0364096826b09cd03660f3817f093602540cb802503f2072c02a852a809f00140718035012e0fa406c811d009e03a410182bf0a91038e2a7852f09d6038c16b85110c7103a62a7852f09d605a4139869b0c02027c01a84e101c71af421887a50d89036e0688451089e036204bc54f0a5e13ac028826d017a05a411881750122019c01a84e1086e025c0c740d9823a015c0ac803900e102c6070817f000a01941f4836f0162079c0f6819501b205740db84fb0445036613680bd0462149407740b180ca03841f480b10b3a05fc24d8095032e00940fc80d90a3a103a06cc005088607040cf865307661ba2058c06501c200141b7817f09360344228844f0162065c0ac826d017a036c11884fb01b102c60bf849b012a00140138025085602c406d40e187d21064259800500ca12e425080598a5e))) (q (q (ReplayFast.packedGroup 6 0x1c3e680a105620dac00080090046104400b821b0baa00a4001836b00021b7c2f886db083210ec24880148007133401484b30005005639e85388007007c00a801f004e00c42ea804d003a000c010401d809a00a42ea801f006200742a7852f09d61af4255856c809b007c01385d5006200a400e86bd009a1574001854f0a6a143c37286eb0d92125c374404d89720134001849f0145013625c8067093e14e200ec28d003900c601d801f004e12e4146854f0a5e13ac2fc823f006210ec04c4031841e028c29c803100cd012e05f8869052200642aa8183080a0d32015c3bd0055012605f8186806700240194043855e1ecc09240338f9a02fc1b583bd014e0094429800c8047001c3e6836b00461e4c21181530779008e01286ee80070f641638839000601dc0118893000a06c2018c3d9009900a62668029003e12d420b805d09ae1b942fc85d509220fdc1d883d90b3a011421a86e8805f105c19a402980521332016c5cb0486189a014c4b5003e135c20b805d09720e24107802906de167439e87730a72132c0be86c5086a17aa014c01f051a0052013c41307ae0a240b04021869e185200fc0010dc1006614482910e25003e0078304802302fc00885e1008e205403b401187ca08a2007c0d7092d00160bb885f0c0204f40ba40038fea0b1c03b4001800204e42ea80018f9613340008003000a004400c82b1006a003a00cc011000600142ce8001001f04fc007401180060fa40008017027e004200bc0bf06d60284054815309660ba420c832d0752015c0bd86110f5215d40cc4011800600040028879001f127c1f7846b013618f2003c20500d5001600283b10ce608140c18554800b1ebc01d4003800600041f48007001e00142598028800b000c00384250f76001400084a10a5e174400884a10a5e140c000801707321d1c2b74017894214bc28180010e8e17a2007c4250f76000409f84a10a5e0004007859d002300440b683ef0a22099a008c5110bd1003e00285690ad614e4253879d0b81001e16d80038002000c2c284930022003c0008493000d0046250852f0a06090c42185b8801f10fc2eb40038006000400784b9094214bc275801f09721284297850310ca1b92007c017000600440bf80010a9e14bc275801f084a003c310861f0a220c7438d8871073218ac19d86230aee0f7c04281530031003e000854f0a5e13ac00f8503001e0fca00cc49b01a201bc163886105ee017c1028064802f000c00b80010972128429784eb0032007e255843f0cf1006625c84a10a5e18bc28180190a22210c3c740198d6e0df42f4401786de000424d817f096a105439e825b0a9e05e429784eb002e01fc2704017800210943c784a10a5e140c38d88430c55003e01083ec8007000c259800f0b0a124c250852f0a06004400083e90b92005c05a841b07a20a8400c83210886007c2f6844b087e05bc40f401f8a5e140c01384310cea218c02484890902007a013c0b50a5e140c024881e802f003c2e485850926128429784f700060004019820f0022005c0138431087e19d415c85ec804f1284016852e802f126c1928051040e02e42db8095046a0614048400f800612cc013843f002e12e4250852f0a06062c0658001043e17cc1e8800f07e1009e00b84b909420004019852f0a060fcc2978503041e0fa4097886509820e5436a401780060004019820f0022126c0bf8415012a096c01780510a9e14bc2fa802c8007000c2c284930002013a003c0490815000e0008053006600441f4804b06da20c40bb8003083206640cd8007004e0d141418600800f06640cd82e7004e0a0c118400386da20c40bb8205000e0a1c24d80cf07c2014428d8055017a04743d08177040a146c24d80030062005c1418043032e037415e405387d200a2025c04b09721284297850303160004065821f001e0fca025c0010066083c00883e9093605fc04a80510052163c029804b00ce01a2029c5eb0bda129420f4051864a02ec14782030b4100ce008800107d20a1c01984b300a216142498049067219d402980b508360ab4150876080a7126c04380b30df9014600880330966032c000821f0316014425c84a10a5e140c00783f3087e014c2f9400f8972128429a850f09be016421f83eb0be617ac00785ee80b312e425085350a1e14bc28180590c52188412483d10542006426883ff039a12dc0b1405982e221942f9405387a20fc2007c2b30542006418383ff001e0ad2028c287093605fc20a8161012a0f8c1614033800200cc2c28493009f1284297850307d200a41f9804987d21532019c00107d2013c01984b9094214bc281804900520fbc40f86ec809300041f48029009100ce00080330021013e255804f07e612ac024404f802200042838535094200cc25c40498022000401984b9094214bc28188650be605c43144033850e126c0bf828f012a20dc0fc8713006614ac11b80bd006206f405b4031806607640468272804311f40104011802203ba010c171042a0cec2f440118022000401d801d82a6027442b865480230b6c00e8011097200042f384a1004214bc3768503103e160c108861c8043179c01084a08023000401d84cd013a10540bf819b00620042010c52f0a06219409783f30d520e4c30781710c950076065800107d2012401d801d0b9216142498020803b) (ReplayFast.packedGroup 4 0x1b420b85cf0fbe071c00581c5053a12040ce81990156018c017828d06de1f240eb847100e601f43b8815d11161d543ad867d00b5000e00780030baa000400f800b00720a3435e823f0aba054c020829d00120494041828903ce003408080fb000a027a007c00f0002007c00580f50972004c36286c70d8610bc210819f0bc60112009c01f01ea12e4005828d094214bc27587a50d79003e2ea8001003e002c146800301ea12e404983d905220a2400684a1001214bc04084eb006a15b435e400982a620f2001c0030d8e000c004800f095e12ac254870d10ba1c92007c0030012000400f80f5001e1b1425c86bf094214d413883050d85003e00580f50e1a1c9425c831909420e74297800f09d621c4391400f81261fd414883328007007c00580090006124c06684a08007175400f80090026003c07a803d0005003e24984a10a6a137c00080f501260a4400c8289001a02e400780c701fe13ca009c0090926128429a84df0a5e13ac00f80f50f4a003e38c87670e39002600f828d0015000e38c871d001e1c7a000c00100521754001836b017e004c016800b00960a34004804900ba00aa009c029096600a400185d5000e02fc1b580a10562005400b8153084603ac1748025002600dc03d832d029e010c02340178076005601480030baa)) (q (ReplayFast.packedGroup 2 0x140f78003003e03d40368417038e0f6c1ee85c3007e018c25d800d08e2101c17c801a800b000425a80070006007c2ea80f506d602fc0a9830f000a0fda003c003096a007c07a85d506d6001c0194005800e02fc21180eb004a06540c9807b038215543088011049d000e00184b30002000c0f7821f003e) (ReplayFast.packedGroup 0 0x2b61f2c26680050002017400f40018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15361 : (runProg 6 (evenMask 217) (s15361,get4 s15361 0) p15361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h63 h64 h82 h94 h96 h98 h100 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u3 := (R (R (R (R Z4465 u32 32) u63 63) u96 96) u127 127)
  have u67 := (R (R (R (R Z4466 u32 32) u63 63) u96 96) u127 127)
  have u5 := (R (R (R (R Z4467 u32 32) u63 63) u96 96) u127 127)
  have u69 := (R (R (R (R Z4468 u32 32) u63 63) u96 96) u127 127)
  have u36 := (R (R (R (R (R Z5597 u32 32) u63 63) u96 96) u100 100) u127 127)
  have u60 := (R (R (R (R (R Z5652 u32 32) u63 63) u96 96) u124 124) u127 127)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s15361 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1271 121),Z2645,Z5265⟩,⟨(R u65 Z431 65),(R u65 Z1700 65),(R u121 Z2955 121),(R (R Z5510 u32 32) u96 96)⟩,⟨Z635,(R u36 Z2042 36),Z3763,(R (R Z5737 u63 63) u127 127)⟩,⟨Z954,(R (R Z2342 u110 110) u125 125),Z4958,Z954⟩⟩,⟨⟨(R Z162 u3 3),(R u28 Z1346 28),Z2741,(R (R Z5343 u32 32) u96 96)⟩,⟨Z481,(R u36 Z1773 36),(R (R u60 (R (R (R Z3092 u44 44) u52 52) u58 58) 60) u64 64),(R (R Z5599 u32 32) u96 96)⟩,⟨Z689,(R u57 Z2095 57),Z3827,(R (R Z5787 u63 63) u127 127)⟩,⟨Z1051,Z2428,Z5013,Z1051⟩⟩,⟨⟨Z293,(R u60 (R u28 Z1404 28) 60),(R u62 Z2792 62),Z5390⟩,⟨Z535,Z1900,Z3425,(R (R Z5619 u32 32) u96 96)⟩,⟨(R u71 Z749 71),(R u98 Z2171 98),Z3876,(R Z6760 u44 44)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R u128 Z2486 128),(R (R Z5114 u63 63) u127 127),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z363 71),(R u62 Z1510 62),(R (R Z2904 u52 52) u64 64),(R (R Z5436 u32 32) u96 96)⟩,⟨Z581,(R u98 Z1963 98),Z3672,(R (R (R (R Z5642 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R Z810 u96 96),Z2239,(R (R Z4835 u32 32) u96 96),(R (R Z7550 u52 52) u82 82)⟩,⟨(R u71 Z1175 71),(R u121 Z2547 121),(R (R Z5207 u63 63) u127 127),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1279 121),Z2660,(R (R Z5276 u63 63) u127 127)⟩,⟨Z453,(R u98 Z1744 98),(R u121 Z2962 121),(R (R Z5516 u32 32) u96 96)⟩,⟨(R Z646 u69 69),Z2058,Z3782,Z5747⟩,⟨(R Z969 u67 67),(R u62 Z2351 62),(R (R Z4981 u32 32) u96 96),(R Z969 u67 67)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1384,(R (R Z2767 u118 118) u125 125),(R (R Z5347 u32 32) u96 96)⟩,⟨Z486,(R (R Z1813 u67 67) u100 100),(R u62 Z3182 62),(R (R Z5603 u32 32) u96 96)⟩,⟨(R (R Z704 u94 94) u110 110),(R u121 Z2119 121),Z3835,(R (R Z5813 u63 63) u127 127)⟩,⟨Z1058,Z2434,(R (R Z5020 u63 63) u127 127),Z1058⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R u28 Z1415 28) u32 32),Z2854,(R (R Z5396 u63 63) u127 127)⟩,⟨(R Z543 u67 67),Z1908,Z3472,(R (R (R (R Z5624 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R Z783 u32 32),Z2216,Z3881,(R Z7078 u44 44)⟩,⟨(R u7 Z1137 7),(R u128 Z2499 128),(R (R Z5120 u32 32) u96 96),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1553,Z2914,(R (R Z5440 u32 32) u96 96)⟩,⟨(R Z593 u92 92),(R u71 Z2010 71),Z3707,(R (R (R (R Z5649 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R u65 Z856 65),Z2272,(R (R Z4908 u32 32) u96 96),(R (R (R Z7562 u44 44) u52 52) u82 82)⟩,⟨Z1212,Z2560,(R (R Z5237 u32 32) u96 96),Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u28 Z1299 28),Z2693,Z5299⟩,⟨Z469,(R u98 Z1757 98),(R u60 (R u57 Z3020 57) 60),Z5532⟩,⟨(R Z651 u69 69),(R Z2077 u100 100),Z3801,Z5762⟩,⟨Z1003,(R u62 Z2360 62),(R (R Z4985 u32 32) u96 96),Z1003⟩⟩,⟨⟨(R Z268 u5 5),(R Z1388 u92 92),(R u62 Z2777 62),Z5370⟩,⟨Z491,(R u36 Z1825 36),(R (R u62 (R Z3194 u58 58) 62) u64 64),(R (R Z5609 u32 32) u96 96)⟩,⟨(R u71 Z733 71),(R u121 Z2126 121),Z3860,(R (R Z5846 u63 63) u127 127)⟩,⟨(R Z1070 u69 69),(R Z2450 u127 127),(R (R Z5046 u63 63) u127 127),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z330 71),Z1485,Z2864,(R (R Z5414 u63 63) u127 127)⟩,⟨(R u28 Z554 28),(R Z1920 u69 69),Z3581,(R (R Z5629 u32 32) u96 96)⟩,⟨Z795,Z2228,(R (R Z4786 u32 32) u96 96),(R Z7223 u44 44)⟩,⟨(R u71 Z1161 71),(R u57 Z2509 57),(R (R (R (R Z5126 u32 32) u63 63) u96 96) u127 127),(R u71 Z1161 71)⟩⟩,⟨⟨Z386,(R (R Z1602 u96 96) u127 127),(R Z2927 u118 118),Z5461⟩,⟨(R Z598 u92 92),(R u71 Z2018 71),Z3713,Z5714⟩,⟨Z882,(R Z2290 u100 100),Z4926,(R (R Z7728 u44 44) u52 52)⟩,⟨Z1224,(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R Z5241 u32 32) u96 96),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2713 u100 100) u124 124),(R (R Z5314 u32 32) u96 96)⟩,⟨Z477,(R (R u98 Z1761 98) u100 100),(R u121 Z3058 121),(R (R Z5580 u63 63) u127 127)⟩,⟨Z669,(R Z2082 u100 100),Z3808,(R (R Z5773 u63 63) u127 127)⟩,⟨(R (R Z1018 u82 82) u92 92),(R u62 Z2367 62),(R (R (R (R Z4990 u32 32) u63 63) u96 96) u127 127),(R (R Z1018 u82 82) u92 92)⟩⟩,⟨⟨Z289,(R Z1392 u92 92),(R u62 Z2786 62),Z5378⟩,⟨Z522,Z1871,Z3337,(R (R Z5613 u32 32) u96 96)⟩,⟨(R u71 Z742 71),(R (R Z2159 u44 44) u58 58),Z3866,(R (R Z5867 u63 63) u127 127)⟩,⟨(R Z1075 u69 69),Z2463,(R (R Z5060 u32 32) u96 96),(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1497 u94 94) u125 125),(R Z2876 u127 127),(R (R Z5432 u32 32) u96 96)⟩,⟨Z574,(R Z1945 u34 34),Z3595,(R (R (R (R Z5637 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R Z805 u96 96),Z2235,(R (R Z4812 u63 63) u127 127),(R (R Z7409 u52 52) u82 82)⟩,⟨(R u71 Z1169 71),(R u121 Z2538 121),Z5197,(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z421 65),(R u98 (R u65 Z1692 65) 98),(R u57 Z2942 57),(R (R Z5498 u63 63) u127 127)⟩,⟨Z628,(R u71 Z2023 71),Z3739,Z5725⟩,⟨Z947,Z2316,Z4947,(R (R Z7849 u44 44) u52 52)⟩,⟨(R u57 Z1242 57),Z2632,(R (R (R (R Z5246 u32 32) u63 63) u96 96) u127 127),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1274 121),Z2646,(R (R Z5267 u63 63) u127 127)⟩,⟨Z436,(R u65 Z1701 65),(R u121 Z2956 121),(R (R Z5511 u32 32) u96 96)⟩,⟨Z638,Z2044,Z3776,Z5743⟩,⟨Z958,(R (R Z2344 u110 110) u125 125),(R (R Z4966 u32 32) u96 96),Z958⟩⟩,⟨⟨Z179,(R u28 Z1347 28),Z2743,(R (R Z5344 u32 32) u96 96)⟩,⟨Z482,Z1802,(R u62 (R u57 Z3129 57) 62),(R (R Z5600 u32 32) u96 96)⟩,⟨(R (R Z701 u94 94) u110 110),(R u121 Z2112 121),Z3829,(R (R Z5795 u63 63) u127 127)⟩,⟨Z1053,Z2429,Z5014,Z1053⟩⟩,⟨⟨(R Z294 u69 69),(R u60 (R u28 Z1409 28) 60),Z2825,Z5391⟩,⟨Z538,Z1902,Z3458,(R (R Z5620 u32 32) u96 96)⟩,⟨(R u71 Z751 71),(R u98 Z2177 98),Z3877,(R Z6789 u44 44)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2487,(R (R Z5116 u32 32) u96 96),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z364 71),(R u62 Z1518 62),(R u128 Z2909 128),(R (R Z5437 u32 32) u96 96)⟩,⟨Z583,(R (R Z1974 u110 110) u118 118),Z3674,(R (R Z5643 u32 32) u96 96)⟩,⟨(R u1 Z814 1),Z2240,(R (R (R (R Z4837 u32 32) u63 63) u96 96) u127 127),(R (R Z7557 u44 44) u82 82)⟩,⟨Z1182,(R u121 Z2548 121),(R (R Z5209 u32 32) u96 96),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1280 121),Z2661,Z5281⟩,⟨Z456,(R u98 Z1746 98),(R u121 Z2963 121),(R (R Z5517 u32 32) u96 96)⟩,⟨(R Z647 u69 69),Z2059,Z3783,(R (R Z5749 u63 63) u127 127)⟩,⟨Z970,(R u62 Z2354 62),(R (R Z4982 u32 32) u96 96),Z970⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1385,(R (R Z2769 u118 118) u125 125),(R (R Z5348 u32 32) u96 96)⟩,⟨Z487,(R (R Z1814 u67 67) u100 100),(R u62 Z3191 62),(R (R Z5605 u32 32) u96 96)⟩,⟨Z705,(R u121 Z2121 121),Z3854,(R (R Z5815 u63 63) u127 127)⟩,⟨Z1060,Z2438,Z5029,Z1060⟩⟩,⟨⟨(R u71 Z320 71),Z1469,Z2855,Z5398⟩,⟨Z546,Z1911,Z3498,(R (R Z5625 u32 32) u96 96)⟩,⟨Z785,Z2219,(R (R Z4738 u32 32) u96 96),(R Z7163 u44 44)⟩,⟨(R u7 Z1139 7),(R u128 Z2500 128),(R (R Z5121 u32 32) u96 96),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1590,(R u128 Z2921 128),(R (R (R (R Z5442 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R Z595 u92 92),(R u71 Z2012 71),Z3708,(R (R (R (R Z5651 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R Z859 u82 82),Z2275,Z4911,(R (R Z7564 u52 52) u82 82)⟩,⟨Z1215,Z2567,(R (R Z5238 u32 32) u96 96),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u28 Z1300 28),Z2696,Z5300⟩,⟨Z470,(R u98 Z1758 98),(R u60 (R u57 Z3021 57) 60),Z5533⟩,⟨Z663,(R Z2078 u100 100),Z3803,Z5765⟩,⟨Z1006,(R u62 Z2362 62),(R (R Z4986 u32 32) u96 96),Z1006⟩⟩,⟨⟨Z286,(R Z1389 u92 92),(R u62 Z2780 62),(R (R Z5372 u63 63) u127 127)⟩,⟨Z492,(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R u128 (R u126 Z3304 126) 128),(R (R Z5610 u32 32) u96 96)⟩,⟨(R u71 Z736 71),(R u121 Z2128 121),Z3861,Z5857⟩,⟨(R Z1072 u69 69),(R Z2451 u127 127),(R (R Z5050 u63 63) u127 127),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z331 71),Z1487,(R Z2872 u127 127),(R (R Z5416 u63 63) u127 127)⟩,⟨(R u28 Z560 28),(R Z1921 u69 69),Z3589,(R (R (R (R Z5631 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z797,Z2230,Z4796,(R Z7261 u44 44)⟩,⟨(R u71 Z1163 71),(R u57 Z2512 57),Z5150,(R u71 Z1163 71)⟩⟩,⟨⟨Z387,(R (R Z1603 u96 96) u127 127),(R u57 Z2938 57),Z5465⟩,⟨Z599,(R u71 Z2019 71),Z3722,(R (R Z5716 u63 63) u127 127)⟩,⟨Z917,(R (R Z2292 u100 100) u124 124),Z4928,(R (R Z7828 u44 44) u52 52)⟩,⟨Z1227,(R (R (R Z2586 u34 34) u52 52) u58 58),(R (R Z5242 u32 32) u96 96),Z1227⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z2716 u100 100) u124 124),(R (R Z5327 u32 32) u96 96)⟩,⟨Z478,(R (R u98 Z1762 98) u100 100),(R u121 Z3059 121),(R (R Z5583 u63 63) u127 127)⟩,⟨Z677,Z2083,Z3809,(R (R Z5778 u63 63) u127 127)⟩,⟨(R (R Z1020 u82 82) u92 92),(R u62 Z2368 62),Z5002,(R (R Z1020 u82 82) u92 92)⟩⟩,⟨⟨Z290,Z1393,(R u62 Z2787 62),Z5379⟩,⟨Z523,Z1879,Z3351,(R (R Z5614 u32 32) u96 96)⟩,⟨(R u71 Z745 71),(R (R (R Z2160 u34 34) u44 44) u58 58),Z3873,(R (R Z5870 u63 63) u127 127)⟩,⟨Z1076,(R (R Z2475 u44 44) u64 64),(R (R Z5075 u32 32) u96 96),Z1076⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1498 u94 94) u125 125),(R Z2877 u127 127),(R (R Z5433 u32 32) u96 96)⟩,⟨Z576,(R Z1949 u34 34),Z3620,(R (R Z5638 u32 32) u96 96)⟩,⟨(R Z807 u96 96),Z2236,(R (R Z4827 u32 32) u96 96),(R (R Z7484 u44 44) u52 52)⟩,⟨(R u71 Z1171 71),(R u121 Z2541 121),Z5199,(R u71 Z1171 71)⟩⟩,⟨⟨(R u65 Z422 65),(R u98 (R u65 Z1694 65) 98),(R u57 Z2943 57),(R (R Z5502 u63 63) u127 127)⟩,⟨Z629,Z2024,Z3759,Z5729⟩,⟨Z948,Z2320,Z4949,(R (R Z7851 u44 44) u52 52)⟩,⟨(R u121 Z1265 121),(R Z2634 u52 52),Z5258,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z1276 121),Z2649,Z5273⟩,⟨Z440,(R u65 Z1703 65),(R u121 Z2957 121),(R (R Z5512 u32 32) u96 96)⟩,⟨Z641,(R u36 Z2047 36),Z3778,Z5744⟩,⟨Z961,(R (R Z2345 u110 110) u125 125),Z4969,Z961⟩⟩,⟨⟨Z181,(R u28 Z1349 28),Z2744,(R (R Z5345 u32 32) u96 96)⟩,⟨Z483,Z1803,(R u62 (R u57 Z3130 57) 62),(R (R Z5601 u32 32) u96 96)⟩,⟨(R (R Z702 u94 94) u110 110),(R u121 Z2115 121),Z3830,(R (R Z5801 u63 63) u127 127)⟩,⟨Z1054,Z2431,Z5015,Z1054⟩⟩,⟨⟨(R Z295 u69 69),(R u60 (R u28 Z1410 28) 60),Z2826,Z5392⟩,⟨(R Z540 u67 67),Z1903,Z3469,(R (R Z5621 u32 32) u96 96)⟩,⟨Z758,(R (R Z2185 u110 110) u122 122),Z3878,(R (R Z6879 u44 44) u52 52)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R u128 Z2490 128),(R (R Z5117 u32 32) u96 96),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z365 71),(R u62 Z1519 62),(R u128 Z2912 128),(R (R Z5438 u32 32) u96 96)⟩,⟨Z587,(R u7 Z1987 7),Z3675,(R (R (R (R Z5646 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R u65 Z849 65),Z2241,Z4865,(R (R Z7559 u52 52) u82 82)⟩,⟨(R Z1203 u32 32),(R u121 Z2550 121),(R (R Z5222 u32 32) u96 96),(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u28 Z1290 28),Z2663,Z5282⟩,⟨Z459,(R u98 Z1755 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5518 u32 32) u96 96)⟩,⟨(R Z649 u69 69),Z2071,Z3784,(R (R Z5760 u63 63) u127 127)⟩,⟨(R u28 Z972 28),(R u62 Z2356 62),(R (R Z4983 u32 32) u96 96),(R u28 Z972 28)⟩⟩,⟨⟨Z247,Z1386,(R (R Z2770 u118 118) u125 125),(R (R Z5349 u32 32) u96 96)⟩,⟨Z488,(R (R Z1815 u67 67) u100 100),(R u62 Z3192 62),(R (R (R (R Z5607 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R u7 Z710 7),(R u121 Z2123 121),Z3858,(R (R Z5822 u63 63) u127 127)⟩,⟨Z1064,Z2440,Z5030,Z1064⟩⟩,⟨⟨(R u71 Z321 71),Z1472,Z2858,(R (R Z5407 u63 63) u127 127)⟩,⟨(R u28 Z549 28),Z1914,Z3534,(R (R Z5626 u32 32) u96 96)⟩,⟨Z788,Z2221,Z4748,(R Z7167 u44 44)⟩,⟨(R u7 Z1148 7),(R Z2502 u110 110),(R (R Z5122 u32 32) u96 96),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1591,(R u128 Z2922 128),Z5454⟩,⟨(R Z596 u92 92),(R u71 Z2013 71),Z3710,Z5710⟩,⟨Z877,Z2281,Z4914,(R Z7601 u44 44)⟩,⟨Z1220,(R (R (R Z2581 u34 34) u52 52) u58 58),(R (R Z5239 u32 32) u96 96),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 Z1302 28),Z2699,Z5307⟩,⟨Z473,(R (R u98 Z1759 98) u100 100),(R u60 (R u57 Z3022 57) 60),(R (R Z5550 u63 63) u127 127)⟩,⟨Z664,(R Z2079 u100 100),Z3805,(R (R Z5767 u63 63) u127 127)⟩,⟨Z1015,(R u62 Z2364 62),(R (R Z4987 u32 32) u96 96),Z1015⟩⟩,⟨⟨Z287,(R Z1390 u92 92),(R u62 Z2781 62),Z5376⟩,⟨(R Z514 u3 3),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R (R Z5611 u32 32) u96 96)⟩,⟨(R u71 Z739 71),Z2131,Z3862,Z5863⟩,⟨(R Z1073 u69 69),(R Z2452 u127 127),(R (R Z5053 u63 63) u127 127),(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1495 u94 94) u125 125),(R Z2873 u127 127),(R (R Z5418 u32 32) u96 96)⟩,⟨(R u28 Z563 28),(R Z1922 u69 69),Z3591,(R (R Z5633 u32 32) u96 96)⟩,⟨Z799,Z2233,(R (R Z4798 u63 63) u127 127),(R (R Z7288 u44 44) u52 52)⟩,⟨(R u71 Z1165 71),(R u57 Z2518 57),(R (R Z5156 u63 63) u127 127),(R u71 Z1165 71)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1604 u96 96) u127 127),(R u57 Z2939 57),Z5469⟩,⟨Z609,(R u71 Z2021 71),Z3733,Z5722⟩,⟨(R Z938 u3 3),(R (R Z2293 u100 100) u124 124),Z4932,(R Z7833 u44 44)⟩,⟨(R Z1232 u96 96),(R u98 Z2589 98),(R (R Z5243 u32 32) u96 96),(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z2717 u100 100) u124 124),(R (R Z5341 u32 32) u96 96)⟩,⟨Z479,(R (R u98 Z1764 98) u100 100),(R u121 Z3060 121),(R (R Z5585 u63 63) u127 127)⟩,⟨Z680,(R u57 Z2086 57),Z3823,(R (R Z5782 u63 63) u127 127)⟩,⟨(R (R Z1022 u82 82) u92 92),Z2401,Z5005,(R (R Z1022 u82 82) u92 92)⟩⟩,⟨⟨Z291,(R u60 (R u28 Z1398 28) 60),(R u62 Z2789 62),(R (R Z5381 u63 63) u127 127)⟩,⟨Z525,Z1898,Z3376,(R (R (R (R Z5616 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R u71 Z746 71),(R (R (R Z2162 u34 34) u44 44) u58 58),Z3874,(R (R Z6695 u44 44) u52 52)⟩,⟨Z1101,(R (R Z2477 u44 44) u64 64),Z5080,Z1101⟩⟩,⟨⟨(R u71 Z361 71),(R u62 Z1507 62),(R (R Z2899 u52 52) u64 64),(R (R Z5434 u32 32) u96 96)⟩,⟨Z577,(R Z1950 u34 34),Z3653,(R (R Z5639 u32 32) u96 96)⟩,⟨(R Z808 u96 96),Z2237,(R (R Z4828 u32 32) u96 96),(R (R Z7520 u52 52) u82 82)⟩,⟨(R u71 Z1172 71),(R u121 Z2542 121),Z5200,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u98 (R u65 Z1695 65) 98),(R u57 Z2945 57),(R (R Z5505 u63 63) u127 127)⟩,⟨Z631,Z2030,Z3760,(R (R Z5731 u63 63) u127 127)⟩,⟨Z950,Z2336,(R (R Z4953 u32 32) u96 96),Z950⟩,⟨(R u121 Z1268 121),(R Z2635 u52 52),Z5259,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z1277 121),Z2655,Z5274⟩,⟨Z452,(R u98 Z1743 98),(R u121 Z2961 121),(R (R Z5515 u32 32) u96 96)⟩,⟨Z644,(R u36 Z2048 36),Z3780,(R (R Z5746 u63 63) u127 127)⟩,⟨(R Z966 u67 67),(R (R Z2346 u110 110) u125 125),(R (R Z4980 u32 32) u96 96),(R Z966 u67 67)⟩⟩,⟨⟨Z184,Z1378,(R (R Z2766 u118 118) u125 125),(R (R Z5346 u32 32) u96 96)⟩,⟨Z485,Z1805,(R u62 (R u57 Z3131 57) 62),(R (R Z5602 u32 32) u96 96)⟩,⟨(R (R Z703 u94 94) u110 110),(R u121 Z2117 121),Z3833,(R (R Z5810 u63 63) u127 127)⟩,⟨Z1056,Z2432,Z5018,Z1056⟩⟩,⟨⟨(R Z296 u69 69),(R u60 (R u28 Z1414 28) 60),Z2852,Z5394⟩,⟨(R Z541 u67 67),Z1905,Z3471,(R (R Z5622 u32 32) u96 96)⟩,⟨(R Z779 u32 32),(R Z2210 u44 44),Z3879,Z7038⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R u128 Z2497 128),(R (R Z5118 u32 32) u96 96),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z366 71),(R u62 Z1520 62),(R u128 Z2913 128),(R (R Z5439 u32 32) u96 96)⟩,⟨Z590,(R u7 Z1997 7),Z3677,(R (R Z5647 u32 32) u96 96)⟩,⟨(R u65 Z854 65),Z2269,(R (R Z4897 u63 63) u127 127),(R (R Z7561 u44 44) u82 82)⟩,⟨Z1209,(R u121 Z2551 121),(R (R Z5236 u32 32) u96 96),Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u28 Z1291 28),Z2665,Z5293⟩,⟨Z467,(R u98 Z1756 98),Z3018,(R (R (R (R Z5520 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R Z650 u69 69),Z2072,Z3789,Z5761⟩,⟨Z973,(R u62 Z2358 62),(R (R Z4984 u32 32) u96 96),Z973⟩⟩,⟨⟨Z267,Z1387,(R u62 Z2774 62),(R (R (R (R Z5351 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z490,(R (R Z1816 u67 67) u100 100),(R u62 Z3193 62),(R (R Z5608 u32 32) u96 96)⟩,⟨(R u7 Z714 7),(R u121 Z2125 121),Z3859,(R (R Z5834 u63 63) u127 127)⟩,⟨Z1067,(R Z2448 u127 127),Z5042,Z1067⟩⟩,⟨⟨(R u71 Z322 71),Z1484,Z2863,(R (R Z5411 u63 63) u127 127)⟩,⟨(R u28 Z552 28),(R Z1919 u69 69),Z3548,(R (R Z5628 u32 32) u96 96)⟩,⟨Z791,Z2223,(R (R Z4755 u32 32) u96 96),(R Z7198 u44 44)⟩,⟨(R u71 Z1158 71),Z2507,(R (R Z5123 u32 32) u96 96),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1601 u96 96) u127 127),(R u128 Z2924 128),Z5456⟩,⟨(R Z597 u92 92),(R u71 Z2016 71),Z3712,Z5712⟩,⟨Z879,(R (R Z2289 u100 100) u124 124),(R (R Z4924 u32 32) u96 96),(R (R Z7628 u44 44) u52 52)⟩,⟨Z1221,(R (R Z2582 u52 52) u58 58),(R (R Z5240 u32 32) u96 96),Z1221⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z2705,(R (R Z5309 u63 63) u127 127)⟩,⟨Z476,(R (R u98 Z1760 98) u100 100),(R u57 Z3032 57),(R (R Z5565 u63 63) u127 127)⟩,⟨Z666,(R Z2081 u100 100),Z3806,Z5769⟩,⟨(R (R Z1017 u82 82) u92 92),(R u62 Z2365 62),(R (R Z4988 u32 32) u96 96),(R (R Z1017 u82 82) u92 92)⟩⟩,⟨⟨Z288,(R Z1391 u92 92),(R u62 Z2783 62),Z5377⟩,⟨Z520,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z3335,(R (R Z5612 u32 32) u96 96)⟩,⟨(R u71 Z740 71),(R (R (R Z2157 u34 34) u44 44) u58 58),Z3863,(R (R Z5865 u63 63) u127 127)⟩,⟨(R Z1074 u69 69),(R Z2453 u127 127),(R (R Z5055 u63 63) u127 127),(R Z1074 u69 69)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1496 u94 94) u125 125),(R Z2875 u127 127),(R (R Z5430 u63 63) u127 127)⟩,⟨Z573,(R Z1923 u69 69),Z3593,(R (R Z5635 u32 32) u96 96)⟩,⟨Z802,Z2234,(R (R Z4800 u32 32) u96 96),(R (R Z7407 u44 44) u82 82)⟩,⟨(R u71 Z1167 71),(R u121 Z2535 121),(R (R Z5195 u32 32) u96 96),(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z418 65),(R u98 (R u65 Z1689 65) 98),(R u57 Z2940 57),Z5470⟩,⟨Z626,(R u71 Z2022 71),Z3735,(R (R Z5724 u63 63) u127 127)⟩,⟨Z945,(R (R Z2294 u100 100) u124 124),(R (R Z4939 u32 32) u96 96),(R (R Z7844 u44 44) u52 52)⟩,⟨Z1235,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z5244 u32 32) u96 96),Z1235⟩⟩⟩,⟨⟨⟨Z141,Z1341,Z2740,(R (R Z5342 u32 32) u96 96)⟩,⟨Z480,Z1765,(R (R Z3069 u124 124) u127 127),(R (R Z5598 u32 32) u96 96)⟩,⟨Z683,(R u57 Z2089 57),Z3826,(R (R Z5785 u63 63) u127 127)⟩,⟨Z1023,Z2402,Z5006,Z1023⟩⟩,⟨⟨Z292,(R u60 (R u28 Z1403 28) 60),(R u62 Z2790 62),Z5382⟩,⟨Z529,Z1899,Z3382,(R (R Z5618 u32 32) u96 96)⟩,⟨(R u71 Z748 71),(R u98 Z2164 98),Z3875,(R Z6744 u44 44)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z2480 u44 44) u64 64),(R (R Z5089 u32 32) u96 96),(R (R Z1123 u82 82) u94 94)⟩⟩,⟨⟨(R u71 Z362 71),(R u62 Z1509 62),(R (R Z2900 u52 52) u64 64),(R (R Z5435 u32 32) u96 96)⟩,⟨Z579,(R u98 Z1957 98),Z3656,(R (R Z5640 u32 32) u96 96)⟩,⟨(R Z809 u96 96),Z2238,(R (R Z4831 u32 32) u96 96),(R (R Z7537 u52 52) u82 82)⟩,⟨(R u71 Z1174 71),(R u121 Z2544 121),Z5205,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z430 65),(R u65 Z1698 65),(R (R u57 Z2948 57) u58 58),(R (R Z5507 u63 63) u127 127)⟩,⟨Z632,(R u36 Z2041 36),Z3762,Z5733⟩,⟨Z952,Z2339,Z4955,Z952⟩,⟨(R u121 Z1270 121),(R Z2637 u52 52),Z5264,(R u121 Z1270 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15361 ok15361)
