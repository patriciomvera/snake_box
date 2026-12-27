import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s20967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 4832165916) (lf 57349) (lf 57349)) (node (lf 3288719403) (lf 139646433230932) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769369) (lf 891803991590617126) (lf 66526963769369) (lf 66526963769369)) (lf 3293467)) (node (node (lf 9887652990688889487364) (lf 6443040808) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015642742935) (lf 1071939183813967894) (lf 105015642742935) (lf 105015642742935)) (lf 128108608643271) (lf 3473761)) (node (node (lf 86871553228934) (lf 128655746220096) (lf 86871553228934) (lf 86871553228934)) (node (lf 5033730115) (lf 130851011412056) (lf 5033730115) (lf 5033730115)) (lf 69826572574827) (lf 126453166161948)) (node (node (lf 11476967587) (lf 1026920777310076982) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 1044916484390453268) (lf 6376005711) (lf 6376005711)) (lf 8121147479) (lf 136348770959446))) (node (node (node (lf 1335431) (lf 15435874332) (lf 1335431) (lf 1335431)) (node (lf 12819226791) (lf 1080990361923141718) (lf 12819226791) (lf 12819226791)) (node (lf 17047478478) (lf 8781650074967428808752) (lf 17047478478) (lf 17047478478)) (lf 3211569)) (node (node (lf 1433759) (lf 131948912263208) (lf 1433759) (lf 1433759)) (node (lf 12819259547) (lf 855774098281185316) (lf 12819259547) (lf 12819259547)) (lf 9076870067985174806694) (lf 3506539)) (node (node (lf 15944730714125) (lf 786516) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734143692805) (lf 7674512144379207122956) (lf 46734143692805) (lf 46734143692805)) (lf 132507192058031) (lf 11543085067)) (node (node (lf 125355869642914) (lf 9150639002936354357302) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 999881586957287446) (lf 16040845519) (lf 16040845519)) (lf 1693419988264484952) (lf 2684583960))) (node (node (node (lf 10000343173) (lf 125351037157404) (lf 10000343173) (lf 10000343173)) (node (lf 132503030849709) (lf 1144050653250650208) (lf 132503030849709) (lf 132503030849709)) (node (lf 7181492323) (lf 130854232637528) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 11879456905) (lf 11543412780) (lf 11879456905) (lf 11879456905)) (node (lf 12953575599) (lf 1071947979906990118) (lf 12953575599) (lf 12953575599)) (lf 66527500738601) (lf 3408249)) (node (node (lf 10805829783) (lf 15301640282) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 765688908372852748) (lf 44535120453701) (lf 44535120453701)) (lf 62129856913489) (lf 15704580202)) (node (node (lf 26940786663461) (lf 6040502344) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839167571) (lf 101165807894560) (lf 5839167571) (lf 5839167571)) (lf 140204310257855) (lf 688152))) (node (node (node (lf 79174032212100) (lf 688168) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466531) (lf 720657313366802452) (lf 1466531) (lf 1466531)) (node (lf 128108474425541) (lf 1071965570348023878) (lf 128108474425541) (lf 128108474425541)) (lf 3473749)) (node (node (lf 12013756563) (lf 12214501430) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 999903580008464446) (lf 1581121) (lf 1581121)) (lf 61030076604459) (lf 9060024331)) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (node (lf 15772278987) (lf 7231871355800711905300) (lf 15772278987) (lf 15772278987)) (lf 132506722107568) (lf 105562176553024)) (node (node (lf 1417261) (lf 1080990361923141704) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 8191210142822503530532) (lf 66526426882133) (lf 66526426882133)) (lf 3178765) (lf 126450682888216)))) (node (node (node (node (lf 286731) (lf 131948911853596) (lf 286731) (lf 286731)) (node (lf 3154468903) (lf 1080992560946430036) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275482) (lf 8781695105466144456742) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227941)) (node (node (lf 81605370723245044590002182) (lf 136347495497768) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925142) (lf 891797397742075930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 131407277777063) (lf 3391845)) (node (node (lf 18143619768341) (lf 688200) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 5534689831825006821388) (lf 14161584323) (lf 14161584323)) (lf 69826438324303) (lf 105562176487464)) (node (node (lf 12013854883) (lf 1116992771199664182) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 7010501420816051503126) (lf 7449731147) (lf 7449731147)) (lf 8523800631) (lf 136348770959456))) (node (node (node (lf 1597579) (lf 17046683676) (lf 1597579) (lf 1597579)) (node (lf 35737416622125) (lf 126450683084890) (lf 35737416622125) (lf 35737416622125)) (node (lf 139652943691934) (lf 107764488273988) (lf 139652943691934) (lf 139652943691934)) (lf 3424567)) (node (node (lf 1187857) (lf 1035953265466703912) (lf 1187857) (lf 1187857)) (node (lf 12752142490) (lf 999889286357303332) (lf 12752142490) (lf 12752142490)) (lf 57731273498697) (lf 3342703)) (node (node (lf 2214830093) (lf 16107044948) (lf 2214830093) (lf 2214830093)) (node (lf 15369543813) (lf 8781316788803793485836) (lf 15369543813) (lf 15369543813)) (lf 131407411994831) (lf 12886007872)) (node (node (lf 56627600613411) (lf 1116998268757803072) (lf 56627600613411) (lf 56627600613411)) (node (lf 62128917192783) (lf 999883785980543002) (lf 62128917192783) (lf 62128917192783)) (lf 136905775456441) (lf 131948911755288))) (node (node (node (lf 11074183301) (lf 136347495694364) (lf 11074183301) (lf 11074183301)) (node (lf 132503030833297) (lf 9150666049822886068324) (lf 132503030833297) (lf 132503030833297)) (node (lf 15369789603) (lf 7674737355146901635140) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 14027202705) (lf 125355869110316) (lf 14027202705) (lf 14027202705)) (node (lf 106115691372703) (lf 101166882029616) (lf 106115691372703) (lf 106115691372703)) (lf 62129453998121) (lf 3506553)) (node (node (lf 12819095707) (lf 16643981402) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 8781587004781436207116) (lf 57729796874311) (lf 57729796874311)) (lf 1657386792662138960) (lf 16107044875)) (node (node (lf 10920940892388331929636) (lf 139646433149000) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 48933972254741) (lf 882793493800976416) (lf 48933972254741) (lf 48933972254741)) (lf 140204243140798) (lf 15301640216))) (node (node (node (lf 9664798852) (lf 15301640232) (lf 9664798852) (lf 9664798852)) (node (lf 11437512784544503578662) (lf 1044916486538067988) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 127558718603460) (lf 8781650092559614853200) (lf 127558718603460) (lf 127558718603460)) (lf 3424599)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477601) (lf 1044942874817134660) (lf 4362477601) (lf 4362477601)) (lf 1630361895557480490) (lf 9060286488)) (node (node (lf 87046201075363972919820304) (lf 139653412798566) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1712331) (lf 792714904183635988) (lf 1712331) (lf 1712331)) (lf 811059) (lf 1080969472745799744)) (node (node (lf 24741897609229) (lf 1144042956669141064) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348761) (lf 828755801064947750) (lf 53332287348761) (lf 53332287348761)) (lf 3326221) (lf 6443139096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449600047) (lf 136347495645270) (lf 7449600047) (lf 7449600047)) (node (lf 53332690034775) (lf 936849889374634032) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 1433745) (lf 125351037141032) (lf 1433745) (lf 1433745)) (node (lf 136902151184567) (lf 101165808287776) (lf 136902151184567) (lf 136902151184567)) (lf 135805726941383) (lf 3359079)) (node (node (lf 1261056276323049492) (lf 15301640264) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 15235342531) (lf 6124985642184786214924) (lf 15235342531) (lf 15235342531)) (lf 110621361578709332299202606) (lf 6442778635)) (node (node (lf 55528088969251) (lf 100062001283126) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027448519) (lf 7231916392896497319958) (lf 14027448519) (lf 14027448519)) (lf 17114800375) (lf 1053968765970890854))) (node (node (node (lf 7158066364012550996100) (lf 105558888153116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62126769446957) (lf 1144050653250650202) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287299617) (lf 108863999901766) (lf 53332287299617) (lf 53332287299617)) (lf 3277119)) (node (node (lf 3288604689) (lf 1080990361923141672) (lf 3288604689) (lf 3288604689)) (node (lf 532525) (lf 792724803009511462) (lf 532525) (lf 532525)) (lf 62129454243881) (lf 3457393)) (node (node (lf 4228128799) (lf 786518) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 693631314334793740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203773452463) (lf 688139)) (node (node (lf 88858040197222780681601030) (lf 1080969471202164800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396644407632502259728) (lf 747685504979615776) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16712007864) (lf 4832165912))) (node (node (node (lf 188423) (lf 94562832187432) (lf 188423) (lf 188423)) (node (lf 1080961229026328720) (lf 720652915320291340) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15772442819) (lf 8191291225207982391364) (lf 15772442819) (lf 15772442819)) (lf 3211601)) (node (node (lf 5570224147) (lf 136350985551916) (lf 5570224147) (lf 5570224147)) (node (lf 12819292335) (lf 1044931879700856880) (lf 12819292335) (lf 12819292335)) (lf 136905372803303) (lf 3416479)) (node (node (lf 14966841503) (lf 15704342624) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745221) (lf 828750302298767380) (lf 57730333745221) (lf 57730333745221)) (lf 132507192074449) (lf 100064618414134)) (node (node (lf 10994466657705893576714) (lf 125351037239368) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1531272257522401300) (lf 828753601907441700) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227907) (lf 16643981336))) (node (node (node (lf 352267) (lf 16643981352) (lf 352267) (lf 352267)) (node (lf 105015777091751) (lf 765694409152217110) (lf 105015777091751) (lf 105015777091751)) (lf 1892455) (lf 3440987)) (node (node (lf 10000416900) (lf 139650191573046) (lf 10000416900) (lf 10000416900)) (node (lf 106115288670369) (lf 999907978054975558) (lf 106115288670369) (lf 106115288670369)) (lf 129207851638955) (lf 126453166161944)) (node (node (lf 105563922088080) (lf 136355548954736) (lf 105563922088080) (lf 105563922088080)) (node (lf 1663117) (lf 1044936278552674324) (lf 1663117) (lf 1663117)) (lf 2023603) (lf 126453166161992)) (node (node (lf 97318390292621) (lf 128649974693972) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287332425) (lf 891813892429758502) (lf 53332287332425) (lf 53332287332425)) (lf 3293455) (lf 126450683002904)))) (node (node (node (node (lf 1335429) (lf 704540) (lf 1335429) (lf 1335429)) (node (lf 16040468655) (lf 131948912312406) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701855) (lf 936845485422542896) (lf 69825498701855) (lf 69825498701855)) (lf 3195179)) (node (node (lf 1695883) (lf 126450683002920) (lf 1695883) (lf 1695883)) (node (lf 16644513974) (lf 747687707224096804) (lf 16644513974) (lf 16644513974)) (lf 9076870068535266394278) (lf 3359083)) (node (node (lf 86871821664394) (lf 16643981384) (lf 86871821664394) (lf 86871821664394)) (node (lf 1613893) (lf 7010429357724455305228) (lf 1613893) (lf 1613893)) (lf 132507192090831) (lf 131948911853575)) (node (node (lf 10773348923200854310916) (lf 1116992771199811638) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966972619) (lf 936849887629803542) (lf 14966972619) (lf 14966972619)) (lf 17114783927) (lf 1117019160754192486))) (node (node (node (lf 4630618117) (lf 1116998268757737500) (lf 4630618117) (lf 4630618117)) (node (lf 91882494582086001678942224) (lf 1117019159478976608) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1585320401054597152) (lf 114361558040656) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195205)) (node (node (lf 10805715085) (lf 1144046255204073512) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956087) (lf 909818393321357350) (lf 69823350956087) (lf 69823350956087)) (lf 66528037642341) (lf 3391859)) (node (node (lf 4228112407) (lf 16107044950) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 738667310608580620) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9372026984762365821102) (lf 786439)) (node (node (lf 1035923583015338118) (lf 5772050504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174948559) (lf 7674638256163890004000) (lf 16174948559) (lf 16174948559)) (lf 1720444884563640382) (lf 94562832187416))) (node (node (node (lf 1237127) (lf 1144008871808172072) (lf 1237127) (lf 1237127)) (node (lf 3691405331) (lf 891789701160681484) (lf 3691405331) (lf 3691405331)) (node (lf 57731139018789) (lf 8781650085962545086532) (lf 57731139018789) (lf 57731139018789)) (lf 3342673)) (node (node (lf 14161191059) (lf 9150449846254446313516) (lf 14161191059) (lf 14161191059)) (node (lf 17114325151) (lf 12349145176) (lf 17114325151) (lf 17114325151)) (lf 136355080093924) (lf 3441023)) (node (node (lf 53328528793625) (lf 126459138850916) (lf 53328528793625) (lf 53328528793625)) (node (lf 1663051) (lf 7010501419716539875348) (lf 1663051) (lf 1663051)) (lf 132507124957392) (lf 1026920777309929483)) (node (node (lf 15772000427) (lf 1035953265466703944) (lf 15772000427) (lf 15772000427)) (node (lf 103367511432038939215151174) (lf 855785095276511268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3482023) (lf 5637734424))) (node (node (node (lf 1400971) (lf 105559559241768) (lf 1400971) (lf 1400971)) (node (lf 135802102669463) (lf 936831194992607254) (lf 135802102669463) (lf 135802102669463)) (lf 61029808136231) (lf 3318163)) (node (node (lf 47832447000599) (lf 12885639232) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115624206496) (lf 114358336815184) (lf 106115624206496) (lf 106115624206496)) (lf 129207784521898) (lf 229383)) (node (node (lf 2617548835) (lf 9150449851752004452406) (lf 2617548835) (lf 2617548835)) (node (lf 1613965) (lf 8191291198819703324692) (lf 1613965) (lf 1613965)) (lf 135255098540210) (lf 126452897726550)) (node (node (lf 96768634470540) (lf 126450683084884) (lf 96768634470540) (lf 96768634470540)) (node (lf 48933972287513) (lf 999900283486847014) (lf 48933972287513) (lf 48933972287513)) (lf 3211543) (lf 136347495694360))))) (node (node (node (node (node (lf 286727) (lf 6442778652) (lf 286727) (lf 286727)) (node (lf 3288719399) (lf 1053968763756265556) (lf 3288719399) (lf 3288719399)) (node (lf 66526426767385) (lf 936839987864404006) (lf 66526426767385) (lf 66526426767385)) (lf 3211553)) (node (node (lf 9887652997286160605194) (lf 125351037042728) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 135802505322647) (lf 720660611901685786) (lf 135802505322647) (lf 135802505322647)) (lf 128108608643239) (lf 3490145)) (node (node (lf 100065692762246) (lf 131954281152576) (lf 100065692762246) (lf 100065692762246)) (node (lf 5033746499) (lf 1044957168468295774) (lf 5033746499) (lf 5033746499)) (lf 69826572574823) (lf 94567328481320)) (node (node (lf 12013838499) (lf 1035927976699035702) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 1071938082557329428) (lf 7449747535) (lf 7449747535)) (lf 8121147447) (lf 136348770959450))) (node (node (node (lf 1597575) (lf 15704342556) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 1117019159478976598) (lf 16040452263) (lf 16040452263)) (node (lf 14966964382) (lf 882809992917844030) (lf 14966964382) (lf 14966964382)) (lf 3244337)) (node (node (lf 1695903) (lf 136347495645224) (lf 1695903) (lf 1695903)) (node (lf 12819194011) (lf 891802895300214820) (lf 12819194011) (lf 12819194011)) (lf 1908841) (lf 3244399)) (node (node (lf 1946378261) (lf 15301640276) (lf 1946378261) (lf 1946378261)) (node (lf 11953868501719538221060) (lf 666609716570521612) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 140203907735759) (lf 1116987274916986924)) (node (node (lf 125355399856260) (lf 9372026953419035902006) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781650092566125297862) (lf 720660608680460314) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 206716307161192) (lf 229400))) (node (node (node (lf 11074084997) (lf 136347495612444) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607919) (lf 8855473108646722584676) (lf 132504104607919) (lf 132504104607919)) (node (lf 15504023779) (lf 1044957171689521246) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 14026940553) (lf 11543429164) (lf 14026940553) (lf 14026940553)) (node (lf 12953575583) (lf 792727002032767018) (lf 12953575583) (lf 12953575583)) (lf 57731139051561) (lf 3424633)) (node (node (lf 12819112095) (lf 15435874394) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 792710506137124876) (lf 48933166964805) (lf 48933166964805)) (lf 62129856913457) (lf 15704342539)) (node (node (lf 57727112241189) (lf 6443155528) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107603027) (lf 999900283084193824) (lf 6107603027) (lf 6107603027)) (lf 140203773386943) (lf 704536))) (node (node (node (lf 79174032212100) (lf 704552) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466515) (lf 747678911131074580) (lf 1466515) (lf 1466515)) (node (lf 128108474425509) (lf 8781650087062056714310) (lf 128108474425509) (lf 128108474425509)) (lf 3490133)) (node (node (lf 14161240211) (lf 12214517814) (lf 14161240211) (lf 14161240211)) (node (lf 4362592305) (lf 891820487486259268) (lf 4362592305) (lf 4362592305)) (lf 1630363545429098570) (lf 126452897726475)) (node (node (lf 53330676293657) (lf 128658296356966) (lf 53330676293657) (lf 53330676293657)) (node (lf 15772246211) (lf 7674593213570546450452) (lf 15772246211) (lf 15772246211)) (lf 974947) (lf 105562176667712)) (node (node (lf 26941055131685) (lf 1117019159478976584) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106603545) (lf 8191246171619522560036) (lf 48934106603545) (lf 48934106603545)) (lf 3195149) (lf 131948912115736)))) (node (node (node (node (lf 548875) (lf 136347495235612) (lf 548875) (lf 548875)) (node (lf 7449468971) (lf 1144042956669141076) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224209946) (lf 792726998811541546) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162407)) (node (node (lf 1187979) (lf 139646433034280) (lf 1187979) (lf 1187979)) (node (lf 9076626847213796245654) (lf 738678308946083872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135805324288199) (lf 3424613)) (node (node (lf 48929945346069) (lf 704584) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235326147) (lf 5682263784414951669772) (lf 15235326147) (lf 15235326147)) (lf 69826438324271) (lf 9328721960)) (node (node (lf 15235080355) (lf 1144014369366540342) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 8191093041535610290198) (lf 7449731143) (lf 7449731143)) (lf 7986798679) (lf 139646433230859))) (node (node (node (lf 1335443) (lf 864791188308672540) (lf 1335443) (lf 1335443)) (node (lf 62125695688745) (lf 136347495694426) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332690018385) (lf 999906881764573252) (lf 53332690018385) (lf 53332690018385)) (lf 3473719)) (node (node (lf 2214731789) (lf 1080989262411497512) (lf 2214731789) (lf 2214731789)) (node (lf 12752076954) (lf 1044925282631090212) (lf 12752076954) (lf 12752076954)) (lf 57731273498665) (lf 3375473)) (node (node (lf 1946329101) (lf 16643981396) (lf 1946329101) (lf 1946329101)) (node (lf 125357547602052) (lf 6493929530858903093260) (lf 125357547602052) (lf 125357547602052)) (lf 131407411994799) (lf 12885426187)) (node (node (lf 56628003282983) (lf 1116998268757901376) (lf 56628003282983) (lf 56628003282983)) (node (lf 62128917192777) (lf 7010501426313609642016) (lf 62128917192777) (lf 62128917192777)) (lf 16712122600) (lf 136347495137304))) (node (node (node (lf 13221666949) (lf 1035953265466703900) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607889) (lf 9150666050922397696102) (lf 132504104607889) (lf 132504104607889)) (node (lf 15772475619) (lf 891820484265033796) (lf 15772475619) (lf 15772475619)) (lf 3244363)) (node (node (lf 7674638256168252833928) (lf 126455380754476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 140200686117047) (lf 882802293115224112) (lf 140200686117047) (lf 140200686117047)) (lf 66527500509225) (lf 3539321)) (node (node (lf 14966579355) (lf 17046683738) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745223) (lf 999876089399148556) (lf 57730333745223) (lf 57730333745223)) (lf 1657386792662138928) (lf 16643981323)) (node (node (lf 1333122667058085924) (lf 6443188296) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1531272257522516036) (lf 8191237162221244547104) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 140203706269886) (lf 15435874328))) (node (node (node (lf 1138699) (lf 15435874344) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578646) (lf 720658412878430230) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 127558718603428) (lf 1071984262045827160) (lf 127558718603428) (lf 127558718603428)) (lf 3490135)) (node (node (lf 10182981046450943836164) (lf 128655075131446) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691389105) (lf 909835985507401798) (lf 106115691389105) (lf 106115691389105)) (lf 13355938164155175485482) (lf 9060401176)) (node (node (lf 105563922088080) (lf 131957099724906) (lf 105563922088080) (lf 105563922088080)) (node (lf 14027415693) (lf 8781442893991406600212) (lf 14027415693) (lf 14027415693)) (lf 1666396739890462770) (lf 9060401224)) (node (node (lf 3288703013) (lf 1144046255204073544) (lf 3288703013) (lf 3288703013)) (node (lf 66526426882121) (lf 828759099599880230) (lf 66526426882121) (lf 66526426882121)) (lf 3162383) (lf 136347495596056)))) (node (node (node (node (lf 1106053) (lf 12885426204) (lf 1106053) (lf 1106053)) (node (lf 11879702699) (lf 125351037239382) (lf 11879702699) (lf 11879702699)) (node (lf 69825498701915) (lf 101166881636400) (lf 69825498701915) (lf 69825498701915)) (lf 3326247)) (node (node (lf 1695889) (lf 131948912214056) (lf 1695889) (lf 1695889)) (node (lf 12886417590) (lf 87970057748512) (lf 12886417590) (lf 12886417590)) (lf 135805726941351) (lf 3408231)) (node (node (lf 1269787) (lf 15435874376) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 6272559594774731063308) (lf 14161633475) (lf 14161633475)) (lf 110621361574202983892762670) (lf 125351036780555)) (node (node (lf 55528357404707) (lf 1035927976699150390) (lf 55528357404707) (lf 55528357404707)) (node (lf 14966989007) (lf 7305703369191469744150) (lf 14966989007) (lf 14966989007)) (lf 16712130791) (lf 1080990363466727526))) (node (node (node (lf 1089541) (lf 1026926274868150300) (lf 1089541) (lf 1089541)) (node (lf 62126769446953) (lf 1035953265466703968) (lf 62126769446953) (lf 62126769446953)) (node (lf 1585320401457315920) (lf 999907981276201030) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309887)) (node (node (lf 5436088337) (lf 1117019159478976552) (lf 5436088337) (lf 5436088337)) (node (lf 532509) (lf 101166210940966) (lf 532509) (lf 532509)) (lf 66527500755017) (lf 3482023)) (node (node (lf 6375612447) (lf 15301640278) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 8191048000041778364428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9372026984762366017742) (lf 1138772)) (node (node (lf 88859811084653856798556166) (lf 1116998268757999680) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716465226540187664) (lf 828759099197227040) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2089087) (lf 6442778648))) (node (node (node (lf 319495) (lf 94563771711528) (lf 319495) (lf 319495)) (node (lf 1080969475564880016) (lf 738667313829806092) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15772442787) (lf 8560226106682844512324) (lf 15772442787) (lf 15772442787)) (lf 3244369)) (node (node (lf 10134659219) (lf 139649520484396) (lf 10134659219) (lf 10134659219)) (node (lf 12819292319) (lf 107764488667204) (lf 12819292319) (lf 12819292319)) (lf 136905372803301) (lf 3359103)) (node (node (lf 8191210140627843104918) (lf 16107044960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333810761) (lf 7674566191972782178324) (lf 57730333810761) (lf 57730333810761)) (lf 132507192074417) (lf 100064618528822)) (node (node (lf 11745468587) (lf 128649974775880) (lf 11745468587) (lf 11745468587)) (node (lf 52232775721031) (lf 8191102056431446442020) (lf 52232775721031) (lf 52232775721031)) (lf 3318163) (lf 17046683672))) (node (node (node (lf 614411) (lf 17046683688) (lf 614411) (lf 614411)) (node (lf 105015777091735) (lf 101165137199126) (lf 105015777091735) (lf 105015777091735)) (lf 61029942616135) (lf 3473755)) (node (node (lf 10000416900) (lf 12885491776) (lf 10000416900) (lf 10000416900)) (node (lf 869299194036617376) (lf 1044943974328762438) (lf 869299194036617376) (lf 869299194036617376)) (lf 130857656139978) (lf 131950455947288)) (node (node (lf 105563922088080) (lf 139654083887216) (lf 105563922088080) (lf 105563922088080)) (node (lf 1712325) (lf 8781505944386189901844) (lf 1712325) (lf 1712325)) (lf 1859795) (lf 139646433034251)) (node (node (lf 95119232770189) (lf 131948912230484) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769429) (lf 909828290939273254) (lf 66526963769429) (lf 66526963769429)) (lf 3326223) (lf 6443188248)))) (node (node (node (node (lf 1597573) (lf 737308) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 136347495694422) (lf 11745452199) (lf 11745452199)) (node (lf 69825364451415) (lf 999895880608448560) (lf 69825364451415) (lf 69825364451415)) (lf 3244331)) (node (node (lf 1302663) (lf 131948912230440) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 765702105733611556) (lf 136352328261814) (lf 136352328261814)) (lf 8781695141208057757862) (lf 3391851)) (node (node (lf 18143888236565) (lf 17046683720) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734143692867) (lf 7231790286609372577804) (lf 46734143692867) (lf 46734143692867)) (lf 132507192090799) (lf 131948911853579)) (node (node (lf 125905692565667) (lf 1116992771199860790) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 101165136805910) (lf 16040714443) (lf 16040714443)) (lf 16577781943) (lf 1117021359777448042))) (node (node (node (lf 4630683653) (lf 6443040796) (lf 4630683653) (lf 4630683653)) (node (lf 91882494649641645491191824) (lf 1144040757645852768) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1859683) (lf 1044949475108126800) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 11879456909) (lf 100067101294636) (lf 11879456909) (lf 11879456909)) (node (lf 11732417495893667069982) (lf 91268592631846) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 62129454227529) (lf 3424627)) (node (node (lf 6375596055) (lf 16643981398) (lf 6375596055) (lf 6375596055)) (node (lf 126457193447558) (lf 8781388846397831544844) (lf 126457193447558) (lf 126457193447558)) (lf 9372026984762097385646) (lf 786443)) (node (node (lf 1035927981061849222) (lf 6443139144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174948497) (lf 792721501253402656) (lf 16174948497) (lf 16174948497)) (lf 1720444884563509310) (lf 12214255640))) (node (node (node (lf 1368199) (lf 12214255656) (lf 1368199) (lf 1368199)) (node (lf 1499315) (lf 76974941470732) (lf 1499315) (lf 1499315)) (node (lf 1603338648727339076) (lf 936857580050448454) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375445)) (node (node (lf 10403111059) (lf 1080958476085805100) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833775) (lf 127555697967208) (lf 140200551833775) (lf 140200551833775)) (lf 136355549880550) (lf 3473791)) (node (node (lf 35736342732825) (lf 128658162139236) (lf 35736342732825) (lf 35736342732825)) (node (lf 12175256455500754599946) (lf 738671708655091732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 132507124957360) (lf 1035927978913873974)) (node (node (lf 15772016811) (lf 1117018059967332424) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038939215151126) (lf 101166076330020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3514795) (lf 5771952152))) (node (node (node (lf 1663115) (lf 1026926274868150312) (lf 1663115) (lf 1663115)) (node (lf 105015642841255) (lf 82472499609622) (lf 105015642841255) (lf 105015642841255)) (lf 108203214782563847118798918) (lf 3375457)) (node (node (lf 84022336846697872777953286) (lf 12885688384) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115221553312) (lf 1044949471886901328) (lf 106115221553312) (lf 106115221553312)) (lf 1071985919098699946) (lf 1105948)) (node (node (lf 2885984291) (lf 9371810780636921724982) (lf 2885984291) (lf 2885984291)) (node (lf 114362766885004) (lf 8560226080294565445652) (lf 114362766885004) (lf 114362766885004)) (lf 2023543) (lf 126453166162006)) (node (node (lf 95119165653132) (lf 128649974775892) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526426865689) (lf 1044936279760633894) (lf 66526426865689) (lf 66526426865689)) (lf 3227927) (lf 1080990361923141656))))) (node (node (node (node (node (lf 548871) (lf 125351036780572) (lf 548871) (lf 548871)) (node (lf 4228259887) (lf 1080990361923141716) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 999890383050309670) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 11611021453) (lf 126450682888232) (lf 11611021453) (lf 11611021453)) (node (lf 7010591510958326464662) (lf 747682209665957914) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135805726957799) (lf 3514795)) (node (node (lf 100066162565254) (lf 136352327729216) (lf 100066162565254) (lf 100066162565254)) (node (lf 13356277955) (lf 1071978766232567902) (lf 13356277955) (lf 13356277955)) (lf 69826572574799) (lf 100064618266664)) (node (node (lf 15235063971) (lf 1053942375476953142) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 6125039690877872898070) (lf 5302214727) (lf 5302214727)) (lf 8523800679) (lf 126452897726560))) (node (node (node (lf 1204363) (lf 16107044892) (lf 1204363) (lf 1204363)) (node (lf 16040583343) (lf 1144050653250650198) (lf 16040583343) (lf 16040583343)) (node (lf 17047478430) (lf 104465953390654) (lf 17047478430) (lf 17047478430)) (lf 3309873)) (node (node (lf 1695919) (lf 131948912312360) (lf 1695919) (lf 1695919)) (node (lf 12013887643) (lf 936838891574001700) (lf 12013887643) (lf 12013887643)) (lf 62129454243941) (lf 3285391)) (node (node (lf 18143888187405) (lf 15435874388) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 8191020978444014092300) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140203907735727) (lf 12214919222)) (node (node (lf 125355869642884) (lf 9372062982216054931510) (lf 125355869642884) (lf 125355869642884)) (node (lf 1712209) (lf 828753601236353050) (lf 1712209) (lf 1712209)) (lf 206716307161176) (lf 4832067608))) (node (node (node (lf 13221568645) (lf 126450683084828) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766673) (lf 9150621013826612281444) (lf 106114751766673) (lf 106114751766673)) (node (lf 15772459235) (lf 1071978769453793374) (lf 15772459235) (lf 15772459235)) (lf 3457353)) (node (node (lf 11879587985) (lf 11543461932) (lf 11879587985) (lf 11879587985)) (node (lf 17114341567) (lf 891806193835098154) (lf 17114341567) (lf 17114341567)) (lf 66528037642313) (lf 3449251)) (node (node (lf 14966595743) (lf 15704342618) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 8781442889593360089100) (lf 57729259987013) (lf 57729259987013)) (lf 62129856716849) (lf 15704612970)) (node (node (lf 57727649128487) (lf 125351037157448) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107619411) (lf 1044936279357980704) (lf 6107619411) (lf 6107619411)) (lf 140204243271902) (lf 737304))) (node (node (node (lf 9195012228) (lf 737320) (lf 9195012228) (lf 9195012228)) (node (lf 1499191) (lf 101165002981396) (lf 1499191) (lf 1499191)) (node (lf 125909316706469) (lf 1044949469739286608) (lf 125909316706469) (lf 125909316706469)) (lf 3359063)) (node (node (lf 7748434236364146507923) (lf 12214599734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592289) (lf 936856483760046148) (lf 4362592289) (lf 4362592289)) (lf 1630363545429098538) (lf 9060024344)) (node (node (lf 87045020344130017658339344) (lf 131956831289446) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1053955576127045770) (lf 747678907909849108) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 974931) (lf 105562176749632)) (node (node (lf 26941055131661) (lf 1144040757645852744) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348809) (lf 8191291207615796346916) (lf 53332287348809) (lf 53332287348809)) (lf 3244301) (lf 139646433034264)))) (node (node (node (node (lf 548883) (lf 11543085084) (lf 548883) (lf 548883)) (node (lf 4228243495) (lf 1144046255204073556) (lf 4228243495) (lf 4228243495)) (node (lf 1558295504352788506) (lf 882806693846089776) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211559)) (node (node (lf 1187975) (lf 5772050472) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651826838) (lf 747685508200841248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 128108608413863) (lf 3457381)) (node (node (lf 48930482233367) (lf 737352) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624729795) (lf 5903624713299868942348) (lf 13624729795) (lf 13624729795)) (lf 110620845065368920025317422) (lf 9060401192)) (node (node (lf 15235113123) (lf 100062001266742) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 8781388851895389683734) (lf 7449862223) (lf 7449862223)) (lf 7986798647) (lf 1035953267949748324))) (node (node (node (lf 1597587) (lf 1116992771199516700) (lf 1597587) (lf 1597587)) (node (lf 35737416605737) (lf 1144039658134208602) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690018337) (lf 1044942878038360132) (lf 53332690018337) (lf 53332690018337)) (lf 3522871)) (node (node (lf 3288473613) (lf 1117018059967332392) (lf 3288473613) (lf 3288473613)) (node (lf 11946770586) (lf 1071946880395362340) (lf 11946770586) (lf 11946770586)) (lf 66528037642343) (lf 3408241)) (node (node (lf 2214846491) (lf 17046683732) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 5903651734897633214476) (lf 47834058006599) (lf 47834058006599)) (lf 140203773485263) (lf 1105992)) (node (node (lf 56628540153895) (lf 1080969471202082880) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750363153) (lf 8781388857392947822624) (lf 53331750363153) (lf 53331750363153)) (lf 136905708339384) (lf 327704))) (node (node (node (lf 13221798021) (lf 1080990361923141660) (lf 13221798021) (lf 13221798021)) (node (lf 864788446912544912) (lf 666609719791747084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15504007363) (lf 8560181070686570725444) (lf 15504007363) (lf 15504007363)) (lf 3342667)) (node (node (lf 1543675923) (lf 128654404042796) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117039) (lf 891809492369981488) (lf 140200686117039) (lf 140200686117039)) (lf 132506789404901) (lf 3187075)) (node (node (lf 12819095703) (lf 15301640288) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 675621313871790100) (lf 48933703852101) (lf 48933703852101)) (lf 13577312605488242360368) (lf 16644137080)) (node (node (lf 1333122667527872548) (lf 125351037190216) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 1531272257522515988) (lf 8191246169420499304480) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1148553160883421374) (lf 15704342552))) (node (node (node (lf 106507) (lf 15704342568) (lf 106507) (lf 106507)) (node (lf 101717107957927) (lf 738672811387944982) (lf 101717107957927) (lf 101717107957927)) (lf 125909249589412) (lf 3359067)) (node (node (lf 10000416900) (lf 131953610063926) (lf 10000416900) (lf 10000416900)) (node (lf 106115691389089) (lf 936857583271673926) (lf 106115691389089) (lf 106115691389089)) (lf 131407411962027) (lf 9060483096)) (node (node (lf 10805821584) (lf 136355146301546) (lf 10805821584) (lf 10805821584)) (node (lf 1663173) (lf 936849887495585812) (lf 1663173) (lf 1663173)) (lf 2023651) (lf 9060483144)) (node (node (lf 26941055082509) (lf 6040502356) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106505241) (lf 855785095410728998) (lf 48934106505241) (lf 48934106505241)) (lf 3244303) (lf 6040502296)))) (node (node (node (node (lf 1138821) (lf 589852) (lf 1138821) (lf 1138821)) (node (lf 11879702695) (lf 126450683084886) (lf 11879702695) (lf 11879702695)) (node (lf 69825498701911) (lf 999900284157935664) (lf 69825498701911) (lf 69825498701911)) (lf 3424553)) (node (node (lf 1302667) (lf 136347495596072) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 999887087334047776) (lf 136352328261814) (lf 136352328261814)) (lf 131407143297191) (lf 3424615)) (node (node (lf 10404098780955983101962) (lf 15704342600) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235375299) (lf 6493920523659648335884) (lf 15235375299) (lf 15235375299)) (lf 132507192090855) (lf 125353654517800)) (node (node (lf 55528357437477) (lf 1116992771199778870) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040730831) (lf 7674638250666331865110) (lf 16040730831) (lf 16040730831)) (lf 16712130743) (lf 1080990363735162982))) (node (node (node (lf 1409392645) (lf 1035933474257109020) (lf 1409392645) (lf 1409392645)) (node (lf 62125695639569) (lf 1144039658134208608) (lf 62125695639569) (lf 62125695639569)) (node (lf 1585320401457315872) (lf 1044943977549987910) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326271)) (node (node (lf 5436219409) (lf 1144040757645852712) (lf 5436219409) (lf 5436219409)) (node (lf 368669) (lf 882796795557085222) (lf 368669) (lf 368669)) (lf 66527500754985) (lf 3506545)) (node (node (lf 2080595991) (lf 15435874390) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 6493974566855176880140) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9372026984762366017710) (lf 737291)) (node (node (lf 127005875298467) (lf 9150620994035402981440) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396716473473078771728) (lf 7231916398394055458848) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 69826438225983) (lf 131948911853592))) (node (node (node (lf 581639) (lf 94564442800168) (lf 581639) (lf 581639)) (node (lf 1080969475564863632) (lf 765688911594078220) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8634112179769926238370) (lf 999906875724726340) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260753)) (node (node (lf 10403094675) (lf 819749695013699628) (lf 10403094675) (lf 10403094675)) (node (lf 17114325175) (lf 108864000294982) (lf 17114325175) (lf 17114325175)) (lf 1117024664621465828) (lf 3383707)) (node (node (lf 1318945) (lf 16643981408) (lf 1318945) (lf 1318945)) (node (lf 12101532535098593321030) (lf 720657310145576980) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 132507191877809) (lf 100061329932299)) (node (node (lf 11611234467) (lf 136347495694408) (lf 11611234467) (lf 11611234467)) (node (lf 48934106488855) (lf 765702102512386084) (lf 48934106488855) (lf 48934106488855)) (lf 3326211) (lf 1080969471201902616))) (node (node (node (lf 1155211) (lf 105557948629032) (lf 1155211) (lf 1155211)) (node (lf 135802505339063) (lf 882787999464062998) (lf 135802505339063) (lf 135802505339063)) (lf 61029942616103) (lf 3490139)) (node (node (lf 1220740) (lf 12885590080) (lf 1220740) (lf 1220740)) (node (lf 106115624272048) (lf 1071965572093034566) (lf 106115624272048) (lf 106115624272048)) (lf 130857656139946) (lf 131948911722507)) (node (node (lf 12886220944) (lf 139654620758136) (lf 12886220944) (lf 12886220944)) (node (lf 14027366541) (lf 882786896731209748) (lf 14027366541) (lf 14027366541)) (lf 1859763) (lf 131950455947348)) (node (node (lf 97318390243469) (lf 136347495612500) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332377) (lf 936849888703545382) (lf 53332287332377) (lf 53332287332377)) (lf 3227925) (lf 126450683084824)))) (node (node (node (node (lf 1138823) (lf 786460) (lf 1138823) (lf 1138823)) (node (lf 12819226795) (lf 1035953265466703958) (lf 12819226795) (lf 12819226795)) (node (lf 69825364451407) (lf 1044931877553242160) (lf 69825364451407) (lf 69825364451407)) (lf 3309867)) (node (node (lf 1433735) (lf 136347495612456) (lf 1433735) (lf 1433735)) (node (lf 16644571321) (lf 792723703497883684) (lf 16644571321) (lf 16644571321)) (lf 9076843046387410583718) (lf 3441003)) (node (node (lf 18143888236557) (lf 704596) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 7305577262904345001996) (lf 55531042021443) (lf 55531042021443)) (lf 140203907735783) (lf 139646432772107)) (node (node (lf 125905692565637) (lf 9150620988537844842550) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972615) (lf 999900282413105174) (lf 14966972615) (lf 14966972615)) (lf 1144050661371723958) (lf 1117024658043895920))) (node (node (node (lf 4630814725) (lf 136347495497756) (lf 4630814725) (lf 4630814725)) (node (lf 91882494649641645491159056) (lf 1080992560946430048) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6913040483) (lf 122058139484248) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 14026940557) (lf 105564659515436) (lf 14026940557) (lf 14026940557)) (node (lf 11732696719070564040734) (lf 999890385868931110) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 62129454227497) (lf 3252619)) (node (node (lf 6375858207) (lf 17046683734) (lf 6375858207) (lf 6375858207)) (node (lf 126457663250566) (lf 828753600296828940) (lf 126457663250566) (lf 126457663250566)) (lf 9372022478413690945710) (lf 1138784)) (node (node (lf 1035927981531652230) (lf 125351037141064) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131955422773392) (lf 855785095008075808) (lf 131955422773392) (lf 131955422773392)) (lf 140204310388959) (lf 12885426200))) (node (node (node (lf 1630343) (lf 12885426216) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 675621317093015572) (lf 12282388643) (lf 12282388643)) (node (lf 1603338648727339044) (lf 8560226107782356140102) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391829)) (node (node (lf 12013723795) (lf 105565330604086) (lf 12013723795) (lf 12013723795)) (node (lf 140200551833759) (lf 130854232850542) (lf 140200551833759) (lf 140200551833759)) (lf 136355549880548) (lf 3506559)) (node (node (lf 53328528777241) (lf 131956697071716) (lf 53328528777241) (lf 53328528777241)) (node (lf 12175328513094792527882) (lf 8781388850795878055956) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507124760752) (lf 1035927979182309430)) (node (node (lf 15771984035) (lf 1144039658134208584) (lf 15771984035) (lf 15771984035)) (node (lf 53332287348821) (lf 1044936279626416164) (lf 53332287348821) (lf 53332287348821)) (lf 3547567) (lf 6443040792))) (node (node (node (lf 80999653353768227677749252) (lf 1116998268757737512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642841239) (lf 999881589775908886) (lf 105015642841239) (lf 105015642841239)) (lf 108203214782563847118798886) (lf 3408225)) (node (node (lf 84023517438318590189256710) (lf 125357211287616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1597507) (lf 122054918258776) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 229387)) (node (node (lf 2886000675) (lf 100061195862070) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 8781587009179482718228) (lf 5436465227) (lf 5436465227)) (lf 8523817079) (lf 131950455947350)) (node (node (lf 96768634421388) (lf 131948912312404) (lf 96768634421388) (lf 96768634421388)) (node (lf 66526963769417) (lf 1071957877524906022) (lf 66526963769417) (lf 66526963769417)) (lf 3277079) (lf 327708))))) (node (node (node (node (node (lf 155659) (lf 126450682626076) (lf 155659) (lf 155659)) (node (lf 7449485359) (lf 1144040757645852756) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275530) (lf 1044926379995103270) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326241)) (node (node (lf 11610988677) (lf 131948912115752) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 792718205939744794) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131407277777095) (lf 3375461)) (node (node (lf 819742003734659206) (lf 139650862661696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624713411) (lf 1071984263790706792) (lf 13624713411) (lf 13624713411)) (lf 69826438324327) (lf 100059182333963)) (node (node (lf 11476983971) (lf 1080963973643829302) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 828750302432985110) (lf 6375989323) (lf 6375989323)) (lf 8523800663) (lf 131950455947360))) (node (node (node (lf 1335435) (lf 16643981340) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 125351037239386) (lf 1450033) (lf 1450033)) (node (lf 139652943691934) (lf 891820490707484740) (lf 139652943691934) (lf 139652943691934)) (lf 3326257)) (node (node (lf 7600842271574581133446) (lf 136347495694376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12752142506) (lf 90169081004068) (lf 12752142506) (lf 12752142506)) (lf 66527500755045) (lf 3309935)) (node (node (lf 2214830101) (lf 15704342612) (lf 2214830101) (lf 2214830101)) (node (lf 15369543875) (lf 8559955859918876213260) (lf 15369543875) (lf 15369543875)) (lf 140203773485287) (lf 12885426183)) (node (node (lf 1368103) (lf 1026926274868215872) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 8781442897289941483546) (lf 53331750412361) (lf 53331750412361)) (lf 206716307046488) (lf 126450682527768))) (node (node (node (lf 11074117765) (lf 131948912312348) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 9150639028225121796196) (lf 132504104607917) (lf 132504104607917)) (node (lf 15369789635) (lf 1071984267011932264) (lf 15369789635) (lf 15369789635)) (lf 3162443)) (node (node (lf 14027071633) (lf 11543511084) (lf 14027071633) (lf 14027071633)) (node (lf 106115691372719) (lf 93467615887402) (lf 106115691372719) (lf 106115691372719)) (lf 66528037642281) (lf 3473785)) (node (node (lf 10671579287) (lf 16107044954) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 1044936278015803404) (lf 48933703852103) (lf 48933703852103)) (lf 62129454063665) (lf 16107044871)) (node (node (lf 57727649128485) (lf 128649974693960) (lf 57727649128485) (lf 57727649128485)) (node (lf 14161559698) (lf 7674728328156437577760) (lf 14161559698) (lf 14161559698)) (lf 140204243271870) (lf 786456))) (node (node (node (lf 9664798854) (lf 786472) (lf 9664798854) (lf 9664798854)) (node (lf 34638307581975) (lf 81372987981844) (lf 34638307581975) (lf 34638307581975)) (node (lf 128108474179749) (lf 1071971067906162768) (lf 128108474179749) (lf 128108474179749)) (lf 3408215)) (node (node (lf 46731190509587) (lf 125356540198966) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356162593) (lf 107761267048516) (lf 35738356162593) (lf 35738356162593)) (lf 1630363545428901930) (lf 1138712)) (node (node (lf 87046200935750735069642768) (lf 136354877866086) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027415749) (lf 8781397857995132813332) (lf 14027415749) (lf 14027415749)) (lf 811091) (lf 1035933476472012864)) (node (node (lf 3020251173) (lf 1080992560946430024) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769431) (lf 999889283538681892) (lf 66526963769431) (lf 66526963769431)) (lf 3260685) (lf 5772050456)))) (node (node (node (node (lf 548899) (lf 1116987273641295900) (lf 548899) (lf 548899)) (node (lf 7449468967) (lf 125351037190230) (lf 7449468967) (lf 7449468967)) (node (lf 1826911) (lf 891813893100847152) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 1302673) (lf 6443139112) (lf 1302673) (lf 1302673)) (node (lf 9076653868811560468630) (lf 792721504474628128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407143526567) (lf 3506533)) (node (node (lf 48930482233365) (lf 786504) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161600707) (lf 6051198665889813790732) (lf 14161600707) (lf 14161600707)) (lf 110621361578709332567638062) (lf 9060483112)) (node (node (lf 1351717) (lf 1116992771199762486) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 828753600967917590) (lf 14027448523) (lf 14027448523)) (lf 7986667575) (lf 1144039658134208523))) (node (node (node (lf 1597603) (lf 105557948629020) (lf 1597603) (lf 1597603)) (node (lf 62125695672361) (lf 1117019159478976602) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332689952801) (lf 1071964475802632260) (lf 53332689952801) (lf 53332689952801)) (lf 3244351)) (node (node (lf 5435957261) (lf 1144039658134208552) (lf 5435957261) (lf 5435957261)) (node (lf 104465551409306) (lf 765703205245239334) (lf 104465551409306) (lf 104465551409306)) (lf 62129454243913) (lf 3441009)) (node (node (lf 2214846487) (lf 737366) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 7674539165976971395084) (lf 56630687899719) (lf 56630687899719)) (lf 140203773485231) (lf 1138760)) (node (node (lf 30239724199971) (lf 1116998268757917760) (lf 30239724199971) (lf 30239724199971)) (node (lf 62128917192721) (lf 828753601639006240) (lf 62128917192721) (lf 62128917192721)) (lf 16712122552) (lf 105557411561496))) (node (node (node (lf 1105927) (lf 11543085096) (lf 1105927) (lf 1105927)) (node (lf 1080969475564880044) (lf 693631317556019212) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15504007331) (lf 936856480538820676) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 1812111379) (lf 131952938975276) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117023) (lf 96766150770736) (lf 140200686117023) (lf 140200686117023)) (lf 136904835916005) (lf 3219847)) (node (node (lf 14966579351) (lf 15435874400) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 693635712381304852) (lf 57729796874309) (lf 57729796874309)) (lf 1657386792259289136) (lf 17046683659)) (node (node (lf 1400875) (lf 139646433181768) (lf 1400875) (lf 1400875)) (node (lf 12544182333624451366932) (lf 999887084515426336) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3195139) (lf 16107044888))) (node (node (node (lf 221195) (lf 16107044904) (lf 221195) (lf 221195)) (node (lf 101717107957911) (lf 747680010642702358) (lf 101717107957911) (lf 101717107957911)) (lf 127558718357668) (lf 3391835)) (node (node (lf 1220754) (lf 136351656640566) (lf 1220754) (lf 1220754)) (node (lf 106115691323553) (lf 108860778676294) (lf 106115691323553) (lf 106115691323553)) (lf 131407411765419) (lf 126452897726488)) (node (node (lf 12886220958) (lf 139653681234026) (lf 12886220958) (lf 12886220958)) (node (lf 13624713357) (lf 101165002588180) (lf 13624713357) (lf 13624713357)) (lf 2023635) (lf 126452897726536)) (node (node (lf 97318390292645) (lf 6443155540) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882073) (lf 882806693175001126) (lf 66526426882073) (lf 66526426882073)) (lf 3260687) (lf 6443155480)))) (node (node (node (node (lf 1204357) (lf 688156) (lf 1204357) (lf 1204357)) (node (lf 12819243183) (lf 128649974775894) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701903) (lf 1044936280431722544) (lf 69825498701903) (lf 69825498701903)) (lf 3457321)) (node (node (lf 1433739) (lf 6443155496) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 1044923083607834656) (lf 136352328261814) (lf 136352328261814)) (lf 9076870068535266394310) (lf 3457383)) (node (node (lf 10671579283) (lf 16107044936) (lf 10671579283) (lf 10671579283)) (node (lf 8338874188302428700867) (lf 828743704692031500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140203907735787) (lf 126453166161960)) (node (node (lf 10773348921001831055364) (lf 100062001315894) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893198023) (lf 792716003695263766) (lf 13893198023) (lf 13893198023)) (lf 17114783975) (lf 1117019160485757030))) (node (node (node (lf 2483134469) (lf 1080969471201902620) (lf 2483134469) (lf 2483134469)) (node (lf 91880723694654925561987088) (lf 1080990361923141728) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12986944728738332016672) (lf 1071965575314260038) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3350935)) (node (node (lf 9731940489) (lf 1117024657037197352) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 891803994811842598) (lf 1564735) (lf 1564735)) (lf 57731273269289) (lf 3359091)) (node (node (lf 4228112411) (lf 15704342614) (lf 4228112411) (lf 4228112411)) (node (lf 113263053914246) (lf 720652912099065868) (lf 113263053914246) (lf 113263053914246)) (lf 8855513644349823500462) (lf 1138778)) (node (node (lf 819750800901554310) (lf 9372062987713613070400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553901350691461298454544) (lf 7305703374689027883040) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1720444884563640414) (lf 11543085080))) (node (node (node (lf 1122439) (lf 1116987273641295912) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 792710509358350348) (lf 1466419) (lf 1466419)) (node (lf 1876069) (lf 1044942872669519940) (lf 1876069) (lf 1876069)) (lf 3293521)) (node (node (lf 12013707411) (lf 864785692227010604) (lf 12013707411) (lf 12013707411)) (node (lf 17114325167) (lf 114361558433872) (lf 17114325167) (lf 17114325167)) (lf 131957033582820) (lf 3408255)) (node (node (lf 53328528793629) (lf 17046683744) (lf 53328528793629) (lf 53328528793629)) (node (lf 12101532535098593321028) (lf 8191075026037589147668) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 132506789224625) (lf 100064618610742)) (node (node (lf 129204227498147) (lf 139646433230920) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232641372183) (lf 792723700276658212) (lf 52232641372183) (lf 52232641372183)) (lf 3350935) (lf 1116998268757737496))) (node (node (node (lf 1269899) (lf 105558888153128) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 909809597228335126) (lf 101717107859607) (lf 101717107859607)) (lf 57731273252903) (lf 3211615)) (node (node (lf 1237015) (lf 12885606464) (lf 1237015) (lf 1237015)) (node (lf 106115624272032) (lf 111059801931850) (lf 106115624272032) (lf 106115624272032)) (lf 130857655943338) (lf 136348502523928)) (node (node (lf 1335331) (lf 864791188845625398) (lf 1335331) (lf 1335331)) (node (lf 1712269) (lf 891794095985967124) (lf 1712269) (lf 1712269)) (lf 1728691) (lf 9060483158)) (node (node (lf 96768634470564) (lf 136347495645268) (lf 96768634470564) (lf 96768634470564)) (node (lf 66526426865737) (lf 101166210547750) (lf 66526426865737) (lf 66526426865737)) (lf 3162391) (lf 131948912312344)))) (node (node (node (node (lf 1204359) (lf 15301640220) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 1144039658134208598) (lf 16040452267) (lf 16040452267)) (node (lf 105785658223678075989245982) (lf 1071953475720118320) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3178801)) (node (node (lf 1695879) (lf 6443188264) (lf 1695879) (lf 1695879)) (node (lf 12819259563) (lf 101166076723236) (lf 12819259563) (lf 12819259563)) (lf 9076870068535266164902) (lf 3457387)) (node (node (lf 2214830107) (lf 737364) (lf 2214830107) (lf 2214830107)) (node (lf 55531042054213) (lf 7453151215494289850380) (lf 55531042054213) (lf 55531042054213)) (lf 132507192058063) (lf 11543085063)) (node (node (lf 94569074278532) (lf 9371981917422762115126) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714439) (lf 891795195497594902) (lf 16040714439) (lf 16040714439)) (lf 2039929) (lf 1144050654123114616))) (node (node (node (lf 9463472261) (lf 125351037141020) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 1144046255204073568) (lf 106114751783085) (lf 106114751783085)) (node (lf 7181475939) (lf 127555697705048) (lf 7181475939) (lf 7181475939)) (lf 3227975)) (node (node (lf 10805715081) (lf 11543314476) (lf 10805715081) (lf 10805715081)) (node (lf 12953575607) (lf 1044926382142717990) (lf 12953575607) (lf 12953575607)) (lf 66527500738633) (lf 3375481)) (node (node (lf 10805829787) (lf 786522) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 747674509863337996) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1974385) (lf 15435874315)) (node (node (lf 8486322024707295297670) (lf 128649974677576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 936849888300892192) (lf 1728595) (lf 1728595)) (lf 140204310388927) (lf 589848))) (node (node (node (lf 79174032212100) (lf 589864) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282388627) (lf 693635715602530324) (lf 12282388627) (lf 12282388627)) (node (lf 1603338648727093284) (lf 1044943972181147718) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424597)) (node (node (lf 14161207443) (lf 12214403126) (lf 14161207443) (lf 14161207443)) (node (lf 9371810785588483047582) (lf 104462732165182) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1925227) (lf 9059893259)) (node (node (lf 53328528777233) (lf 136354743648356) (lf 53328528777233) (lf 53328528777233)) (node (lf 13893198019) (lf 828753600833699860) (lf 13893198019) (lf 13893198019)) (lf 1085498367650955440) (lf 1080963975187660854)) (node (node (lf 8633859947400709554314) (lf 1053968763756265544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106603593) (lf 7674701308757696561188) (lf 48934106603593) (lf 48934106603593)) (lf 3383707) (lf 125351037042712))) (node (node (node (lf 9887580933094851559428) (lf 5637734440) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 1044917586049695766) (lf 100617327796375) (lf 100617327796375)) (lf 108203214755541699262988326) (lf 3440993)) (node (node (lf 819742003734659206) (lf 126456722931776) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 127552476479576) (lf 4765294659) (lf 4765294659)) (lf 62129856929895) (lf 1138716)) (node (node (lf 11208532131) (lf 100062001168438) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 999880487445659668) (lf 5436465223) (lf 5436465223)) (lf 8121147495) (lf 131948912230411)) (node (node (lf 1433647) (lf 136347495694420) (lf 1433647) (lf 1433647)) (node (lf 53332287234073) (lf 882796792335859750) (lf 53332287234073) (lf 53332287234073)) (lf 3490073) (lf 105557411561500))))))
set_option maxRecDepth 524288 in
private def p20967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7419b41678862059a36ac5eb191d1b3e112853a8d9b0bfc19946c5887a320235ec64f07611aee2e1822505bd0c2e063816c851b0c2c1848578850b0a142b8828c8d6f01b46aa41a580a6069219cc05d06711ace1c08d3e8d5308146a046a7894632c2352c0c519351a7e0978d5c80c70174031408180da0202199c055066501f6036807c86bb01cc1ae433180aa0cc219ac055066906ce02981b281fb014407e40fb80a203ea1adc07306b501fe036807e810701b404146958d8a1aea345c6c50d2919a636286688c531b1431446158d8a1852342c6c50d15174635e85d08c131af430445f58d7a17d22f5c6cd0bd5191e36686468d071a1434146758d0a19d2335c6850cd5198e34286628d331acc34f46978d661a5a322c6b30c891a36359868c8ad71b542b546918daa1a6233cc6d50d2118de31b86a88cb318dc32c46398cf21a9a302c6a50c09173e36785ce8bab1b3c31c456b8d6e15aa008c5d5002117462e880108b9f173c0084cf580b633d20c6c0790319332e03c8cca990701746414c878186321a0dbc05b036d06fe02d81be8377016c0dd41b980b606e20dec05b0379077e03c81de820b0164082410780b2041a081c0590205040602c810098eb01dc63a411980ee046219dc05d06750cf602e833c99b3164c66c4cab861a32aa6b1c04502e931be02d8c6e9ac3089468e4621840a02c417382368c33188430c433f80ba0cfa6afc5170b9518ce33c86328c9b18dc3264d5d819a042407d4cf9843e14f22f7c04300c102262f78088807f00fc02b8cf89ab7010c0ba4c978086325a033c08f0136019a6acc0c91aaf0e4c053405f8042006402f4d558be602026a9c0c11aa3015c0334069808a01a26a7c5450765353635c86928c931b3c3244d4b80f2084c0534d498492029a686c0891a1a03f21b2c07b06c9351e02d8215014d35160498252991f193c1d941b18362022215ec5b505791b462178c8e8bd717ac04441a5834a06ca35cc6d10d7215aa6a1c55704a53506173823c9a7f10bc1db46318d4a18c230ec6790c3904de02c814f0201045609b806f022934f60c081f88c03034c68041158576045431986790c0117ce2f980889a7706040cf4c8f81120edc64785ea9a7308642ac4d0982fe342269bc59f053103fe02c814d01fd34d62cf829c9a670f1420884089a63104451a4d2f87860f2a0e8c07103a134b632c86370bd1175e2eb86589a571f3449380e9104533d610a81b68c2f1acc30b43fb87860fec67a45db8bb6198a694ccc50869349e2be85a29a4b1b5c337c6d10cdd348e21a8cc50b491b0e36286c28be317c4044465d8da219722ddc587082a16ea690c4a719011b4e36a86d319dd347e00a8cb69a3b0e540534d0180b205346804d1b808632da68cc0570186019a307c6bd0c1d019602b804100c9178e36785e29a2f33fc11c4d1598f21a1a682c45d0ad634143434d138c1a1b3c30c4d1180a634422f9c5eb0d9a17822ebc0890bae17ca2f6c5ed011118fe35e863e9a2305f40d94d0f80863252310c6cf0c410e3e1c780a68c4b189404445fb8d7a17ea686c5fb0d7a17b2312c5ef090203ea2e9c5d30c49342e28388ca8bef1b342fb4d098442016c13881b68c771b3431d41b1836217c2683c08f0499341636a86b6995301ec65441b1836218462e986109a071b5c34dc6d10d35340613980fe834b184404485d30be106860d08019034933fe044861f0d9a17aa358c6db0a9617662ec86b099fb15f42dc8c7b98f6168267dc04500c133e605b806298fb15f463e4cf78a3a171a316c3fd0756131466445dd8bba18b20c5c189031615e267ac3cd0cc616942edc5db0d91177e2ef86d299e7057421a4cf18afe12cc2d04cef8afa16ea2efc5df0d7e1692676c58b065e0f62675c595052216ba674c57d0b4932b6656803099cf10d41e0867f0cbe0f32672c5890b75338e32e86d10cf933861e183cc98c30f941978c608d771aec2b54cdf8776157232fc6c50cbd33762c885c68bff176c2ff466d8daa19b266dc66d0daa1afa66cc4d10b55335e1ec8cd58cb6199636a866499a70aa4155826103bd334666885788487092c12180a699a300ac0168454831b063410f81de999f163c1f48ccd81f20f6a665c21b03bd33262d08cc78866331636186c50cfd330e2c482b904d133061ef8cbf87820f2a65ec18303020ab265dc2a9055a01e40c0821d03bd32e616282a8996f015c0324cb581ae03b2659c07b072e0c341b24cb199622be41a48aee996317f457d834b15d9182e30586cd0c3d32be04980a302d917f61a9834715e50cde02e833689031a942fe4339867212042458578995b060c0c28578995701741cb833699530e641b24ca78ab2158410c8ca58742029a651c0d9078d32860a2842282eb02fc64a416f82ea023c0b74c9f8b2216ba64ec3930779326e1298c99814205c264bc0570182018a64ac05700c5324e1d88c918c76323e366864e991b086429d4c8b828a05b2644c391084b01741828338884310940518420990f0e441de4c8580ae0e4419c406180ae030c0304c8387220cda640c5a308ba31fe36086898da21a2263ec5a30b7231ee35f8c798daa1b4a63bc58107de169263ac0e3023127f663a89fd07c2286263ac3e707e627ca639c4cb07fa169a638c5830b4931be0c3821b037d31b620883c5080d) (ReplayFast.packedGroup 6 0x1d440d18aa703822b3c1758adf04ce1c92372c0570dd21b9402e805b00b2008c009875f0ede16ac3778ceb14f62bbc55d834115ce1c143ab832a8ddf017402b8aef0e121bcc66c86ee8e13026c046817300ae2a4c02e8aef013a1c2472a832f0ece1d943c28cd904a61e1c1198ace8ecf0eac0b1876919b21d9a3afc05715f91bce37683ab0de51d5e26784d30ea21d5c1d5875f035a1e4a3a8c4cf0ea11d8e0e08ace8e1f017402b8b010e1b11e457746e58e1a1c3c3b586e90dca1dbc02b8af90b56016c02b8abb013a004c0108d430ec62b3c0d181c1154d1dae387876f0ed61ba402b8af90ec616aa3b5c70d013602340b9809d00ae004c01081a30ed61ba43b68af915261c240e181c115fe350c567476d80ae2a9a3b5c76b00b6015c55d470d80b6015c38686e915751d8e04f808d0ec51c3638686e98dd21dae3b6877707fe1daa3b6c3e907da1db2374c6ed0dd20f9437547578eae06b43c2476f813e026c72b470d8e1a0a44387809f0136023402c80570026008453d8af908521c142c8876f0b562b3c0e08aa703461d8e26983bc8e1f1c3c3a9c05d00b2015c57e8a7d07aa2bc2387c70d00ae1ddc3bc8afd0e1e1d8c375809b011a015c0b1817315291c3e02c805714fa0a443758753021a1c3c1768a948ef3016c02b8abc8e1b396402c805d00b630f46198b9d17f20f542d785930b2a1de43a981ad0e19396604f809b0b5e395e2c884289ba32b640868a7295c30424539401f803e004c078470f80b2015c53e826715c11c2638781630e1119ee6e8867a95a3070456847618eda1ba40b187609cab1ddc0b187629ca7017402d851d093d39460d684b7157d09e604e808d04f1393e16282f88edf164404f809b05d6108c2e446ef8dde1ba419786ea8e0b1b9438680f90e091d463a881ad0edd3936221849c9b5b11e45664ced9c4a36b2332c3c119da10cc332867a9c37027c0468e1a9c9700640db44f189de13c424b4e4984060692723c25b055139160a381009c870bfc1a183309c8305e410781b29c7f011465b4e3d873e0cfa71dc5990b8d38e60c581b6857b04f410882bc8277014409d85f09c6f1a643394e358d821a2422d4e338a3a38c62cb85c49c5f15fc2d04e2d8b2a135c2d54e2b863e38a621f845a9bd7166416585c89a07050c6f54255882609542b3856509c6340c2db4255882609547104e278afa1682712c3f10976388e18f8dbc9c43104c2034e1f89fe11042714d6580f601e46b24e1d8d0a1aba67bc59719ed35360d68d4c9c3715441de4e19804e06da70bc6630795385603a801500f2009c0d181fa9c2701d403c824703f1144628886390be1384621f845c99ab131c2d1473387ea3382365c6ff0dce03a439943db8b1e03e41f180e907b633541e645dd80f601e46b8426b8b0609ac2d285dd0d95383e20984089c1b176c1e64e0b8a2e157259bc121166d382610d81870371381e10a8c549c0b31b41f384110cde19f421a4e0380e208042f84c5582fe06e25e4cbc9085610c45e54bc998aa10bc5e44e018b0a16e26ffc143014d37f60628145014d37ee1cf833c8da71b4c35f4df9878610226fbcc7f0b4537d66f580a700ee0ab26f9cd9309c937c62a58def8bb21b1a326cd250811004632680109bdb10141ad4049809203c26f5c079043a029a6f4c221036d34360288d0c9bcf01340184de582f607a40e84de38b3615e26f0c2450c3302140fc4237840208dc30c81d09bbf0e2c23983329bbb0294049805f0371376e2a2823c9b870e5c6e14dd989ca375e15b81cf054d095633a86dd0ce61a6428084e30ac616da127c2550122093a6eac2bf0a13096c153441d883a14242db4dd39ba6375443884bd12bd375626384b910d1374e4b8886f098225726e8cc790b6d339e1ee8ce69b9f10f422e4dcd87820f741e64dcb8cf21a1a682c43d1a09372634186dc81eb13042d040ef81ea005c0774dc78a0216e26e2c21d05bd370e186833e9b831a1434e4dbf882610d26dec65d0d12116c2b383ca9b770ff42d24db98d3213a26dbc1d9055936d628084e69b6711142794db1856e0aa26d7c65d082a36b633e84329b571124018440b8826102a6d4c5d50ca1369e0b184389a9309046a44da58a4a029a6d1c24705f136860ec84f49b3f07641534d9d848e15726cdc18103bd366603980711b1d365e16285c90b8e0a9c10f83a10a6d365627485a11b271b0c34e4d339a66364633886c30b49363e21f84e89b1b0f0c206400980a6190c31f86110bda00240d9438980e60e242f540b980ea02e40534d8b802e067a6c4c305066d35366a6847c9b0f01240d14d57828a031c6ab407d806a0144055807d0d3e17de2fb85e080fb049403e4d85889613ca6c1c20505ce17c431982ba9b03085c1758d429aff1504239850c8beb03040344197860a323a075c5f50c1217440cb80ea84f31554129426f84de09e4187c311061e15e26bec391067d35ee29185c49a8703246a14d79873a0cfa6bbc3810bd535d600b8c949ae711142344d718a2e13da6b7c2190aa609426b6c2df1ad7096c1564d698586029a6acc21702a23562652c1511949359e29d85391acb112c27c4d6188620ec26aec519014d35560a680591ac13506146832a9a7f06cc007833285070a0c13e8578994b08946524cb1873a0cf264dc44509f1065e18e8196991f)) (q (ReplayFast.packedGroup 6 0xe6c2ae4dc19b8213a2503c4ff140d1b4e36985a49c6b0cbc23d4e1d8882141c27549e7863e33022fcc5f913cd386e1f883dd138d380e41282b3120537be36d85b89bcb255c52f87d29bb7255452f87d09b53254452f87cc9b2b23f4482890311ee10fc25c85811b29364e41482b3120d3606194819d08d935fe3618d269a871a5434e4d118a063802665c13f014d31ee11381fc98c3207415988fa8c3b18743ee83df0fdd314623b85348e5b1b04713401380261cb25e4cd931c5d2f1e1f883f313b52e8e40a82b311e52cc65988af7087e2e7647e82b3103d2de60d181fc96a7205c59bc2b311e92cc657b84e90d3a1a6c34286ad16620acc40f8815104a12ec7154b3191e6240c47e84bb0756153a57bc823056624024f8c3e513e12b461f883dd121529ce47988fd120a12fc5394ac78b9617242cb863c957f16442e44a9581aa03ca541c55d0ac2087c266853c8fd718743f583e70fcd297e1fa8ad88a73141c630442d843e14e21e4c42d085610c45e483c916ad10b652f8c51085a2f1a53ec57d0b0623c253cc90514e629d6260885c94e7241448088fd120e389c21f8d9309d1297e1e48b79085a2d4a394c3f307ea1f4237dc6fb05661ca202ec4a700b91db62c2876c94a302d46ed438b871635fa3bac0370ee9095628082548ddb02bc03f43db87820f6a359c0b30d651aa605886a883130624376453386fa14ca191c14b0645293e0a581188dd300d437449df81b6391235dc4a51b9d1a7e0a886ba8907014434f40638182018a07dc48301f513b60a58c74831b13b40c6479d8742087c05347978ae20a9a3c9c22705f11e1e36185a28efb05fc0db476984b60a1a3b0c2cb1c751d4e25581951b9d1c9610a81bc8def00ac00b81a28ddb09b40dd46eb82fe06ea36fc57509391906222846a886f055421b462183c6188231ec39b043e13bc29b4625856a234200fc01f166e2e8a03eca9314b629ec03e8a668c3b29cc0868a908bfb17e44f284ff13d117e6281850113bd17962f284ad098e22122f2c8890962278a2efc2ad03de32ea2e7cafb0bfa2bfa2b4ce1d0a95113e22780308a6b15f463d85b68a670c041ad4511890e38f222cc18719950cb605f8d50864b00f41a7845906490c8e1cc842685ff1ff44068195103d05ae062816a84f305fc0df420f8a66029429a420d83b207da0d7c5030b721b64314868b04d215a423e40fb8ada15cc0c58215037103ae1a68039015e0dfc17f80eb1c8618f431f85d50ca60c8c1fa83b081d70d3401c80af07c60fa41918da9076100ee01d80ea8157354465b809300360cda02ec57f087a38d42d1401380ba004c02c805714f60d1c1a18a7906e629d204ec5df0b6d026e0bc86f6811b067c236405b83a21874701404f878e15e200fc12502362cc2009c01f0026017408586408027007c066805d00ae17943be8a93025e004c1bf832d070a2be407e8af70bf20d9c2f18ae700761ba41b58a5a8027179402b801f0efa1b7c549805b157606bc02e804f013a099c56f8013011a2bfc1a28ae706ce0dd457b8a5b060603ea009c0571526004c57c408d825e016c02b8abb019a027c04d808d1b022b3c10180b11a1a0f5c3a983bd1c3610a429f85b30a21027636f812f00ae016c55d80cd013a0234027869f0bf2083431280b3015602c457c8a5b159e0dd457382ff00760d142e78aff158e155c0f88250841b016c02b8abb040608341078acf15be2c0417582790dd61d822f2c057003e04243be8a92835f06bc392401380261bb20d7c05700ba0dcc3b48ad881f700d403680cd025e1ba405585e50bc217ec2e885eb035e03ea3c2c2b104711df604d808d02d9004e21780128dd3049437445cf80e205f42e746e9815601fa02ec05700ba1ba4577477995aa2b4c1a08ad68eef37bc2a4477583da02023b7c44308d1175e36385a6876b175c1da46eb8aa61baa3b6c50308f51dae28182b91c011da61a18ad28ecf16042d2401f803e1ba402b8a668ecb0d2c1a88ae28ec3017402b86a70ec20d1c57d476180ba015c3538afe8ebf05f40d2475b841237923abc2091a211d463698d268e4b017402b8ad515b20d1c56b470f95e60d0c57446f783823922379c5910b551bae04e808d04a515ae2d0856b0d7d19061ea86ea8903190431f84810bda001c07e46e5888611aa371cad1157d127e26e84db088611b224dc49f0ada126a370c12f1611176e2d385db19810eb62be85b680271b9400983fd07fe1bda009c05d0026015c577401387561b941a383490682004c3ce85a70d8219743ba8cc10ef9004e1a4834700ae004c57f43a78b2e394a009c01300ae0d041a38ae683630c0c1ad40138046004c1958467099a0d241a383a7075a0eac372809f0136015c3af8aa7084e015c02d8abb00b229ec2d986f30362170c38786e30f2e14442d3812f1a5106c602d8057157605e402c8a7b009e2b7c2e3813904ce08342a98acf03821b840d8451180b6015c55d804f16021c3c10785108de7016c02b8abb00b229ec2cc85bd0b2e170438786f315bd1c263848a61149a047452f47098e1229440908a828e13049408d8a4e8e0b16442d642fb848e0bea379c2670eb51bbe2ca82910b591b9637286e90136023402b8afd1cb21dbc2d586ef02e61d8454946ef80b2015c53d8ceb0e0a33ac02d80571576016453d80130042) (q (ReplayFast.packedGroup 6 0x63c63d43c986b232cc0e981d501ea0dc41e4445f93da28221e4c95b12a225ac4b78927128a0f0c2098e210ce219cc33a86850bb21b741e486ef11d616242db850312c610b60db849a8793128c1e4822703fa063c22f831f12290f26251854f075624520a9cc611b26380c5a48255056623e2079c07d06e20da4079412b87562dea090c593092d03ce1e4836500360c1c18a81d5039e0d640798469034607f41138c6116622d4a079c365062a0c4c00d80f5085a075465980f3099e2d145bc40f387920d94016801b01e60c1c18a80f5085a32cc1ac84d708da07bc29c808f0232054c630812b14e62df40908a0304aa08cc47c4a03928e245c4b2893908260cbc63149ed8a06280a29cc9ed0a712e9e2838adc93db31841b2801b192a00b407980f5085a04ac5398b0115a227b25bec86f04aa21925abcc11176610bc60a43c986ca00b400d80f3060e0c5418980f5085a075465981cf06b20f240f7824508da2d1426b8c9516ad2dae280850713c12d5e0a98b57121e253c4a68953124212bc3534b578256173c4868255122d2d2640d825510492d162c984a10af2096c67a4b0591ca1f1c498881d124224fc4ab841b07b50f261b28307062a006c0ea81fd0792239e23481a287930d9400d81d503460f244734a378a02141c51b49ed93da2c12502c5010a0e28124f6c413082a27b21e4c365003607540d184cf005a392407a81cf06b20f244a98921127e255c4a78db5078611042c2869d0d321a5436d82571b6234421e4c365003607540d184cf005a03cc07a842d06b204ac53983c914f3247c12a89288793006c5a483c9017e29e2090cc21174e2d145b584130242206a5a4cd0f14f32b445804a738a02141c4b2412b92e620a44b4891b09fe0eac5a4812b16f9239e267853981ea10b40a943c9996e032a0a9c96b12de258c4a28951122a140c20983ab18d103d62c885c507360d94189831516ad01f665981cf06b2121407a809301460ee41cd837106da15742ac81ef02a6239c03e426b8b420f0c72c407d894605c45398bcd14f211b4266857500fa24b44908925121214e448e407d80fa24fc4ab893112aa243c4a783df083609aa03ec1e107921ca429a82b705720aa408c801701aa036c64a807c94f32f345a98a7919fa25044b0895912bd33f621f84e91b260acc350881b0cea31661e18e20979b23e447a88fb120a25644834a73924e25144a8896d12de25661e18e210afa395a473c1cf1af638cc2b685991c1211b414a8e0515ee318447382b310361ff440c8821102210440d68bf891cf204c08f8e5482a7128c051809302e20e6c65981cf06b2134426988e702a50f661e583d9068210ca0a9cb5314e6054c5d186a71282258440f894d126625642098161065e2f321dac42f07692f2e5688a8387be24c2539c8f9120223f447d88f3120e23fc209831f0a0e3162473c5911af51a9e21f8dc11c55173e35385ce8a6b1ca41e48535123224ec29c89668a6b15f42d08cfd0d82141c337893518da250a1e4c94b105224f4730897484d7141c29a4153928a208c4a8895b12de24542098161063e2f2a07bc4130ea103d6242807b06ca008c18a830701ea2a0c12481ef1a9211b41b488e706ca00b400d80f3060e008c0e7835901ee0b641698d03079103de1b2802d003603cc18381cf06b20aa472382570ae2172407b815514e503de0a980f704d5239e1b28313062a2d5c18381ef08da092400d8cb3039e0d645a98af711ce0a7c2bc859319f2156425185a9192a36a2473c1d503a6073c1548e4704ae15c40db88e70ab2127467c48e7894613447328869128225844ac88e7078611042c285071a992d5e2c88e52950703d41b2831506262d5c1b4855d1506394c2b885bf05512d5e0ea83650036068c5ab4e538af20a7c2e44e0598c2394c47c89051c0a23da5abc37103f90f2657b8b5714f20acc40d88271052204440b83c9078631c472cccdb1c412d5e47c881311f6241c72a8413023e048c5ab4a7398c22d4c3948a731ca70acc40d88271c0a2062436c94512a225b4702893684d72d4c436826b079229e6159881c84d7364c159882704d62042436c8fd11f60f2453c426b857209aa07ac365005a0c1c18a8485039e044c15282a30232023c09f8e5303de11b472c802d003603cc183831506260d641b485790af621b472a82b31036205c40e8827103e03d43fe486d924e25144a8886d12b625b407acd8d0792336c07a4e5986ca006c18a8313039e0d6455f857906d2164c67c8559094616a464a8b531b5336a472c8e65887e13a45d1869d0d0a38aa729c365005a046409f8147011e0a9400d80f3060e0c54189848503aa394c0fe8e6508d2134c2bc8c9506d227fe5418599052a18743f589bb13fe1fa42018ad88fd71fac56c461d9cce187456c4e6787922b62732ce5b06c9398e40b892112562474730c1611c09397e49f87c707f703a41fd4e5d91ea23ec52f87bc9cb7006c0d14e59929a297c3e44e559caa23d2729c36502260c1c18a848506b207cc2368e529caf336c2d14e53839e2bdc5a98e550566206c729881e9cab23e447e8e539b1a36e621f8db90ce512161238e4306ca00b400d8313062a39241b881fd06d215742b08e53053e0b142bc848519f1394e12381d5055215c42e48a830345392615181191c8b04fc17c4e438772) (ReplayFast.packedGroup 6 0x208454ac4fd09a2156252fc2b1117d187630e8906940312fc71549ff9a16234a4fcc5910b89233640682b110250d7e2bf835e8fd70e9427e855c8f0f134c2ac408d805e006c04647438882141c271431585660c52396c2b511811a9e15a88cc862b0ad445e408d862a0c1c046461d8a0e23fa2b1cdbd0e5914d622184cd08d5127e2b88cb886bf129c2d1426b85aa054e2cc85c882431344090407d873614f2011c07d06b232cc353849f06e20db40fc81fb0ac6008c051874905b20d9418a8534804701f4353849f06d20db41b881f903f606742b1819b04820924011807b06b209ac0a9817106be156401884cd09a6118c1318c97055a31d454a80db0af21d0c16f82750c391d0e2bc857b05aa0a543a18e5d1bb61e1c72f881c8f0f297c3e287a31cc21f0a2b1ccb306b20a9c3a7857504b614d623484a3099a134c2a98295192e1d0c2b18bcd1bca2c1429a8a5f05721eea0a9c07b073608940a9461d8c3a1fac4fd8a01174e27e224fc07d0d4e008c03d837106d207e40fd82410dee1e1c24f8797014605241b28cbd1cb51e5e08c8d6c893f0a9c1558261093e068a3c3c74f05b209ac08c8d7b0edf15c4156474f8f2e17223a4c25b05a60a9a3a1c91f1cc623d2353c2470c330dc40fc4485854e052408c426b9a92054c112855c84ab021c0fc41539a921864053407d86d209540a98b2d00f909561ac807d090a1a9c12a415380fa0d641518153158e095639a87430e761d2412a874e82a70a8c135807d039e0d64242876f0736172c2ac84cd09a61cfc39a85630e62054c3a7476f86da12143c3849f152a1dbc152826b0046074c03d8365014e0c4c18a814708da11a42bc81ef09a632544ff4b2d80de01b41b88b2f166605bc596842f0e751dbe047876e941f132c25988a88ac7158c4804a03897212fc48b495d81460b7a436c435198a16823c3c13f02e21dbe08c8093005a0d922b2c415141d158e4a8882302c221b224fc017003604640518364885b0eac21c409f893e11ba011c023013d057e2c482b90b71055e4af89750ede255204fc09f06c903ce331868e80fb073c1ac807d01e609ac2168157123e1e1c493415782be055a273c57d07e6364462c415f92ba057c27344e990420acc47f415f89d236d42be869d0d86197c2b184430aca09541e1890f07ee057a2b2c93f121a0fcc2628e268ac736d434e86c30ac609540a9894e8ac724fc4a183f3083913a64a5882912ae0f0c1f98a0309d2158c48d84c50ac925764b6895d12a9055e4b8896b02ae20923a3c4ad0a72142e6bf86d8883b12b471741538b0a141c70e81530d320adc6f74153878611042c28e1d0d3a1a8434a867504ae054c6c6415f8b420f2c251831908d1055e4b98953128e1d1c2be83f3082631641e186710cea19bc361865f0dba19f471383cb075a107421a8433069e142c0ab815f0da92cc636184a31c4d18f64ef828889cf25bc2be894512d62544209862d12290ef606383bc885b10b43538a0916a61a9c0ea81d31966073c1ac8e03168a206c40e83f309ce166440c881118da336c63844e79966073c1ac84e70b9a0b544088c710d821a6c70f84e916622082273c1cf06b213f41cd863d09ce0d94221869d06261b0c2bc8c7104b620425a2c2b311f623e41f98a031c3e139c27488ff09fa2cc621d8b3094070f0c34e86a10cbe19d45014b318b2e12842e682d5036d1a9e1628ac684d703cc03e83590d4e09aa53cc4b90a95282641382b3120909ae0e7826a92b70afc72345658b421b0432e866f140509ae1358565123e1e1e504892c8acb15944a6895712aa254c25c8db50afa1e1c34e456592b625741f98a790aca2d244144a79928209544b04565887e12e4274869d0d421b0c32f86751c4e16844a585651407363409183cc92bb252412a897492b7251c4b9895d0edf36e462c426b92de25b44ad896b128a2544493857d07e612e413546a7885a2b1c16281cf06b231845a986a71c621ca46ca82b3104a209c40f882109722f2470f46a7958e0e6c2df836506260c54729442d958e0b1457b43cf856e054e08982a881eb133c221812081e703d403e835901e6054a1e4c4cf0edd054e0a98af681e70db4079839b0146024c07a807d03aa074c6598359079210b41e786a692cb38dc62c44eb8d5a15221e7c1cf140629cc27584a3079e2cc2275c1cf08d21bbc237843b03de13ac34c86db02da0be415b85b91c02162447443cf94e62594487894f12a6207449f84411c3a0f0c34e86a10d36197c34586750d5a1db42068549068e048c1a083ce92cb29cc4b28db504aa1a6c48686ad075615224b2c94714f22592501c973129620a44ab892d12d221cc1e184ff1c3e12c434e86a10d36197c33a86ad081a101c2a4812308560f32353c95112d625bc493894512c6104c62c8d250a7110b6267842c8a73161428185b687930dc407a81d503a632cc0e783590792280c29c842d8dde10b229cc53914e6139c35086750d4e2cc648f8a099252095449046a79412243c4a7894d09521a9a504ca0918b225044a184a5128d14e64b9896112d2129429c4a7998b238dc70e4a038946280c53c890f129a1a9c4904a7994f22826504825512821a9c4864a09922e1a9c4ae4a0392c224b4353891a93db1aec2a581c108f914e64b9896112d213fc70f869d0d361a1435686bb0a96)))) (q (q (ReplayFast.packedGroup 6 0x7f2747ca7b131b0424549428785160a1c0a6810092fb26341fe897c9cf315dc2ba8e789c6b023c71a4e8d844206e24fbc2250a7927d61a28aee92ff309461e85b5188119d64fa867513ed25f64be897f07e6262244ac889112a0fc44534e8b8b3609742bc4e8993ca12d44454e8781be15e2741c44509f234ec235425d84ba3a0a742c091012614f2741c25f0061376e11181b8813b15f404e4a11882a284230ec61d1201263e2ca82928fe712cc42f47ef9bb6263a3f6c7ed0fe6106c3f747d995a21f62025c04b01e13a0606b80d90af139f612f8286959339f45644cc3835a330a73fc32f186528e645381ad147139f60e28ab28a17142c1d64d698b7e15e2160c2c11ad10b8e1718c7c9cf7024404782de9cf30c5c6904e77860a0cea735ce6b12e1138e21f84e2999b106c6664e7581f22e6a739c21705bd39c6280854a999b0f146664e6f8ae239b614985ac89d71a24275464d8b0e106c1e2864d0b6d33be16b85250b8d27d61e183c513e9045616b8cef054d033e10880cf022939ae25d89189cd3151c68b444f889a113a733c583174d01f636086bf0cde31e403e8408974f10fc5d346d38afa1b4a2ebc5d708b934ce1f38d32974f13045d34e659a5a0ec2731c51d1c66156c6ac85588cdb19b46fc45d78d1a175a730c1e31cb9079e0f38e5c8b9b103c27e85cc80b7080402d4a3f8b2613442d64a3b897a08cc2b48e108e0b0a4c3824a37946e28ec51f4ced87e233b24acc95911a5350e6a18e5c9cbf08cc25e854a8cf719ec21a47ed882610543f64e5d887e139272cc1950f5933b61d58cec9caf38942754e558882163427f8e53835a11f2724ccdd07422afa723c399084538de1f8868e95070c3c19f49b9844638e23f3c469009a067a3ecc7e713720fa43ec47dd9506270c1f187dc9c6b024c2144d338b0234ca718c0a5043e38be21185ca9c3b165c2e34e17845e152a6d7c50118d11f9e1f283ff0fcd33061f88daf1981383e00c802b01e11ad634186b49c0b11646e2c271054d35b61568dc5055133d633c86aa947713fc51d461b858a33d2206c4fd0b8907460bd85d10c360742203c4071ada1032663ccc70b49378e2218de29be70f0c7074bcd87e62f326f7cdf30b4537961178c68835f16240d74ddb93360fc44c4498d931a0fdc4bf4dd99a420a9a4cfc57d0b0615fc4cf4dc187320e6c4fc4d6d822635b26dcc3eb12aa24ec1f487d09b63110427f84e49b5736a44a58411127936a620a8413125d0fae3ed83ea9b2b365426284c710bd365643784cb122d36464b584c5122935fe15482ab00f234826b6c40f093d353603b8079055534e61d08ca08fb710041f383fd0fb50fae1f583ef0806270a1f5c7dd07d61fba692c093084534861308263006133d615582a900f215c467a4d0b814a024c128449f893e3312681c2c505ed33f62c88cc499eb0b1466982ab19df087c2e34cdb88460e842e3418d854e06342bc4cc5858a172263fc501075931ee26285a68eef1ddc7134c718882141c6ec8e0098d337c46934c638a0612b42a44c59893a1264624c39f066d308612d82d50551305612d82d5054d2f2620a8cf29767128c23446a78d4e208a2b2c4130ac92d2610a855a9437106c2098a1a96632d244654ac791a62a5615a882883bf0ab4154821d03bd21d625f887486970d4c1a8834b1891284e20d8a1294eb1bdc3cb49658aea0a9a312c625104d25660ca8872919b31fc2d0472d8886133423441d583aa07ea205c25b05a20a9a1e7c4130ce21b64205807d879e33ba011c07d102e008c396474384b616542bc46959bee38a2347c31f1c56385c34746758782284203ec07d004619d418ac315119919d616285cb0e9e0e6c292874306c9055e31c864280fb055c03e882282af055c03e80230cea02341b283b907361e1a33ac36906b2207c21f881d1052206c4b28ac68ce70ac441c415780fa0d640ab8023011a0d941dc839b0ab2128c414881b104e256440e44e78a0e16142db415780fa008c2738a7506b219cc4af894912aa055c21f83c318b2104c0e786710cea375436e88ef19ca162415b8b310d2919ce1ac881f152a19cc4638bc917662f361f08930979313044334673878610fc2be8c59082619c433986750d2a1a6436e82571b1e375c6774a95927e23141f98a95176710fc71386c10d121a6c22e81e71b1d2e9e0ca8c8094eb25844ba895714ea19c43428a01123529d64a5835918da24f2273c02306b22e9c5d984e711fa2f3453a890489cf2f2427382b111a12f2615888c6976723e415888c4974f234c15889069663095c1534a958982219203ec02300fa1a9a3a1c02f03bd1a8600d8c948ac703a43e9407d86b2158c011807d087e0ad431288d306d21a843a184e3152a232a03ec56300460ad431288c906d20db426987870792198c03e456380462cc415a88d3117e0c7c25f83f70ac51a8615a86a10cea2e9a598c02306b20ad446488d3011a0d941b4839b174e231c2ac867107e62cc25d3c8c518b2231a3cbc1190f2e0aaa5bec8c1056a205a04dc09b16212dee0e78dd496f310542db4b49856a20825a2c2b5103d2cbe19784b307d62cbc2d24b338cf21afa597c6c70d2e11ea596c43d0afe3482582c4410a0e38d2335c46f08d60ca46d546639a7215821ecc6830cd6198c2c383c1082a0f62563c74309c6) (ReplayFast.packedGroup 6 0x26404b809500ea01e403b84a305be0ab44fb835b0ae23bbc3cc81570b5a0bb438b81c50e02295c543811d151d107e04b8027094606dc126c07900ee093415641e980ea01e438581e914a6078c52b41e983ca07a454e435b812e04d477580990a7a009c0df8ef708ee055a13dc07500f207e2126c5710dbd04d668f8135041301e403b8d6a826b09ec1268095004a0054013813502ae11dc3ae86f1020e1c5c0d1841f01f2070c5364157812e026403c807702ae14f43ad878082af025c01381bf00f62ae403b80790ede2b0423987910eb613ea09ac097004e06fc03d80790b6604d40ab8aaf15721dbc5608385060611cc10585130f1a1e443518d710c7e1e5425d833282af16cc04a807b004a01e423b878d0eba107c083835b0de203e45388a77150208241c2830309c2144c0ab8dde883f11dc3bd4135826a11dc3c6877106b7130c38b4135812e009c0df8095004a04d40838a6e826b025c01381bf0b6604d43818abc826b01dc542813500f62ae4181838507ae101420f86770c920d6a3c1c57117ad1e0603d807909f11dbe55784e1158109ee03c80770ede01e403b875b1a9a025c01384a3093a09ec5eb475b8aea0ab238ac63f06651c2e52a8a9b03da2b0a126c07b00f201dc5758ac515121c2c1268d651a9a1e6c270878115ea170c67f87828e07170c6a6424d80ea005403c802709461c5437781a3154607ec03a8a5900f22b140f4824d0e06071c566471588e2025c01381b7156e00547788079158a070c38a8d130ead1c5603c8ac500ea1d6c52c470b9dea1c5425584a90e151c5604b8015004e3bcc38a47818f3e026404a878908522bc420a87809def2bd423a8ab69deb1c5c04b8015004e3bce0dc8ab703863bc60d18aa29ddf3bac03c8ac500f62bac57a84e10f3603d43c848cd897e2332776c1f1042e0ab40a480a69dd701e403d8c9a9dd30a942bc40fb9c1203ec27a4ee787361b3a772c867129a06544634ee3807e325c0fc4ee1809a068c76fc02f06553b760ec8dd4978f02140fe49bd93a22f1c4de45218a42156a11bc0b5046d3b6e2cd828e9ca716347294cc989a61e1c664855a9db33afc392855a9bdf110427f84ad1bdd127e0a2813f093d37f61628e49157e37f466e4ed7854a13b40c64dfd9bfa340a76ac2270d193b4e16282f484f709ec0db4ed1844209c471c4ecf8a4e1d82751c51d099a3a8c2ac4d6d874235b2766c52713f12d061d083991b092aae0a58b408dc71b8c5554169885e05a2664c9f91ab233721d6c413075928062c084111991233650083f71199335e65f83c119ad3b2e28084e49d93160c66a4ec783b20aac15380e1149d302e2258c0a9d3f14546c24b4f80f2087c74f4a4b841e14dc1d085c894930e4419e4a43859e172245bcb23169e04745aa48a99152292445688b7094a22ca455c19512bd22a65218a4b115612b44544a4b894e12e44584a43896a13042638a429493292c52484b11489292e25584bd1495386670c80a69d8b2a9c0868a6c99ff2bc42028aea91cf061c24481b8908b167c26e414f829e041211bc20719fe1dd20bdc17b03c608da41ac04311cd1e9e42287a702c620d26bac7c70f8610543e941678166059a10dc187043606da2fbc5f7037a037c0508106801f0414081808f1ae9002600483330016003c0d24ec3843235146464d61868e3582760c38d0a251416253847e882f141420b85b681a7034c0814ebf844606f20a6c14d02091b162bf86c49d7b147424b4ebb86fa0eca6f2c0e907a131a663e8c69056e3792754c6970db5345615582f9027e3a7a528cd111a2a1aea02dc5010afa11046938c7d0a16294436086c7027a1a6c34b85d908f6015402d468d887e1a3434c8ea908b93ae60268b4280b301646bf80db0061353e23c847518690e3e09f8077018e0e3a374c0b51a9d17de0c581ba89071ba42fb84829d6f111427a4eb58a2e156a759c51709e9395e1d58e569d63112c6d04eaf987e30c423b8bf681a30d6427940cd81a203341e64c5188f23142622c5031889348e1f98d229d5b372c23f4e0d9c1a1682755c25b1b3d373e344869b1b9e3aa672e818f1d4f073c0fb4e1f848e156a6f2c22705e927b621e86d70db21b6c344868b0bb227b2631cda103b2259202dc5030afe387c22084e518c631a41c3847d02fa016a528c4c71bc9016e05a805a8eeb081c52840ad815a1dd26c1c1311b0512060288480995b010c6564ea5848a08fc053444d889a0cda298c5970a62171a751ce330a3a33dc2668d590ab53a867318cf69d3f031c68e4e9d8b8e087c08a8e938556038408c4da58a4636926fec2f51adb08646fe42cf859e0b340534ce5882633924facae713ea2bfa515c2750af125f624985788fdf25f43f74a1b8892066c2354a11943628445154c2f924234bc49f4c23828635b2570ca9115c22992605c51509e92f5e03b807905592f566118c2b0b6a30ba5a1c07b1d252d060a882a896732ce46058b4303d22f5a59ccb3903c607b45a04b39967207945ea4b4b97ce2d2c0f68c1a849b022c04b824c9d3732ac24d48b5899612cc45a4e95814a3a5274cc213043213d2741c44508d63a0c74bc04d08d1341e0508d069d2b024c12646ed80721bb23f3c57503061f9a6c5c02b1b153a4e18380309d1f3a3c53340fd8a1e18dc31a400781fa001c2f54e91848e)) (q (ReplayFast.packedGroup 6 0x2c3a0d2c0431a7505f602f8b29002a2c540038b27092a2c440e2820308e204b40618b210a8e1e043ab860f0c461b543c2412d80be2ca400a8b15073e001c593801d065a2c3402b83d7014e07fc111821f044a2c445898b19038a05f409684710366183c31186210bf504b61968b0d00be2ca41128b190262087c5898071002a2c540038b2704462c440e2805303fe1e043af8b210a8e1aa430f85eb06fa2c7c1868e3c80bf001c593805f08e62c7423a8b1108e204b4048876e825b001c593805f08e211cc58e8475162232546ee870280bf1dec02f8b1d000e0e2a02fc05f072e0e44049806180d20dea02fc007164e007402b86d100be018458a81c5038e2c44587804302fe00c418283111069018602f8007164e00741eb80c11a8e070c588405f800e2c9c00e83d700c22c4402f8b150182351a02fc0611622017c1968b0d036e2c6409882e71a322c841c18007164e150c11384fd1642157c38d8719046d01860038b27003a1e0c1968b0d00c22c9409981a51632077c58a87810a8604b435441df80c22c940d28b190b6a0cb45868133071a001c593801d0f06015c1eb80c11a962c4c3ab81df0c261dc431b8b211d8213843a68b1e834b0e340038b27003a0cb458683d7034a2c5410b875c825b014c0038b27003a015c36886230c3e183c1c481b31c822c7c0bb8b0f061a010c018409b865a2c3436886a90f222c62006c20306fe0d2423b83b70ca618fc3078d3e800f001c594800d163a144400d8cb6801b354c58a87231a322c843b8832d161a17545848b2306fe04bc086834707aa04b4005800c800f354c58a87231a322c843b8832d161a1754584812f00a20e0c2a2809b163a2c8c086843107aa001a096c10d068e04b204dc4811a322c841c18d53162a0ed404d8b24876b346459087710706175458480511aa62c54391832d161a04bc2a283b48f2b0e6c10c875c8e2f0cb458686d1085e04dc592412d825e0f5409646cd86fe0d04366416b865a2c341bf839b07422c7c592816b0e2e10bc1db8b26878f024c1e347919a022c5a3c6cdc31afa0c442794639888a11b22eac6d10ba90cc6064833087172c9c6a9838b162906de1108639036d1e262e18e348da3293400b8cb68c230f5c0e286111629190e247897c8c231d74526460d8b8a15b427945d587ae0402192c1330da1018e10c8da5014e094c1d08dea802b0e7c1eb82190eba0054031413b840602c40bc81b30c1a18442ea8325164a0e0409d848180e6190a192c39f1962065c19b848716360bf41928b268663086468e412d89020cc204dc32d161a02c4096809b0f0b346c5874061991e0c34182837b00c2323a3c1c3d703fe081c3ae8b148387070c0e28b0f192e2c523b8c0b30ee11e060588771961a0cb452643d780ce29321e3cd511499061e0f782508043061c589802f004e00841058b29078e329459283d7163a125471e43c784021dc458a427f84fe15e414680df078d0c061be830106b91dee68c8b2080530894288839f0052029a140c12f02622c241408b18820f0a04083877581ba3a1a3b8c0c114991dbe0dc802f01260cfa368c3810da11d7e0308c848bf7343c58740078ca6193c2fd80068ebb015c06080a68eb704c410285ea8e9b0c346414733851a379a2f6c0b5068201541be80730ca617b475d87230a8e2c9a0b5c7171aa62c541be80b300aa01cc3918733164a04cc21785eb0c9e05aa096c12f025a2c244ef8b0a8e673544246c08f1a49026e6588471091a026a391c1ff0402080c1038b131622239c5944717868238fc58d416b86fe0ec202fc05f012600bc19b4143828605aa1dbc0b50a8e0eda36ac1e3038208e231cc271162d077e038875e834b02c4099854308ea07140d2807100de2c4c1518b0a834b080c02981a50be2345c0bb817d0c720784589850d0546137c14f81de8c8732ac58f438b840e151405a837f00aa0d2438b87230eea07140e38a4d162e2c445878d5b1a122c3458c81310716377c00586d487171c5c3918775038e2c3c5268b171ab62c340e28b111a122c640988545016a081c11d81e106fe0154321863f0c7217b41c5807109be116458947238e4607140e38a4d162e2c445878d5b1a122c341738b188e471c5c1038545016a1e1238bc34906fe189c32c86e880c3006c030470b95ce0d0457c4705979a100c1fe87e88a0b10f4282443186fe10c41a383b68e07006c19f470190fe0fcc44040e5829203921d9cd2d076500366868481001a0cc2378cadb1566070c54f46e3855a052415346df95922b6a2b1c563105119de0e18aac8a2719dc28946a3831e083233bc67702c605743ff467790f2056c40145138f661ebc0b087a089f71b8c28984fb153a144e37181c703862ac227dc1c51531125e0748cf319c61cca20fc34f18b50f3600c8ede84f7147413d435b8ae615bc75e40ed878603a41e6401d86b6007403a8025002a01dc37386ff01da1cf4200801f803e22da1adc095011605b213dc72d06e61562126c5930b55007600e809900520cda0f4c1b70931055e2b88575092d04d66b384f6803b082425181350132025c04a801d011638641264135826a347c03c80770946055c6a682c5055a0bac1ad85710b5a1e620abc74d0f06128c73641359a3e353413d8135058a005401384a3033e07a43828722826b107c6a681351dd6) (q (ReplayFast.packedGroup 6 0x8cc3fe46b78d6e130426589a68d6f21d443d46b38a5636120bbc1770f891a9e3e8882701d224aa33fca031cd519f63fb87d502c21ea207fc7a5105e058c41d40dd81ba03fa33dca11146119de6a68cd28043031c01044938b0a124a1ecc3df07b106ce12f81b28cd3161c5bc427b899a09ea282c57f0a09199e0a281728c770e0c37443a7874e33da1c2c0a10c7506c61c281b08caf091c0fb465385ae3a7202bc0571959190e2c08b2e8c7f02c46c143a7874e398a31dc2cd1c61189e085898c8c432b443ee4613897e283a2f6c9c1139e10544e5409b81361c2c1a3834315c9026e04d8ae3069a2bb2140c56d0aea0a022ddc221037911fe480847f12a10a961528af688ff058c3e643c58986163c197843d035a11fa152c951126e17b448a85bb12d60a944b783c512da254449b84150b0e18b21e2c7cd126e0a944b78587128a0f1414888eb199a199c41189270cba03b21e2c3c50c23164c2d743c5926e2544152896f082a10842dd896b12c6083c62242a592a224dc4a28411078a0a944b687410e8a37f414888eb0f9a0fa46678669104619fc67942a5922a16ec4b58951126e0f9c6c883ab1402251212ac2a504aa3482307c1b91c0e1124235460b8a3a1d822fdcd290ecd16ee35385bb025a24dc4a888230bf6103c20a896f157e37ac14c45fb8d4e16ec0968da302aa24dc2fd8951086a19fc361876712da0a4447587cd07b6249a2ddc9370bf6254415b8823058a25bc20a85bb0dba1a0c67987cc8813091c1cb8e90844733141e18ce1081e048c20440f58b2603d472686e504461df2214cc9d0726023c21445fb92a217b61f487cc886f36746d183a5086d05660ac86b68bd7140c4f685388bab277c4ad45d38512277c15445c39be2168a2b4c5b1131e16aa010c39500410fbe1f78e7481e703cc22d44eb899e1bba270c18508c6361a24acc6f054d124e220850708f9080e1178202891f14042758e28891313e4279821f0a7512063ec87dd13761fa41f689ee88b3140c6888ea908f910c610d81bd04420a9a1ebc4b11ca90f56162852719b90f1e337867d024e10d21dbc18f16590ed61628387870e33121cbc1a11a7a068a1c5c3c10b0238321c4c4891d7d0e1e17b82f51ada171a1b2c30f066d0cd6410892501d21f2a199c36506f50cc62808e5c8627145c3b043118b2e1722186c3871bd90bf667c89f7054d0ba606a811885030c3c19d426d911613044ee423d882619ea11cc4f906de07ea11bca111481085e2688ea0842712e463e4203897a140c2b4875283ff10840a88cf683c707640fd41df960e19dc56041c7952e10bc58141c3858a39220dbc5170b8d06ce4ad8dd5057e036c704828e834b1454758418b848e15820c3c51b1ab905f622c8eda82f324a4074882482ef247c074881a82d7052c723413b8ade15dc144412d848e0bd2083cafd160216d456f409b8e162bba038cdd11521017e10d8e9a8087076427c4021844a37fa00ac0b31aed0036107853b073613e2003c0071499002e10981868013062c0dc400780e211c4004800701362c52003c77b001201c42388015163a017c5948007164e007402b83d706fe0d242a3813b0446029c1cd816b163e194c1818714801301c42388015163a017c5948007164e00741968b0d00ae1b4404880c101862c54590837f0692002458884930016071c5878b1700861df40bf826d050200c4321873305fa0c4c58d8333163e18fc2f6400b80e2017c59480091622124c2478007164e030458a80c31642151c00a8b1d06920dfc1968b0d07ae002c5848717076e195c2e986a9020e2c62005c0091622001c59380c1162a030c5908547002a2c741a4837f015201c42388055065a2c3402b86d1025e00341db86530cae193c31f85d306661b3419a86a900160c0c58d8b190bd62c7c022802116850036038805f1652030c59080c1162a02a40498471002a2c740038b27065a2c341eb842f164a00341028b190b8610a2006c12f06920dfc02a800d0c7617ac0058332801b151c30f82e90479002600a8b1d000e2c9c0618b2106920dfc0608b150152024c048807108e200741968b0d0c22080c004800c80e3005458e8007164e00741968b0d00e22c4423b812d0122024c05480c10186184458a8b21001a080c1bf834900131c5c3708008825b005458e8007164e01c4588847700be2ca400e832d161a015c1eb812d02762c5419882190f2a2c840538b1f06fe0d241d08303164a0ccc64886b282772c440038b27003a015c1eb813b078e029a09dc007164e071400a8b1d08ee017c594832d161a087c1128b1316321d5c30586a8825b005458e8007164e01c4588847701362c542a3877a8137005458e805f1652001c593801d065a2c3402b83d7066208643ca8b21014e2c7c3b8837f06920e841818b25066610bc649407180be2ca41968b0d04463afc7048ddb18aa0a045898019161e32540388015163a01540038b27015203040618b15164208040f181c706fe39a200ac05f165237ec0038b2700be2ca400a8b15025a030c59085470f02007402b86d108e212545888203038a026c31186270c1e19640d9817702f22c3c0218031060a0c3458d8b1f069e3aea04dc17d1626017c5948015162a001c5938495162207141018471025a030c59085470f020cb4586809b04722c240f081a50276) (ReplayFast.packedGroup 6 0xcce1628d4d157e070c2c881b719de368c0a287af01723a44204801b009a0cca177cba3058a1d3455f840f19ba13f417783d5122221fc487891710be120440a87bf054a12f467987990d010bbe177874d92122e8c3b782c519ee221424f874d1a0522165d1876f058a33dc6a6874d1da6340c65782428e9b0b1414c859904b637546f581b31c121d323b7cdb90edd22061628cdb19891dbe26e8dd30edd21fe40a82b5117d1dbe07788150f3e2e020c6c4ed0232098c0c6401380261dba315c0130c550ed600983b48e83004c3a04021802600821c3c013070d09560098254889f004c22742178026085a0c3c013030d00a600980288e67004c39940638026018a43dc0131dd921e60098e8a90eb004c521483b80263a8a41ac013199120be0098b4e9047004c6ec481f80263a92167c013059d0e3e009838e8fff004c6d247f7802634523f9c0131cf10b0600982c084bb004c12e47e9802634823eec0131afd19ae009866a8fab004c6a547cd802637d23d9c0131a9102e600980b88f5f004c6ab47a9802632923d2c0131ab1090e00982428f43004c65340a78026029a018c013006105ae28b8da103b215d42b68d71055a05ac2e2479f81d21efa2fdc4110bf51e7615988148f3726a4159883c894332ac250466d84e605321e3c1630fbd047e20883c719c2339c32d811f0cd90f1e09183c71bf11e662ec8ed50a951e564c384b913111e4626084a71109183600985170ab23ad42ee860d09e635642b681b68f0b07644b280428f07149c758478182d613ca177c4d70de5050e17781428eeb1dd408047679d8a2a2a3a1cc3117ee11e4620440d881e10320d7c1ad096206ba256c4ad0afe13fc2e1456b87ce17ea1e0c3c10ad51bfe0ee82ac8df72d1446443b5858a35341da449d893a1bec52284c313c51bee25b84ab13b5127644488ad095222ca0abc5750ae215dc24e89b902ad1b361ac8c6c8d8b0f5c67a854a82ff11240bf846a8d670b540db46a3918e0fcc46045418a82151c60f462b80ee332a314cdab0ece24fa2c4cb47024a2f1220fc345083d0df662b8c5f06823192040c37d076234b4040445398821514609436f87c20fcc44b436b86fa0222183c6b309110a86024804b08d909a62bf8dee84271bfc18a86fb03b2084c15085750ada11142258db70dc609a47018d710a2e18ac2e28dc1149e352437b820c8543084c18a81d91b423acc293845284270c5440981d91b260a8440882b90b120dac6d084fd0b721b6431486c50dc6095c10981a51042330c3fe4213862a076436286e304c2098c1b58da10d46010c37d8e03001a084c40f830706de3ae45d946c5862a0dac6d086a30542076416f8e93054d1a8e295851b08a709a4701436b85420c540ec857508960a9c371826905be380c112824109ee1dec1b5855c85430c540ec86ff0df6096c3a482a705a2114c10681e30176029c34f844b04d2380c0c382a109ed1a7e021839b1b41114e18a81d904b60a9c15b8d930d3e368422984fd141215f42dc86d90d861a8c7018cd50ff91a8e18a81a510421bbc3fe4047808e068a34fc445062a076412d82a705a21d2453a462b904228241348e03062a076437f86fb09ee3adc6d0881f0aea1b8c1db82a1841a0d846a4426990420c540ec86ff0df614fc15082690aea111415386e3103e18ac504869f09fa140c27b8d9305ae1b140c7820d03c602ec1b080a68d3f282418a857f0b861b14326c2270d4518ae409831503b214fc41082a104d215d415382b7088a10ec3fe82330c56152c35786ab0d1631e47298e01102230546c9462b862a076437182a71b6e1bec27e850309ee364c6e082d713f237d452786f7010a078a150c4b10ff909a64098315008636841cd84fd1042076470186ff0df60dbc40f82690a961ab435786890d861aec0c7820d03c63a6464680bb014e0b64371835f05560a845044269862a089c106818f165a09a4504421390260c5475885271b2613f4109825b1022057c36d85d90c5612f43fe462b90261b342a54213862a3ac42938d9309fa112c0ec82a70e860adc1098a0886df0c5440981d91c061c8c27e87fd0466152c355836f18f2149c6c9815f1022096c3a48db718ea378a1b7c8131c060c543fe82330e4613f4222882104d228242bf85c2860f078c1b7863884d30c543a182570566114c4088da109fa010c1cd81d90dfe1bec15082ab056e1a7c112864d1d9a3acc16c88211c06029c2c68781060e1e0c3fe81ad046609a42a585d90c551e0e25184a51ae6207a3c0c2b31036095c18a86ff0df634840428d8103c62d4c40f818f07861294682464d8566206c40883591b26057c36b866f103a31b440c42a18566206c13181130542293c55f8d930c9a20623a1c4531b4207646db82a70dc6089416f859118ea15e2229c1d90e86096c3a48c751b6d075e22981d709e91df663784f48ef707640fc4771946e28f23b7c0790f391d9e4ab841b12611d7e5098a348ebb104c20889c88eaf0b14153474d826e0a3a3a2cc471a9e2fea0bcc1790f9d150e633854318311d0612e8a2a8e47076475b471b8ae215d424c47199682108a38bc4db0c811c5625d8e568e170fcc67047038a4e361236ac6d51226132c43546ef8afe12d42d146e997b6304c0e08bf68dc3110472946d5896a1fca368c10d14b9158e2b1892c8d9b))))) (q (q (q (ReplayFast.packedGroup 6 0x285a38ac9f113f50a2e746828a877b32bc1de440d8e2a103467645f98bf227a221cc3f30871138e03c807503f5082e22085071ca507466cc84e31b1e082c0e847f5807e17d40fe43ef85621ef214dc7f70536100c5d1429b87de0a6c3fa43ef91ba0a6e3fb88870b3e0a6c1f74887820e160c2d086c90bfe167c14d80ef102623d4074811114ca04a401f80069107056c08b42b185621eda116c22d11b521ee11788d68fef1fdc3de40239952008a1f7c2b307de2062423c019196d20de15987fc904706b447f47f785661e8a3fac2b310211f9e3cf88148f9b165c47443ef95b2003c1f74117906e058c4234025804a045a24ec2d3112d0b8e2cf82e284db09b424e42158b0a0852335c0b30f9905a605981688ccf037c335427d818e199a06fc44701bd037613e80dc8eb735343fb465380ea21ea307c0a10ca517ae25e89ec81eb133c07a4215897a17aa099c2150c1d02c6058875a802b04cc00a47cd86fe35820b4c13302d101666a6805880b712d402d471b9a9a208a380cc2d186a0d0461d46d59b7230fa369cd2711661b1a351c2d905ae1f322a1c2c50f5d15062a0854286230b1418845e58d460ad440b83f31039159647283f311c112e625c8e028a6b15dc2b88e390e350f1e2b283c686df1ecc0f786e2822f00b400b88230fba074c08b80a6851315fc14443298ffa0ad442742898b02160c4c94107820e1b520fac299076906360a5818c837307d40cf41b58afa16e2083c1071b2904ee46782b51049041e083813b09962e8a09dc89110b9041e0da81070a6a1cb402684a31b1634ec3f38cbb054e0b0c08c41078b3e374c09d859f1ba61c0400f810703720a244ee89c513020ca44d382b90da6106c4e643298946387c27e864d13a10a260dc84cb10d106e60dc84bf174506e608381b58512007c69b41078982041c488413b803a128c1d34107899612fc43440ff9c7a35e42e240df864e11a2025ce090371007e07f82d50bca0dd408383290bca03fc2cf836f0fea110c2cc801d094611a468d87f1064e06d443c80310096038c06f813b053a0e846f5833719420de41b985cf003e20523fac10701fe128c0ce804d1ae614c46cd8c148653179419483748fe3110c726830518b11e9e29185588bcb007407f810710761b5216dc2db0a4a38ea06cc25b18e1012e06c804a858f0284047825083730b1c0dc437586ea167c2f28887096a27821bac4cb098a12cc458436f93fa131c1b7888c81ff03fc6ca4329820e128c37242c98372376c5a442c7842a07da13fc7a702b605843fa419f86ea157a07fc3eb01fe167c0cf829d0591097668d8e3f08dd067e2ea80ff04fe0fac08384a3033e0b1c077825d1c7e0dcc2b0855905e213f47478d750139097623784690aea15b4224828f1bb6381c2ad419f8512007425187f1064e0ca412e819f0ada11ac69d8dd48fe311bc23487e70ada067a164c16f01de2dbc5e08335096a144a163c01d09460b1c16482eb0f210a2617d801d0946008670f818b004204b20cfc28b033e0a223c8c5610ed70eec1dc80a684ff22d4744419f82fe3a3207fc59f020e067c3968535009a110c2cd801d09460c9c6dc8c5904ba06d468d803108423a046f1827f01c605bc4568bcf16fe2ea4289811b099603fa3afc093014605c20cfc72d0a6a0134221859b09460c9c62c81b5033e184e1b9818a87cf10041f387f08a530e4c2ac4521803a128c3d98560820f041c13643c78ebe289a136c6130f22184c4448882820f1dac1e3860b0a520ee41dd826d0e02354429080a10592096c4ad8aab0c560be42aa81068a43007425182430a42029a294c4a30ed60f1c457818b02f9130625f84c10a5105f612d82bf12b637544ef817c919314542258da1062922be28a8558911b22341f3888e915b328c7478d748f4b0b443d2485185a60aa23d2c2d3014d1ade3d285588ba70a7424cc25b0ba5113624d8499073a1132023c1f7008e07e21e3c59f053a36e40b78bc10d6e144c26084cb078e2742136c26d09962142448c2b31746132c3fe4851897e22ba380c59f10a226f4260870090a3132c25f83f711211e562be8413198d0e866f583a10ec118f612d82bf0c7a256a3b5c59f1ba51aee12d82a90cff277c147464d882a0f9c04e42e39ba60b8c43f445388a630e2294c851056a2002171c9170b86244417788ad0d8e0b8c45982a485c7244417785c3115a1b1c2ec82e30c9a244c0ec8de11d62359427e85290a56359c53c82c106c6089c15382550555193636385d90d821a2428186bb0c9a29e2171c9110b860b8c33f88f3122e349c35f8c7902be13f415c85830ed6371c52f89131d620a922e1c2ef12350b8e4c08795130e0bbc4c5857d12ee0ac446a88c905c6170a464c4fd0a0614044c18eb1130922fe0a78b9a916f17b4209841b138522ce2808798915b168c6938583131512862508d84912f096c0a582a88e330b142cc8deb0e321d823c0c517036e357c2b8856d0f020aa2445c24b19bd1c6676b8dd483ff38cc0ff87188bf70f9c2fd4889896a2762442c5170ab11ebe52585c68d231a1c3488e5c8edf165c1da474d844e0832340c091193110260a0810487ab172469c85c6866707dc0fd80bb04a50bbe4848ba3058a35343a68cdd157e0bbc0e18591036e33bc19981a10c36052c76b824305f202e43108b39117d) (ReplayFast.packedGroup 6 0xa142cd863c860332ac27842e39cb21eda16ecdeb046e2dfa12cc3f10b0a0cbc20a8cd682471664091420d84b60b546cf41e38b3212620e8ca73054906de643837a83230b743b5417b8142028c29e41518a2e382c0db85c502a21daa091c2d50ed102161ce839f0b9500760178e5a80230074042801109710216008829b11920074253801109d10076008829b003a0c543c18075076e13a203ac1d903c6021c042832500ea1fa438d86e30d4614b41b084f681cf076410681e3064a01d404387e90e36117c329403d862a13f42818eb109d1007600e801114fa168c35f8c791b260a6c01e884b053623e445988dc807b0a6c42588fa807707643d5401d862a00460088107097e0074251845700760b8c123818b1c3e0ee41dd851b058207643ad403b898200460088123058a00ec01e858302f6168c07386c712521e6427f84fd1c3a24920bdc583119e063c6fb8e1081cf0b1421f85a319021b04363818f0cba19bc45680e702f6064427e85c70b9615c42078cb91a46044c0938df91b9a24ba0c8c5a30d821a6c363843f0f3213940e7875704ae0f0449c417b92a61e6427e84ff0b8e165c4a740e78b461b1c2ec881d104a1e6412c84ff104100f6162843f0aca169c36385d7031e22b4476879909fa13fc3e685c680232df401d8301111a160c09182c5087e137c1708c810b461a5401e86c10d8e203c2f2831d0d12197434d86970bb2004409d884904b215242a584e516620ebc0a0817a80230ad4390871f058a33dc4278b3108a206440d68dcd023e1414073801103a10c0601d8811101a399c3fe4259858a0c442cb840f0b8e348c27e81550f26152a01dc03b054a048c0c9c2c50e9d048e3f2882914fa24b44a583fb0fa500ee01d880d1182231c1f985a70d821974462870b024622da01dc5e50fca22c41528ac70b4e1b0436386890cba19bc2ec82b5107204ec5be86fd10221be46de858310360f0c385840706b21c0c598843d165a1d4c35c819303d609642a7803b0c960c02458c7e5054a1e0456348ad848e3a4434684fd06ee36723f2c8b108ae0b8c69386c10cba167c3f28db911ae388c4568920916322c412388d891b70a6409648d99a4e1afc63c86c10cba167c6dc88d70f2a30bc487831f1241235e4868e23123d03461d680d11c4121e60ec8d9f0d3e3784160411b8e1637cc08d8dbe8fcb251c3f289288a570764758852b0f551f9618f87e490970b84109c2b30425207e22588788943302c10d84a088a3218c461875312690d8e46182b510310b3621e82cc864b11441b140b381660c9213fc2e104fd1c6638c895a84ab01dc12a46538176194a1d0c3a11bd608246ea849d03a6207c42581fc8e9f0764763874e919f195c4678e9091ab167c26c48cf858a074c6d1849f0172148c2978d9c916f231c4618d3311890f061f083c0916b0a6476947eb890a36da3cac3ad0fd61e52459cce5075a0adc27e8c629163349c36085e516fa388c43f48af837a088417a45db87ee176a24cc2d50931004e24680128d6716643594081815e0202068c4fd01a105de1e88d2f02ed036636086bf0d3631e457b8d9301b213a2142cdd512b6382414240638ec237ac24e806285433a04150428593be0a1209bce7d026e0a121c3c2cb0b320e1a456c3ab0f29225e1ca8cf89123140414c8c68911b0ad445d4889918a0ad440d4859818207f23c0c2c50f01212e16282f9195e127c05c4849854a13f427f85c70b2e2cc2420c7b7056a1e8a41cc81d101f0ad4463423983b208e2053c14b014d1fe67048dc48fcb0fdc69747d78946190408347b987d22f2236bc70f0aa2026a35ac51315251a4601f8d1906f5163e6e18e3d09ed14be1ca83930b95128628b859708961282193c6911c2106c6193809e80230c0c00881b08a5b14bc29680a68a631b0c20e42cd8b1a06b42558ead0ea50536166853082833b2459983d6820b053408281411b45162e2c789950b1626722c7c58d0b1e288a0bfc1bb0bf205fa2a6c6b50a99058e6dc8e8e809f0a34027415b82b61ee40b188488ce7139c2838dcf0dad0df633988d90ce60df23dcc7d702b620e23d5c2a70dc60b7a0dfc0a5037d19ee33d87aa8ecb2104197884a88bf02944ae441f883e281422f43178aee0c5a20fca0d140e282a1bec2b3101d0d2e1be834b0eca314c1a38c4c86fb0df420f8c4f0692312a3b2c34d06863172347c3ab198119ce15a867282b705740ad89b28cf71fe40b087d689f334c4516436386c613e21ccc39909ed08de50882370cf6104451245fd86c6326a23ac3c30d1d0d4e23a820f03bd03962b0855b07760ee41128d5501ca029a1a8c7b90bfa0d441a98ae48e1f27d43b2870e8fc7370c71e8db28f7317f4574834d15f50cae016832a8f63100c1ff88a68bfb2b9c57c834f15fd017e28a8e9f00be302a010c02105f517e610d83891d6d080e3f187df0fca1ec43f082030f7111d62fe85f888e711cc23a8477186d11ce5f8847317f9215e6008bff0682300a42ac01b0675193642b885510a6193442c400d801a13d23b1cabb0ec62a9a010ce130041122e24583648ebb0244050816c8bdb22dc2f6875d13ad17f62fe88888a8315046358c1d0a8a319218bc575062d196e33c865a91132dac4f54887843214da38acc3717fa11dc62343df87be271c4df83dd13a50f7e38a8e1b07be)) (q (ReplayFast.packedGroup 6 0xcd427f80b91b2e083a05cc56d0b56045a003c0df0d961144003819d04ba11941b983790171045e6dc86a706ea31aa05cc1791a560cd427f86cb0fd202e42bd811703de1d5c38d8563056e0bac2dc85b10db236e429886a6822f07e40e781170b22166445a41179a5605e419a8db10d321b6c2bd84ff0ac616e42db82b705f232bc19f85cf0bd902e63f4857901c6120465c85df0781001e12e8a1b0c8211ac372846f0ada0c6400383351a560954025837903f6073c0e980b9048e150c0bc820f097236c40ef869d10c2197c3f3817707e2219a05cc00708d615b424085ab053a1a9c3eb8c3e800f1b9450d8007059211bc30980ef08d615b412e816f14c2144c37885ab0539001e077846b0ada11bc372864104ba286c05c84e304aa012c1b983790cce091411f80070a86045c142814314c204a4400880304fe04aa0a1c143195e0092142c8b9112620243da88a50366228208bc641041e1bc40ef835305e2298453484c9096e1dc43fd815d109902e6077846b0aea11bc372864104ba286c24c82550d4a02e42f28a61110e144c23f811709fe077a13fc801095e201a08bc1170cf902e6077816f066a02e4530426d82f21a9c19a82691a5509561bc81fc84870f0c71b421183a607e20edcd9f03b2318c3c28ec7064a15c41558de1073621d46468254836705741fa41878b1a16144d2416388da1b5c2238510828f20543cf89088207146c19d802d020629ea09cc953094a253207ec3e307ba1f1a05cc27f11fd018620185c280bb256c6ea81db03ba096c5eb8edd057e0b840d9853f0626023402e835909de058c19180fd0496090c31581470172007c0308ee50406349c36183cf1111018607781a104ca04e40308bab0d42210209ccbad171a2d742418371167502e60d98dd503b6256c15f805d09de03f418983231dba02340d0853f03ba33ac17082c70172018407786a716b902e65ec82f106d202e207ec55d071e0be2030c4df04ca0184108838d057a16d407e40618422137c13289df171604e415d86350c6e01841c1836917c90186108825b0a1a01842388dc282c70d8402e40b997562f845ef842f12a90186108850f0a1a16d42388be3093211e45e9405d9baa077412d81b31d3e12644ad82bf00ba15b433f405d89e606cc28c8dd51d3e02340ed895b057e33ac05c862b05f2155402e803f00c101760d982bf0a3237540ed895b0c560be42aa855304b62f5c0c3814b13be02346758163063210940778db905ba08c42e7805c82c737540ee825b093206cc28c808d062633ac6dc82dd06a209b419e85ed076d02e674f824b05f2031c26c8560811b06cc1898dd503b6077412d8edd12b60afc6758445011a3a7c2798e83093213f428c85510aa60be409f862b017202fc0b1846d084a109c6dc87630c9a2d2c2f6870314b607b456741639b160462046c1b31baa13bc44581b31dba02346ea84ef050a0db41b48d510e5a1f8c2ae80ef06d20db44ad89df19d60bc40b1809b0f7d0a1615f8284858f21c445588d0840725644b041b3857e256c76e82c71baa076c12d8bd70e320a144ef811905d231d400b802d1b16207c0d9856d09f60bc41288d0b01820324244833f06da11b404d8231040513ee15f895b1dba0b1c08c825b17ae31d400b802d103e37540ee84991b1633ac17c81750a56135427d83288a57256c76e82bf058e046400b825b17ae31d4016881f1b1633ac38b42c7858e39120d8c59f0361101e2228d8103b2368402185fd0e361fa47738db710f21b8c2958c75103d08e622282390c710fd61fa840686a719041a941978b22070c66287930792065c07a4793858a1d3c2e38cc50ed2221c0488c8b05f11da63a787ae8e3f0b2c2cc871e8e43083401d471f84b61fe435d470f89a6286c269859505921aea0c2c1d9048e195c023818504c221e2284c1cf0a1104862258e9f19560482385c1071b5d1c0e5538aa5068e2a8a37cc1d90f2d066e0ce819b00611b46149859505391ad65668af3038a2ada351c6a308da33ec2fa855c8d4717bc64b855c8d432d640848b88822f045c0ae8883136113e65178999035a228a1e3c4f9078e287a329c3511afa1c3a112cdb70aea010a01dc4450e4607646c083250e361fa41128db70dc600ec63a8d688c4f041c2d140d18d821afc3378c7901a1121e2438dfa89f30f1c27c42319d1e08c4313810f14d508c63688a6081d708c45c98b95165603ac5c8464b97ce306c0e08c048463043411840ff861e03fa31ec3e307d2223a118cbb9166a2ed40758bb6845b08b442988770462226a116c22d10f626b22f2c0a51a89159625488068a831d8c35a453d807e354412481fc8a77308c154432b802e0caa129c0c504a514e601f88591aa108b6119822c8a5b16ec75f8cdc80bb1f8402e87de8a370cf419d80930d4114162ca85ae89ef32c46fd85c489e30cec61844c1872a14ea12fc25f19a112fe277853c897305e42b185030669129e4d489ab136626d44d78259136d12667048e8d054d116600f823688a3286c018819d0ccd1126224819b08d9101e6df8ce319c10c7620a831c87f7161422c43c1841e15021dbc0ef1702317c603856318a20cd21d7c18f0c710c762c384e71d522c1216ec6a701de0b72188c41506010a061408e7708d10c062198dc90a7109b6251826d0b36302c1808e9e850b) (q (ReplayFast.packedGroup 6 0x374008859f03c203d40a1c1430fa5037606e87d3002208340bc40dd8256167c06e80f483231efc08e85910f8e10343e04143828633ac3fb4143854a115c3e881070fee1d846ea84fd039e0c9c0c783a1028504be3e88011025e1f4c0c3c29d03c504be3e8857d025e1efc18f87c081670a9421f87d10022061c1af86c10d7e1a6c63c81910fa6141c0594191854a10fc083857f1902063c1f7811d095a09a41138ea6830f1f44152843f00220d7c360869b03221f4c3b084fd030d06463e8835f0d821a6c152843f0022141c0c3cb7b09c903d63e8857d0f6e03d43e88179856204ac3de40dd8fa21ef406e80110fda02e20b4c2c10f4a0a6a0b3c36f0ab5059674b846a82a3119c18b819a806b0a5401a414d88e61d120a3c4e71d52124a0a1c2e30f9104de14d8a08806b00d4002413181d2238208fc953128e24a44fe8825023e24e2068c3c301a104be15281070d2904ae02e8010824734ec75b411d80c61f3a08bc5010eed018e3738063022e166416d8151054a048c28e87cb023a1eb43df84b70256158426987c90f821f1412187c682571b9c0318117024604742a886f2823b045c3738063024614743e584fd0fa215fc08e412385b615740c88e3a823b045c2cc86e700c60b6c0a882a508821f4400f811d0b461b1c34b847d034e0a74091411d822e1664373806305b6054415287bf0c161f2c220876109fa190c3e1411780c61b9c08b87d100221f2441d811d0f961eec3d68299035a22bc002411d8dce045c3e880110f9220ec3e587bb023a0a5c14d85f902521eb208bc0630dce085c08b85610f7e1f2c3dd87ad1db2346472841178f761b9c10b87cb0b1a018c3df84a309a61eb429687c9035a10f40028293022e13f428b847d054a1a4c3448e2b0f81045e2ae8cdd11160ee416740638dce045c2a980630f7604ac10b8cdd0f961eb429681ad000a0bac149412b80c61eec37387d100221f2441d87ad0e4a0a643e58129835a001208bc063022d0476008829b0f92221430683671ae5045e3dd86e7074e1f2c3d68ed9035a0014379829880c71b9c3fb824b00c503d61528ba70f59037615b82b91d561eea06bc44308d2362407a40b78f7e1f1c05b87c9099e1bca05bc7c10b2210343e784d10a3a387c66e82c507dd02ce0da84e5056e1422058c10701621ef40d282b08163145470f8840815b1e1c3e4408b90860cbc41e40839d2a341c3ea40819a3614e203fc4ff04661b12036c863032a230a01ac03512cd01460de85971c7100de2bf8186806b353c38a402d8d5202c430f401586fe0d0405783b300fd00165598d5102f200145fc8051175e04ac5fa842f070200b4054806d0762194432786550bc6181401a816900fe000401b801517a22acc64b8beb0452020a01ac03516be01445d7808f025100d60958bf5000a2fe40288baf085e0e0401680a9006a0494732807e808339943764005956601445d78005016e2cf4040812516be010465a408181022fbc0958bf5016e2cf40608beb005a1bb42f486590c762ff43c4812b17ea02dc59e808117de1bb42f3860501822fac0028051175e02cc2ba85710152023c5f682f305ce20c40b28775026e2e3c07c882a81032fdc55980b7167a01445d7808f010202b4559800500a22ebc059812b17ea059c303865901ae022c182866b17e1035e0958bf5015a01445d780050166059c30185e3156602dc59e80a900fd02ce098812f17da03745c7408b816e2cf400285710aee022c01b803517a22d7c06b8056815b01445d780050aea15c4047810d0eea2e3a040c12502522d7a002c00501022fc40a68b3d156604ac5fa80c117d600b40568bfd0c7619442f18142815b01540958bf506fe02b43c48bec815b02fc5d780c117d601b405885e1028502060f2800502562fd4049808117f600b4113854719620d9448b84910abd02062458cb0800b04ac5fa8bf9000a10bc040400597f200145f8814d167a0204036805502562fd41c0802d0152077c059812b17ea0e0455980c117d608141008bed17d2051c32886490bc602b45f98303061a045a056c0a9012213bc0568bd11b360784151811d010502ce5fe80b303c9077e00a86bc816701b402a812b17ea00b4103854501660202002cbf9000a077c5f98ab301822fac103820117fa2fa42778cb2823b04745d241df82562fd41c081470ca219240ef81e597d6030455941df82562fd4102820117da2fa40f281df17dd07962998405022d077e0498d88800b00140bccb3d029b02dc5594147805a04ac5fa80a9076100160028081975e014605f8ab2800b01b40958bf517f20e04016809100a2191c00a8001000a2acc0608beb19562fcc040835d03c207b40f284df17a2366c5f44051805a04ac5fa80a90d7900b60958bf50126051c0168bfb069e0142016c147090e00b45fe40519b122fba016c12b17ea0e0c0a380a90126023c6558bf3066e01cc016801b156605d406080b702022ebc5f58b3d171e050c1038051025e17ca0a3c12b17ea2acc5f883411c7e2fba0a1c0ad1a362f42095c0c3156504a608e82e91749045e1518ba48173007c3a84007828e097406f80070c261cb43294007828e037c12e8a1b02f2001c221846906e602e462485ce817334ac05c85010ac6165c0a6876103d102e65838107049a1a9a003c00708d215b42ba81791a56) (ReplayFast.packedGroup 6 0x35c4694103820604c464f8ceb035e238c47888df03b6010a0d7c0b319d6327c30885af0ae2018409881af020504be0978862835f0844069893d035e218a069c0f901a5084648d885f035f06bc09482b70929040e098861119d6084447640d3865e0fb40818b9f01a62dda108c12f10dd081e62d8c6708f2300a0dfc2f503de0a9a0c2c33b067a00bc0df4147830a1a7c6d086cf1b3d04c630889250c2224d46758611193e25a441088e901660f6c090c41501990186030861106690186030813119d6184408e8005035a2182030c061193e04c443981ad0c2233ac0904061826216bc2d884a30ada184464f8ceb040e018443181ad0fb236ac0a382a504220e243be421188423012103c13119d601841ee8415016603e445f8c3c826304c46758810826333ac09880b28027166461082d5182a09ac0a580130b8d031e68c80c7046103ae0758bbb172e04245b441db87ca076a102c2a5020e384206fc0df003901fe258807e8327101c0c9872081cb134c07241e3846607320efc86101d21ff207ac60b01e9076e1d58310836703a40d941cd89be1c2a0e1c0790fd106d671f869083570a242c541a9823e25c20bec3e1071500e602e817c802b00e400a41a7803e349a0cbc6f70231059e0f7855b112e15820b1c45f05fa2f5c0b3403b9dd600ea0a1ca391335050623383791d21039670f818b072a091c70983bb01be114430980ef08d215cc2ba80e500490436309872c819b20e4630804312a601844aa8867019a23940088299129a0084266894f035a035a066c06112aa318400f80cd129a017410282a4819b01844aa810d129e15fc00f87c710ce010c4a98c611072243c20185a10d8e185c32280cd09fa36743b083a512ae0d5c1aa8507063211e415283af0395033641c804312a61f1c09c806112aa243c2018b0110723184021895300c21f1c4aa801f121e100c0a080cd1d220de40b140cd90723184021895300c21f1c4338955003e04344878403028215444a7857f0b421b1c30b86c10cba0b840f087390e76063c23381cd039606ac0d4892115f21b5c56c8ae7016a38f41378321063608ec53d8623019a17420a0c25d15fd04360308955003e318402189530c16255c69386c10cba04343968319032d04360308955003e318402189530c16255c69386c10d121b1c41c8247129a070c152868d1c2213f40c781059b3a0ddc748406180c220e4630804312a633ac08681050273346c29e410d8dd631bc32b410598c201844338ceb129e23940d68481157503b617685bb151a2aec087810d14c6180453740d7825a16ec0024061921e20e4630804312a6219c51f80b309a2062c68c8e1f0a3e0a444728931020a035c07c894d098629fa021c0b30086198449f881d124212040764007800e0a946308edd1071010e2ec80610a7e001c15288390e7a04e44a78043080e2532021c007054a112c41c81b51d62010c27e83710a96089c3bd41398a7e255c00382a518c220e439e84710a06076c20382b7129a294409c818f0e9a152a030cc61000e0a940c98838800f318400381a70282253400384df1072318408386d312ae1d84059806109fa169c3cc86c68283001c13284df18c20b8439c873b0282110c2cd84eb10ce25540838dd512b6073c0a18deb12ae14046d78c7d0a16349c11a822b027a1b0436382bb0d3617643188db506d615220a0c00718c205040d3cceb12a905064a7800718c22dec134400790ce001c4aa88e50282253c76486c118c2069c2cb81de834f001c4aa88e51d921afc63c81e312ad065e490893107d632fa003c92118c2081c4a688e5127e219c1e180070946133c0d3894f0d2611042c681ad0d361ae46d88257039e1d5c1538957056e0fea003c83918c2081c4a6886711ca137c29f8a1b000e0f244a781bb09fe06b42588196800f20e4103894d1436318443388e509be14fc48784c9000e253c0dd84ff035a065e6048197041d001e2c98443054238fc0038a68834f081c4a688e5099e069c4334207921e12ec102c93f121e2484240847484031e94755415f8d62057a0f4c4cd00bd079615b8eaa83c718a463f41df903a19bc32e859f124236e4111893e83872554095894c836b12f443341a787ae253a0cac4a30f4e14820c8c241042105e616285970b8e149c3b7825b1c0a1aea0a1c4ed1dd104be0d68121800a047639288ae815f0a741454041815e010207ace130e3e0e1a05bcc9f05da2afa059c0b30f92018e03187c117961efa031c7f701ba018c05b87bf01ba1e8c3e0811d0fa231ec36086c90cba1a0c3e28ce10f8e0eac093843880c71f2c06e811d01ea1f4420e86c10cba1fdc3d187c100c61f140bb8ce106320ad43db84db1ae6001a07ac0dd0b221fdc03181c30f262102059c0b301bb02b43e940b18a2a0482056c0dd0f821f0c07e85b31aea1f1c3df83d90d9202b43e88cf11c4e1f2c25180b0815b0f6436e866909fa33643e582590cca0c7c1d280ac81bb1f043e180fd0b0e16cc6ba87c70f9e03d43e487bf075618b418087d101ba1f2a07ac7cf0b6635d43e087c719da1efa06ec443099e1efc3e184690f820c643e38cd90de61f3c34787d2816702cc0c887d08167167c06e812f01ba167c00880b30f960a9407a87cf0c161f4c2be87bf119a1f0207ac0dd002203d43db814301ba0a9408386d281eb)))) (q (q (ReplayFast.packedGroup 6 0x326c0bd814f005205b46d1414f8262091c0a381f906ee15740868371193605ec0a781190cae384c0a882ac829f091c0a381f906ee1574098810d06e2326c0bd865708c6134c13182ad18ea16742bc4147848e07e41bb818a821b1334086413181ca0b1409840218532008205ac0b50702051a05bc295016d053641188dc81eb325c2fa846e81db148c2948d7a814f165c2c889670b320a54375814d000a16f407a80a680c71e047758517106a1acc22282951b721a8c56c405f829e09ec08f814f019a167c6dc81030d921a0c02f8deb081e018c2198cf30756205202fc59f1b72053c08f80cd0b36040c36486830d8e176400f82d500be03b20a7c443029e056406e80cd0b3e36e42cd81030d921a0c2ea8155054208c20accd1b1c7e11b20aac1551b5610d20a7c59f1b72007c0a78d35187d053e26680cd0b3e36e408186c90d0636ac08f80cd0866017e1d58ba2805b017c016414980be18fa044c05f0111051e02f85f0827f2b840594135841e13041ca8367060d02de05b8966826301cc46d412f9336269411e8998823b0f1432d89e6822705240a58abe821f115c70a410b8b2238cc28e84d10899030e24f8e4e817f1494120855a815715c43ab83850b2e0b1429b85cb155638ba054c19712b5010627f8adc806713bc1bd40158156354405f8bc50182305c0618c3b015200fc5a38c3500aa0dfc65b8d1b00ca38fc0198bdd16e230b438081ed0b120054059885f008208ac0ac40f989fe25b2062c5990b22025e14c80c50b32165c08e8097025a16642cb8591000a03d41ba812d0b22165c26d86d4818b16642cb8591023a001404b80f505ea103c2e5821905ee03146b782510a2e0fac0838c3e81eb259c27c8143082202da04bc591021621c42cb85990b220474002810b05ee055404b80f501f206b4477410b8b32165c17b815501ea15ac06640f98b22165c4b388390bf6250a07ac11d126a00140978862816f2654094889c812f16642cb812d01ea004407c80b7012e287205bc12d02aa165c2bd80b71132285451084c707ce21b205bc12d0b22165c05b40f98b3203d40aa859701f215ac4cb889f025228a207cc59901ea004409681550b2e17ec07c8097146503e62c885970ada15c407c81bf08d503e609684da81eb04b42c8859712ce025c05bc4db000a165c2b68469016e02140a685bd014d02de6508425014f310c23b8c32812f16442cb88a909aa025c62180851941025e2c885971152135462185bd029902466628aab110101be1c980a680d703bc0b78091016d017e087806b012e042c008805f0f1e01bc07a84a10e7d01be0358097021600443ac858300de189a07ac06b012e042c008805f0f1e1d642c1806f0b4612cc177405f821e01ac0858097002201bc69384a3020e017c39f84b50e2501ae087806f012e01ac089873f107603d407c877318e61e2a07cc0970afa069c07c40f5812e1c740d380f48227167c2bf86ef0b4a02cc3d8885e821f043c03780970dea31dc3bf410f812e01bc08780970b02160c0858754821f33542d184c510bd042e04b806f0207007c1f585a681f3025c2d186ef0946041c02f873e81eb025c42f87070e22160c6dd407392b6023415f825b048e368c09f8caf061615742b084cd01ea0bf2037c6c10cde01bc03987311b1a1cd204bc0f9012e1caa07cc00f0e9503ae6998c6d02260d64112409981d6026454a40eb81d60ad40958011034e1b0434481e108ae0bfc10240ed8a9217342194099813203ae0f0831481330334008801f01321f6c2d340998b3e004400f809903521d8427e86c10d8e1a2434d85d91c2e29e40758ecf01da2cb443540ed80221d8427e859f013206a436385d903d629e2075c2a51cc2081204cc011019a007c3b084fd06260a9421f87db0b4e175c360869b03cd025e15986fc80f701e403d8097013204d2038c0710165035e0088b9c81a721f44058161114d02de3538b508123056c33d4067830606042428cbc80c30fa4059400f80c2019c00780611c8e06d2030cceb001e053c05980ef04621234645400f81de024405980cd07d233ac06b800f00c202dc67e8628816f2dfc5d08109179d01860488061016603341f480d319d60bc43ae80b71ab605d43148e4b0c95035e0488061016603341f480eb046202dc06b40eb8cda2afc06bc62915f9034e3fe8091016618f40ef80ef19d602cc42d80cd01f205745a6840916a9024643180ef01a602442c985ab1216133c499891d17960c7c5338e3f16e9034e40c80b301d22472048c0b3121624d467580d711c606b40698e3f1aa2146c0078d19012202fc0de8857021e042c5c240d380c233ac07680d31576043c0858a8d081229ba06bc90b126a018467580d701d6383c0dd8103025f06b4471410392162aec1ff80cc81d712dc5338a6907fe16a44c881ad14c606f42fb875d0461035e4858d531c7e00fc6a880651a36146c0078d19012202fc0de80eb01ae06b40e0899107fe2d6a06bcb6316ca0d345b040d398de0624153406d80da24ca030cceb0c2204c4030812f11c5018609880610c2233ac06b885b10be034c05940d7819a1844675811d01ae16c408184d30262128c2d7856d0ae2184464f8ceb025220444468415048e38540a382a5063a19cc48840d78b62040c26981310c22327c675891b11e2258419781ad059a) (ReplayFast.packedGroup 6 0x40c360869b0d12167c159894111f2002c0958dd512960a9410281cf031e397419884fd020a06a204bc1030d7e31e4360869b04b631c402f894280d700ac0ee8261090a01aa048c3470109022e1a6808480f701ec0c940858f3a23cc0078919010a2e8c43f872f02560174488803b032502161528919011621fc0428011174637540e981cf12b60afc08186c10d361a240838e110662063c48b810d1b4632bc315408b810a115c2e14085854a24645d1800b1236244448c887f1746008448b81070a02142c0668413121900ee010803b001101fe005831480d7098437f406380160c54031800b0b3e061a031c0630022002c5ce40638016012c3c1817f0b3e0a54002821301a5012e005829a806f012c0058591006e15ec2cc892100220a6c48e892300c606a448f84110c5a242201bc599009600440058b9d0096166401b800b0536164403181a8806f1664025800b00222e742bd803700961694360865d00d60c640bb406b8a7e1664025800b053635cc2cb859109b5016621e8441148d012e2c8892b009606a402c807f00d6257a03fc59110e216642cb8967127623bc08e891880b31644312404b8b2216642cb8967009621c449d88ef019a15b4258805911a208bc03f86710d5e152c27e80f909e61b344a4407f90e208bc4b384b10a7e1a1430a868b0ea607241eb895f031e1c5c15240598ada15c402c82a51b3e16fc6d040598b2221c42cb89670b3223bc03f8059120901ae0b58008806f16446dc400b810a167c1628097006e01ac01082c5198a0f544408091091a0be40a58575055636040e1800b03610216035803700421664165825b022a017c3b44071820e0a9459886e1117501ae02c83b50e3234da02cc2c5018900de177803700b201ac03882c50e9e022c2b88cb90156028c297808502320cac1a5408b8c1e150a038c06b006e062c1238e1f017e0b143ad8e4f018620ba035c71900221bea02cc0590b2e167c0fa40599bd605e424e80a9074100de46a8845058a33da01ac4d3001e15a2004c009014e1082004c0a700520084004846b08d200d401b87f10ae2164c2cd8059060a0cdc6248c83014a157c0f787aa80b30a54002829b17ae126c28f836f002a21c436f81c51ab633ec6088c0f16ae0d244ea4015802a2b6a01bc009006a00a423580a700420a0401b829b00b201ac0b38e6f054d01ae14a8db91d5e259a02cc021006e00a4004816508d211ac053845f13ee037c02c82df1ce6067c0c84059812a1fa40b140378052002423480a70042096c02c803706120a34141827502b201aa01bc2d304b60824014816508d211ac010819b00e20ab407180db01aa1d0401b82491d0a06e40fc40718052059c235406b82de01c202cc25b0052002423580a702ce0a9a01ac029143600d40dd825b093100d6014816508d2286c01a8de904360a9c38d830502ad00d6014846b08d2286c010820904b6166c02f8de30e66038c1548d09147e01aa004c575006a0a9c0e98443088e15b42b980a700520084004808b00b21c3c736408b80421aec14d405980420cec0148a1b12ce01640ce846f063201142538db90566022c577405992ce0cec02c828f046e0a5405b8e7f0f3500d60538021006a117c051809302e60294221856d0aea15cc0148a1b0012036414e80af050e277c00b82ad192a059c3788513178611645e240d98ada00a42d540358aea110c2b68a830886029c2ba82fd17ae15b401480210ab6092409987a502d239b401a40a7805202fc05385750ada2f5c07680e50b920b6406c40e597ae00a405f8aab01b31ecc3c840a78042004c14d802901b20b6405385c101da108a053c02908d20dcc719802908d20084009829b08d6036405380ed05b215840ca82490f6603d40b8873d038e2bea053c0a70b7e32242ac40d9805211a423580bf004233dc06c85cb0b92148c21280a681b33534014816508d6123403980df0fb901ce037814b0f4100ce2ad85c70d6e1712014c0730052119c06c81ef03e600cc6d983690ab900ce2a8803281b301cc014846309ea326c2a9861880e701cc0728103099a008400980d881cb00842698a0881a7053442e4073804200ec2698021026d012e47781ad10e100de6878171027d00a611c84d3099a00840a0844908da012c2ba856d006e004c07f829501ca0a6c6dc80290e86259a01bc4cd02821124025823909a60084098829b052a259c01b889502521fba01bc021099a134c098823905360504224804b052a00140398967006e04342368575025a111c2b981470552277c5c38bbd04ce26844d28507025d01ce03980d2828f0a6c4b3845f05fa0ce43a14131804204340a0846d0472111c011856d099a112402584d309c61aec3d283b906f600fc09841438d7e31e4360869b09d2364c6388af682831fd4269802102630a746dc8ad8825b1a043af862b02e2214429d410d84922f1a072c4d31b72008401f829515b101ce4b38143035a25e40b0882c8053154c0fe402180e6039401084d311b600a410e810d1b3a384c161876a821b134c14c8147048e04c401484cd021a154409682fb05460a7c11282fd073e05043bc8d5b007e3a420a3c4fd0052133470484d3094604c442f88df028e04b400282b7035a259c63e89e4828f134c14c410d843e390c25f4029828e04c4086824703f237841bb855d06e2)) (q (ReplayFast.packedGroup 6 0xc400385c70b8a0b64021876b00d6157400e82d909ee108c6e08003055a07c41bd832b1a8201c40274003853e000c0fd80870fe5001e0008063006215442a9801d03fa04341bc808706e2002427b87f280070de477081fa8003009403180030ab2148c2b087b300260b6412484fd0cc62214053818b006200dc00480070526095c03985ad05560a940e78000804b00942c8805a804b0c54001856119de2214162861b198a092c6a680728013001c55587fe800f17142e482d90ffd000e0298009017e000c2b7859900a1000e05f8063001200c40018033000e1554637827903ed000602e800100b206ac0258d428013019c16c805302d60da4051808f004a00240508095006200dc2e385c909fa15540a2806f1556030c1558577039e0ddc1b981fd010a0cf418b818f00ae0124384805f009a2bda029c06705b2023c050809500a6155401985cb0ae201bc1578cb90105014e03382d901423ad402981130ced014e03380c300a5019e03380a50a4a0b5c717406780ce1daa026c04d064d01ae08c8c7501c23342033c07700f2034418a80638bba029c70a405f900a1d9435a404d8aca035c35a403181aa010c06a805a804706342e3401d8012385437b801d00ce008c0188087009a0dea008c10d00ea004407340439b7204e402180ef14cd0006000895e80b3000402c405d8002259a02dc0010c49014e000837c8097000433a404380021a9a01ec001141100ee000892a807300044ba40158002209a005c4a90109001e2cc82d502a6127467b825b0552029c276825f0231000e28b85dd0065000600180010096018c005800712c224cc04b841b03ca02e2005c04b00020234000800300c602640254003862a0004001805d0075000e09d807f158e000c59887471b52010a001c003002a096c00080030896166c2bc83bf0206001c0318961012e0f1c03e400380be012a000c04b0006000403181070b3e099408186c70d9217642ff800b1baa0afc0e7805f041e382401c80ef04da248420f8b7316ce014c49480b30a96152420083a90292044201cc0031baa002c031859f039e09b4083817d01de083c1f58b8303a224f2010c3ab0109002e00180010042018c56380cd05c2041c0058097102e0fcc08186bf18f21b04337865d04ca338407b83ad019e37ca005c0cd00420ad4460803d012d000e001800100120c52001c0630002002c08f829b00be364c57b805b09d1000600080070df5000601c82a5000e253400081071a4e1b24341800701661ee449940018002041c69386c90d0615f40038da90ea2031427e883f056e001c1f98d23086e0b944194001820e349c35f8c790afa0784005806b002a099408f841718fe07346e381e3083208d41158d270d8e185c00382bb0c5e18c4304808900a600040018199039501ae003894c8073001c03189608017002c0318872801700e4194857d019a025c209806b0012002c437406b812e104c39184fd0fb6027201ec3f319d21b2434186c10cde197408d4039800e21a200fc25b03b21faa008c209034a0764100809f064a163c1b0851907720e8a006c1d900d6011a003c0110072115c003801f001a004400f8007007a00e422b859f013216640ff851701b1026604b8c6102061b0433780db03ca026206dc0eb1279003670a800c803f04ac003400b8c5a0212003c01102061b0434486c7003e00e41528205031e036c45680db00220a9401c801f023e1b4c00581030d82001c4968e250109036e03180110b3e3184081801f012e096c6c9814301ee166c15b85d2807b043c01c400d823e040c36385d90d821a2400f803903b2096c2058749055a083419286f918ea005c40f800d087611740c781f7044e29e401e8d928133007c07b8096807300e4152812b062900e618a801102061b04344801f0016115c708820301320c5400881030d821afc63c869b04b631c401c88ca81b3136401940d7868a2ad40e28aca81ab16442688a3f021633dc719851d044209c4768853506b60e741b240d1858a0aaa062c1070a1502de20583328137026c042409f84123aac0ec82010f520e62038c01900361152025c59f00960a641f58d1b15b1012e00a803b010a012c3eb80630c720c64775840716fa176c1b1404b802a021402583f70076167c04f83190fae169c360865d0d921a0c65f83d1023e2064093842d0199012e04287050076167c0d48015010a012c152892d0fae045c1d58920807700ec00a8009020e021438280710e5a0c6405b85a680e3005401d8009020e018c0428705133e16843638697054a2cc419480c5056a27fc03840c59052082c40840b78d82197438280c48077005401d8015088a018c0428705016e128c26682890b42025c5be8ac701a220e2062c0971a5e2df205bc01503d200540428705018a13f4031899f1ae60c642d280970d821afc32e8c79016d031622281650246190205bc0631a5e24841d6892c802b035c04280150022002c4b088690996349c35f8c79019a0ff437d82470f2a025a00ac01110d2167c26e80850996167c14c8014815f130c04240ab895e0212054c31f0109025e40d82b311f21cdc44480a91282008400789490016025c20382a4812f206c44482b311f202a44a0800f1292002c4a58021128e21942638097112102a640d80a912920acc00788f88153115c008881b1112) (q (ReplayFast.packedGroup 6 0x116c6e5847a800700a402c8003001a001c058805f0946015c031800500220a94220854b0d5e1a2c015876c8023016400680070162015c03180050006019c22280b302b2008c56780991601003602c800d002a02ac031800500320044033401980ba016c05580630956019c00c8033016603bc6a980e914d1005602d80670152016c02f80b10946000c00a86ad003a153a00ac0b10946019c344865d08b6159c31083cb00cd003602d800300b2017403382a5015e02a471486890d5a0034738805e801b0a94033807d00c6021c0068011803202cc2a98d530029003602d805d015e019c0548e290d0e19e421f8e53005e014a001c0030022018c03e800300b2089c058805f0946009c00682a4804f019c02d80a9091e007601080cc8023016c113801100be0066059805b00ce02a4011813915ce3b8412a400380ba001c058805f00ae000c03140118a7e0042001c53f01620074113847100ce000c00980a1019a00d4568802118060ddc01983bd03fa2cfc5d884630bde04941508a66800714fc001401580462c02001c4710005004623880b108ae135a001c0150466018c002858500f208bc0268067045602c4251801900a6096c059801b002210f410a85eb1a220adc09e8eab05760a943198003016a152200dc07b004602041078b00802b25cc1198058802321a4119805a800b005c05980b1002216cc0168037007a001c00a806d09fa11c401c81a1003600c4013800501f62a843b3855d0b6a025c554403d88e213f4028807f1d6e36cc22281591c12370c06e8015017236b455840378b6600dc06e403984b600e201bc02d08e213f401b807f1d6e36cc22281591c12370c3868aba806f004401680b109fa006c00381a1154e11c412d8039006e01b201cc01d0f1a0c3c2ae808d067d006e68c8d530ab90046016801b000e004200dc0ad09fa02c400d802c806f002400a8aee8037075c75587231b420b440ec8037003613840238ee3014a08c201bc1d9016d00c654c8479154500be0388074805b141c152402b801201aa014c013002d001613b8004804f09c4002401d80e6001200dc2730009006600282650085005e0218004801f0acc40c4005801e00640028077009e135c2b68158800b346400b8005003603042fa80910116325442a8c26800b009c00c803f000a025471f802b0052024400e8429002d00ae65581b6803b00fc048801d002e30ac60685ef07a607f405c4029803238fc0028c270116346400b40278032001468c8017004e0244045804f00e201dc04a8c270072027401b40279c7e006600c807d005e005c0028a4906e600aa00cc00f003200bc00b4019800a0254524802b06ce009c00c893500622b6c26b8461026a13cc02083de8033009c4f98ad114310016002800f80de013a002c095000a14fc0038077009e01c400d8c13001e15442438389002e30c41bf802f00aa00a46148069008a358c00c808903462f0461286e90059006e03b8557002e00bc06085f5192a30a400d802909e1003e0028ad91a321572002c005187a02542104005800a24d404a80cd082a25a2002c03d187e01840328005012a0264609804f00e2023c43981ad001d023e0308095024201ac425820e80cb027c1c4406180c21d0c027857100e210c2030c40f013e02540c2833d014e02741c8845312fe21bc09489a2807b128c03b402f80c200bc01e406195b2022c56940378122309c1cf839d18562f542158956805f024456c402b95aa0074569402781fa01844904019908e00bc047802b0032009c08c87dc804f024c0178027067e019400383cd013602f405d8019072e00040448071009e09c4240803680cb02c401384d700ca1124024406586e602ec0328379019502ee0588093005e009c19f80c90176026c1e6800708ce075402840b180ea02c403b4027804e00ac00c844f018601bc047877501e2031c05940c3805e031402b8093066e030a062c06f00e9030e1e6809a807720dc02e400f801e00ea05fc00f066502de00780b6806b003c0694007806a001a05cc00f045902c600786d0815702c400340a7801e1792052c00f04a5028e0078b9c814314b4003409f8a0a001a04ec00f08bd02660078ec2812f003c13e4095993e001a046c00f1d2902260078e7a810f003c30e4085801e13a2041c00f1c0501fe716800680fb33640034079801e1c9a03bc5b1000d01d62d5800680e716a400340718b2a001a037c593000d01ae00788f680cf003c47a4065801e05ba031c00f11fd017e007890280bb003c42e405b801e23f202cc00f120d015e267800680a7003c46e4051801e093a027c5af000d013600788bc8067003c409401f803e205a00bc0b315ae0cb40328cb71aa22db400b808f020200ca025c00f1b25012600783148087003c149401f801e2cda008c00f003e1bdc008400f801e001a01ece7715a900ee4bd8233134500e600384d1067900de003800f02de1502001c6ad0d561a6c63c800280672e640848bbe806302ac012886e80530d040424025896e0212011c3f9010900761a18084802b0fb40424009865e0212003c0cd00761ca404b803b000e00dc0668015007a331420784970165001e04b8039019a005401d81b30165000e7658dd71b8d000600083150f02000430d82c5006e008c662400182d600042c88042800333bc03180010052) (ReplayFast.packedGroup 3 0x76000c058800100ae0212001c0cd08e21204000800309fa001401084ff054a3adc6d98e091b860da410340058002001c0414003804a000400380050902000c00b80b3002600244b940058002001c01284710902000c2d9800501660024494801b0275002611980210a9a369a000c0a30092000404180030566002400080b1094608cc005850102be397c51d86ad031e1a6c19881cf017e102c408400b8006212c15240098052012a000c00100fa02bc004892d12d202a421e80b3004603cc000892d1bca20a2004c07d010a1614001801f0152002400740038006013415a8032801310f400580050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20967 : (runProg 6 (evenMask 217) (s20967,get4 s20967 0) p20967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h100 h102 h107 h110 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have u108 := (R (R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107) u112 112)
  have good : Claims4 f s20967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4909 u78 78) u84 84) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1132 7),(R (R Z5773 u106 106) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2261,(R Z7614 u108 108),Z2261,Z2261⟩,Z3447⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5131 u84 84) u100 100) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1384,(R Z6763 u4 4),Z1384,Z1384⟩,Z2642,Z3761⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5348 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1666 1),(R (R Z6880 u4 4) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2827,(R Z4104 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5448 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),(R Z7168 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3021 57),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4947 u26 26) u78 78) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1172 71),(R Z5808 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z7731,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,Z3546⟩,⟨⟨(R u71 Z330 71),(R (R Z5169 u84 84) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1485 93),(R Z6797 u4 4),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2665,Z3808⟩,⟨⟨Z657,(R (R (R (R Z5375 u26 26) u90 90) u106 106) u112 112),Z657,Z657⟩,⟨Z1727,Z6896,Z1727,Z1727⟩,Z2858,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5504,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z7287 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3092 u58 58) u64 64),(R (R (R Z4733 u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5023 u78 78) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1212,(R Z5852 u112 112),Z1212,Z1212⟩,⟨(R u57 Z2518 57),(R (R Z7765 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5198 u26 26) u90 90) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1581 93),(R Z6817 u4 4),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2681,Z3859⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,(R Z6978 u108 108),Z1819,Z1819⟩,Z2884,(R (R Z4298 u26 26) u90 90)⟩,⟨⟨Z971,(R (R (R Z5672 u100 100) u107 107) u109 109),Z971,Z971⟩,⟨(R u57 Z2086 57),(R (R Z7449 u28 28) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3256,(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R (R Z5078 u26 26) u84 84) u90 90) u106 106),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6733 u4 4),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2589,(R Z7829 u108 108),Z2589,Z2589⟩,Z3712⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5317 u26 26) u90 90) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,(R Z6853 u4 4),Z1606,Z1606⟩,Z2735,(R Z3903 u84 84)⟩,⟨⟨Z774,(R (R Z5407 u26 26) u90 90),Z774,Z774⟩,⟨(R u102 Z1900 102),Z7099,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z2930 u118 118) u128 128),(R Z4422 u100 100)⟩,⟨⟨Z1076,(R Z5699 u100 100),Z1076,Z1076⟩,⟨Z2245,Z7536,Z2245,Z2245⟩,Z3372,(R (R Z4844 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4918 u78 78) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1141 7),(R Z5783 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7632,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3491⟩,⟨⟨(R u7 Z317 7),(R (R Z5136 u84 84) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1390,(R Z6772 u4 4),Z1390,Z1390⟩,Z2646,Z3776⟩,⟨⟨Z547,(R (R (R (R Z5353 u26 26) u90 90) u100 100) u106 106),Z547,Z547⟩,⟨(R u65 Z1694 65),Z6884,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2839,(R Z4138 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5452 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z7206,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3031 57),(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4951 u26 26) u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,(R (R Z5818 u109 109) u112 112),Z1184,Z1184⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R Z7744 u28 28) u108 108),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3575⟩,⟨⟨Z334,(R Z5178 u84 84),Z334,Z334⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6803 u4 4),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2669,Z3825⟩,⟨⟨(R u30 Z666 30),(R (R (R Z5379 u26 26) u90 90) u106 106),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u102 Z1757 102),Z6900,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2863,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z921,(R Z5596 u100 100),Z921,Z921⟩,⟨Z2038,(R Z7392 u108 108),Z2038,Z2038⟩,Z3106,(R (R Z4748 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5040 u78 78) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1224,Z5860,Z1224,Z1224⟩,⟨(R u121 Z2542 121),Z7798,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R u71 Z370 71),(R (R Z5202 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1585,(R (R Z6829 u4 4) u28 28),Z1585,Z1585⟩,Z2685,Z3863⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,Z7030,Z1824,Z1824⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4303 u26 26) u90 90)⟩,⟨⟨(R Z992 u28 28),(R (R Z5679 u100 100) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2151,(R Z7464 u108 108),Z2151,Z2151⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1363 u28 28),(R Z6746 u4 4),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7847,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3719⟩,⟨⟨Z453,(R (R Z5322 u26 26) u90 90),Z453,Z453⟩,⟨(R u30 Z1620 30),(R Z6861 u4 4),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z782,(R (R Z5411 u26 26) u90 90),Z782,Z782⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z7124 u108 108),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R u57 Z2946 57),Z4458⟩,⟨⟨Z1082,(R Z5704 u100 100),Z1082,Z1082⟩,⟨Z2249,(R Z7568 u28 28),Z2249,Z2249⟩,Z3380,(R (R (R Z4861 u76 76) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1149 7),(R (R Z5794 u107 107) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2402,(R Z7692 u28 28),Z2402,Z2402⟩,Z3505⟩,⟨⟨(R u71 Z321 71),(R (R Z5151 u84 84) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1427,(R (R Z6783 u4 4) u28 28),Z1427,Z1427⟩,Z2656,Z3784⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R (R Z5357 u26 26) u90 90) u100 100),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u65 Z1701 65),Z6888,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2850,(R (R Z4163 u84 84) u112 112)⟩,⟨⟨Z868,(R (R Z5474 u107 107) u112 112),Z868,Z868⟩,⟨(R u71 Z2010 71),Z7240,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3045 121),Z4696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4982 u78 78) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1197,(R Z5837 u109 109),Z1197,Z1197⟩,⟨Z2472,(R (R Z7750 u28 28) u108 108),Z2472,Z2472⟩,Z3610⟩,⟨⟨(R u7 Z342 7),(R Z5184 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6807 u4 4),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2673,Z3829⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5383 u26 26) u90 90) u107 107) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R Z6928 u108 108),Z1787,Z1787⟩,Z2869,(R (R (R Z4275 u26 26) u90 90) u106 106)⟩,⟨⟨Z938,(R Z5635 u112 112),Z938,Z938⟩,⟨(R Z2052 u38 38),(R Z7419 u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5061 u84 84) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1231 u84 84),(R Z6716 u4 4),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2550 121),Z7809,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3690⟩,⟨⟨(R u1 Z402 1),(R (R Z5206 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1590 93),(R Z6837 u4 4),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2697,Z3875⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5399 u26 26) u90 90) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1832,(R Z7072 u28 28),Z1832,Z1832⟩,Z2910,(R Z4322 u100 100)⟩,⟨⟨(R Z1044 u29 29),(R (R Z5687 u100 100) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7491 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3321,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1372,(R Z6752 u4 4),Z1372,Z1372⟩,Z2613,Z3737⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5326 u26 26) u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1649,(R Z6866 u4 4),Z1649,Z1649⟩,Z2764,(R Z4032 u76 76)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z5415 u26 26) u90 90),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z7135 u28 28),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R u121 Z2957 121),(R Z4496 u100 100)⟩,⟨⟨Z1105,(R (R Z5757 u106 106) u107 107),Z1105,Z1105⟩,⟨Z2253,(R Z7590 u28 28),Z2253,Z2253⟩,Z3388,(R (R Z4871 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4943 u26 26) u78 78) u90 90) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1165 71),(R (R Z5799 u107 107) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2411,(R Z7723 u108 108),Z2411,Z2411⟩,Z3519⟩,⟨⟨(R u71 Z326 71),(R (R Z5160 u84 84) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6793 u4 4),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2661,Z3801⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z5361 u26 26) u90 90) u100 100),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1712,Z6892,Z1712,Z1712⟩,Z2854,(R Z4177 u84 84)⟩,⟨⟨(R Z889 u26 26),(R Z5486 u109 109),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u71 Z2018 71),(R Z7252 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3057 121),Z4704⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4989 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1205,(R Z5845 u112 112),Z1205,Z1205⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7759 u28 28) u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3633⟩,⟨⟨(R u71 Z362 71),(R Z5191 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1560,(R Z6812 u4 4),Z1560,Z1560⟩,Z2677,Z3835⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1814 u100 100),(R Z6955 u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2875,(R (R (R Z4285 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5663 u100 100) u106 106) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z2059 102),Z7439,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4772 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5072 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1251 57),(R Z6724 u4 4),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2576,Z7816,Z2576,Z2576⟩,Z3696⟩,⟨⟨(R u65 Z422 65),Z5245,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1595 93),(R (R (R Z6844 u4 4) u28 28) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2716 u84 84) u100 100),Z3883⟩,⟨⟨Z765,(R (R Z5403 u26 26) u90 90),Z765,Z765⟩,⟨Z1871,Z7086,Z1871,Z1871⟩,(R (R Z2925 u118 118) u128 128),Z4347⟩,⟨⟨(R u93 Z1058 93),(R Z5693 u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2210,(R Z7522 u28 28),Z2210,Z2210⟩,Z3335,(R (R (R Z4839 u76 76) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5120 u84 84) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1377,(R Z6759 u4 4),Z1377,Z1377⟩,Z2632,Z3756⟩,⟨⟨Z503,(R (R (R Z5344 u26 26) u90 90) u109 109),Z503,Z503⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z6874 u4 4) u108 108),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4057 u26 26) u78 78) u90 90)⟩,⟨⟨(R u1 Z814 1),Z5441,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7164,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4602 u107 107)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R (R Z5769 u106 106) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2257,(R Z7594 u28 28),Z2257,Z2257⟩,Z3424,(R (R Z4887 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4914 u78 78) u84 84) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1135 7),(R Z5779 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2262,(R Z7623 u108 108),Z2262,Z2262⟩,Z3470⟩,⟨⟨(R Z271 u38 38),(R (R Z5132 u84 84) u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1386,(R Z6764 u4 4),Z1386,Z1386⟩,Z2643,Z3762⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5349 u26 26) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1672 1),(R Z6881 u4 4),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2830,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5449 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R Z7169 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57),(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4948 u26 26) u78 78) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1174 71),(R Z5809 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z7733 u28 28),(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,Z3547⟩,⟨⟨(R u71 Z331 71),(R (R Z5170 u84 84) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1487 93),(R Z6799 u4 4),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2666,Z3821⟩,⟨⟨(R u30 Z658 30),(R (R (R Z5376 u26 26) u90 90) u106 106),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1734 u38 38),(R Z6897 u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2859,Z4248⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5507,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2024,(R Z7303 u108 108),Z2024,Z2024⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R (R Z4735 u26 26) u76 76) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5027 u78 78) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1217,Z5854,Z1217,Z1217⟩,⟨(R u121 Z2535 121),(R Z7766 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1582 93),(R Z6818 u4 4),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2682,Z3860⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,(R Z6988 u108 108),Z1820,Z1820⟩,Z2885,(R (R Z4299 u26 26) u90 90)⟩,⟨⟨Z974,(R (R (R Z5673 u100 100) u107 107) u112 112),Z974,Z974⟩,⟨(R u57 Z2089 57),(R Z7450 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3257,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6735 u4 4),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2590,Z7831,Z2590,Z2590⟩,Z3713⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1608 30),(R Z6856 u4 4),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R (R Z2740 u54 54) u61 61),Z3955⟩,⟨⟨Z777,(R (R Z5408 u26 26) u90 90),Z777,Z777⟩,⟨(R u102 Z1903 102),Z7102,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z2939 57),(R Z4434 u107 107)⟩,⟨⟨Z1077,(R Z5700 u100 100),Z1077,Z1077⟩,⟨Z2246,Z7549,Z2246,Z2246⟩,Z3373,(R (R Z4846 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4919 u78 78) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1145 7),(R Z5785 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7639 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R u71 Z318 71),(R (R Z5137 u84 84) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1391,(R Z6779 u4 4),Z1391,Z1391⟩,Z2647,Z3778⟩,⟨⟨Z550,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),Z550,Z550⟩,⟨(R u65 Z1695 65),Z6885,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2840,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z5453 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),Z7212,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3032 57),(R Z4671 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4953 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1189,(R (R Z5821 u109 109) u112 112),Z1189,Z1189⟩,⟨Z2459,(R Z7745 u28 28),Z2459,Z2459⟩,Z3577⟩,⟨⟨(R u7 Z336 7),(R Z5180 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6804 u4 4),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2670,Z3826⟩,⟨⟨(R u30 Z669 30),(R (R (R Z5380 u26 26) u90 90) u106 106),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6906,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2864,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z924,(R Z5615 u106 106),Z924,Z924⟩,⟨Z2047,Z7402,Z2047,Z2047⟩,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z4749 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5042 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1228,Z5866,Z1228,Z1228⟩,⟨(R u121 Z2544 121),(R Z7799 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3665⟩,⟨⟨Z386,(R (R Z5203 u26 26) u90 90),Z386,Z386⟩,⟨Z1586,(R Z6831 u4 4),Z1586,Z1586⟩,Z2686,Z3864⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1826,(R Z7031 u108 108),Z1826,Z1826⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R (R Z5680 u100 100) u109 109) u112 112),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7465,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5083 u26 26) u84 84) u90 90),Z194,Z194⟩,⟨(R Z1364 u28 28),(R Z6749 u4 4),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7851 u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3722⟩,⟨⟨(R Z465 u26 26),(R (R Z5323 u26 26) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1637,(R Z6863 u4 4),Z1637,Z1637⟩,(R Z2745 u61 61),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z5412 u26 26) u90 90),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u102 Z1954 102),Z7127,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u30 Z1087 30),(R Z5706 u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2250,(R Z7578 u28 28),Z2250,Z2250⟩,Z3382,(R (R Z4866 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4939 u26 26) u78 78) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1158 71),(R (R Z5796 u107 107) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2404,(R (R Z7693 u28 28) u108 108),Z2404,Z2404⟩,Z3506⟩,⟨⟨(R u71 Z322 71),(R (R Z5154 u84 84) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6789 u4 4) u108 108),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2657,Z3786⟩,⟨⟨Z599,(R (R (R Z5358 u26 26) u90 90) u100 100),Z599,Z599⟩,⟨(R u65 Z1703 65),Z6889,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2851,(R Z4167 u84 84)⟩,⟨⟨Z871,(R Z5476 u107 107),Z871,Z871⟩,⟨(R u71 Z2012 71),Z7241,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3046 121),Z4698⟩⟩,⟨⟨⟨Z35,(R Z4985 u78 78),Z35,Z35⟩,⟨Z1200,(R Z5838 u112 112),Z1200,Z1200⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7751 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3611⟩,⟨⟨(R u7 Z343 7),(R Z5185 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z6808 u4 4) u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2674,Z3830⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,Z6929,Z1788,Z1788⟩,Z2872,(R (R (R Z4276 u26 26) u90 90) u106 106)⟩,⟨⟨Z940,(R Z5636 u112 112),Z940,Z940⟩,⟨(R Z2053 u38 38),(R Z7434 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3211,(R (R (R Z4761 u76 76) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5064 u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1233 u84 84),(R Z6717 u4 4),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2551 121),Z7810,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3691⟩,⟨⟨(R u65 Z415 65),(R (R Z5207 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1591 93),(R (R Z6840 u4 4) u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2703,Z3880⟩,⟨⟨Z754,(R (R (R Z5400 u26 26) u90 90) u112 112),Z754,Z754⟩,⟨Z1835,Z7077,Z1835,Z1835⟩,Z2911,(R Z4334 u107 107)⟩,⟨⟨(R u93 Z1051 93),(R (R Z5689 u100 100) u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2194,Z7498,Z2194,Z2194⟩,Z3326,(R (R (R Z4798 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1373,(R (R Z6754 u4 4) u28 28),Z1373,Z1373⟩,Z2619,Z3738⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z5340 u26 26) u90 90) u100 100),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1653 u94 94),(R Z6867 u4 4),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2766 u118 118) u125 125),(R Z4038 u76 76)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5416 u26 26) u90 90),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z7144,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R u121 Z2961 121),(R Z4511 u100 100)⟩,⟨⟨Z1108,(R (R Z5758 u106 106) u107 107),Z1108,Z1108⟩,⟨Z2254,(R Z7591 u28 28),Z2254,Z2254⟩,Z3390,(R (R (R Z4876 u76 76) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4944 u26 26) u78 78) u90 90) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1167 71),(R (R Z5800 u107 107) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2413,(R Z7727 u108 108),Z2413,Z2413⟩,Z3521⟩,⟨⟨(R u71 Z327 71),(R (R Z5162 u84 84) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6794 u4 4),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2662,Z3803⟩,⟨⟨Z653,(R (R (R Z5362 u26 26) u90 90) u100 100),Z653,Z653⟩,⟨Z1714,Z6893,Z1714,Z1714⟩,Z2855,(R Z4179 u84 84)⟩,⟨⟨Z897,(R Z5492 u112 112),Z897,Z897⟩,⟨(R u71 Z2019 71),(R (R Z7253 u28 28) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3059 121),Z4716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4995 u78 78) u100 100) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1206,(R Z5846 u112 112),Z1206,Z1206⟩,⟨Z2507,(R Z7761 u28 28),Z2507,Z2507⟩,Z3642⟩,⟨⟨(R u71 Z363 71),(R (R Z5193 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1574 u29 29),(R (R Z6814 u4 4) u108 108),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2678,Z3837⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6958,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2876,(R (R (R Z4287 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5665 u100 100) u106 106) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z2072 102),(R Z7440 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z6727 u4 4) u108 108),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7823 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3707⟩,⟨⟨(R u65 Z424 65),(R Z5282 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1597,(R (R Z6846 u4 4) u28 28),Z1597,Z1597⟩,(R (R Z2717 u84 84) u100 100),Z3884⟩,⟨⟨Z770,(R (R Z5404 u26 26) u90 90),Z770,Z770⟩,⟨(R Z1893 u38 38),(R Z7091 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z2926 u118 118) u128 128),Z4350⟩,⟨⟨(R u93 Z1064 93),(R Z5696 u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2212,(R (R Z7527 u28 28) u108 108),Z2212,Z2212⟩,Z3337,(R (R (R Z4840 u76 76) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5121 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1378,(R (R Z6760 u4 4) u108 108),Z1378,Z1378⟩,Z2634,Z3758⟩,⟨⟨Z514,(R (R (R Z5345 u26 26) u90 90) u112 112),Z514,Z514⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6876 u4 4),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2771 u125 125),(R (R (R Z4058 u26 26) u78 78) u90 90)⟩,⟨⟨(R u1 Z817 1),Z5442,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u102 Z1973 102) u118 118),Z7165,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z3018,(R Z4604 u107 107)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R (R Z5770 u106 106) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2258,(R Z7595 u28 28),Z2258,Z2258⟩,Z3425,(R Z4895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4915 u78 78) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1137 7),(R Z5780 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,(R Z7627 u108 108),Z2310,Z2310⟩,Z3472⟩,⟨⟨(R u102 Z289 102),(R (R Z5133 u84 84) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1388,(R Z6766 u4 4),Z1388,Z1388⟩,Z2644,Z3763⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5350 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1689 65),(R Z6882 u4 4),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2833,(R Z4130 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5450 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z7189,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3029 57),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4949 u26 26) u78 78) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1175 71),(R Z5816 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R Z7737 u28 28) u108 108),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,Z3550⟩,⟨⟨(R u71 Z332 71),(R (R Z5175 u84 84) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1490 93),(R Z6801 u4 4),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2667,Z3823⟩,⟨⟨Z663,(R (R (R Z5377 u26 26) u90 90) u106 106),Z663,Z663⟩,⟨(R Z1735 u38 38),Z6898,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2860,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5508,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2030,(R Z7322 u28 28),Z2030,Z2030⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4739 u76 76) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5037 u78 78) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1222,Z5855,Z1222,Z1222⟩,⟨(R u121 Z2538 121),(R Z7767 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3656⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1583 93),(R Z6822 u4 4),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2683,Z3861⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5393 u26 26) u90 90) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,Z6991,Z1821,Z1821⟩,Z2888,(R (R Z4300 u26 26) u90 90)⟩,⟨⟨Z977,(R (R Z5674 u100 100) u107 107),Z977,Z977⟩,⟨(R u57 Z2095 57),(R Z7451 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3258 u125 125) u128 128),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1341,(R (R Z6738 u4 4) u28 28),Z1341,Z1341⟩,⟨Z2596,(R Z7844 u108 108),Z2596,Z2596⟩,Z3716⟩,⟨⟨Z436,(R (R (R Z5320 u26 26) u90 90) u112 112),Z436,Z436⟩,⟨(R u30 Z1609 30),(R Z6858 u4 4),(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z779,(R (R Z5409 u26 26) u90 90),Z779,Z779⟩,⟨(R Z1923 u109 109),(R Z7103 u108 108),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u57 Z2940 57),(R Z4442 u112 112)⟩,⟨⟨Z1079,(R Z5701 u100 100),Z1079,Z1079⟩,⟨Z2247,Z7558,Z2247,Z2247⟩,Z3375,(R (R Z4848 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4921 u26 26) u78 78) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1146 7),(R Z5787 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7689 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1392,(R Z6780 u4 4),Z1392,Z1392⟩,Z2649,Z3780⟩,⟨⟨Z553,(R (R (R (R Z5355 u26 26) u90 90) u100 100) u109 109),Z553,Z553⟩,⟨(R u65 Z1698 65),Z6886,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2848,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R Z5466 u106 106) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),Z7214,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3033 57),Z4676⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4964 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R Z5827 u109 109),Z1193,Z1193⟩,⟨Z2461,(R Z7746 u28 28),Z2461,Z2461⟩,Z3579⟩,⟨⟨(R u7 Z337 7),(R Z5181 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6805 u4 4),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2671,Z3827⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5381 u26 26) u90 90) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,Z6917,Z1770,Z1770⟩,Z2865,(R (R (R Z4266 u26 26) u90 90) u100 100)⟩,⟨⟨Z926,(R Z5622 u107 107),Z926,Z926⟩,⟨Z2048,Z7410,Z2048,Z2048⟩,(R (R Z3119 u122 122) u128 128),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5048 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1229 u84 84),(R Z6713 u4 4),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2547 121),Z7801,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩,⟨⟨(R u1 Z389 1),(R (R Z5204 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1588,(R Z6832 u4 4),Z1588,Z1588⟩,Z2693,Z3866⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5397 u26 26) u90 90) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,(R Z7049 u108 108),Z1829,Z1829⟩,(R Z2903 u64 64),(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R (R Z5681 u100 100) u109 109),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7471,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z3263 u125 125),(R (R (R Z4795 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1369,(R Z6750 u4 4),Z1369,Z1369⟩,(R (R Z2611 u118 118) u122 122),Z3733⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5324 u26 26) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1638,(R Z6864 u4 4),Z1638,Z1638⟩,Z2758,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z5413 u26 26) u90 90),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z7132 u28 28),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u121 Z2955 121),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z1088,(R (R (R Z5753 u106 106) u107 107) u109 109),Z1088,Z1088⟩,⟨Z2251,(R Z7588 u28 28),Z2251,Z2251⟩,Z3385,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4940 u26 26) u78 78) u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1161 71),(R (R Z5797 u107 107) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2407,(R Z7694 u28 28),Z2407,Z2407⟩,Z3510⟩,⟨⟨(R u71 Z324 71),(R (R Z5155 u84 84) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6790 u4 4),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2658,Z3787⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5359 u26 26) u90 90) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1704 65),Z6890,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2852,(R Z4168 u84 84)⟩,⟨⟨Z877,(R Z5479 u107 107),Z877,Z877⟩,⟨(R u71 Z2013 71),Z7243,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3048 121),Z4700⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4986 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,(R Z5842 u112 112),Z1201,Z1201⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7752 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3612⟩,⟨⟨(R u7 Z344 7),(R Z5186 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6810 u4 4),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2675,Z3831⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,Z6935,Z1790,Z1790⟩,Z2873,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨Z958,Z5645,Z958,Z958⟩,⟨(R Z2054 u38 38),Z7436,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3231,(R (R Z4765 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5066 u84 84) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1234 u84 84),(R Z6719 u4 4),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2556,(R Z7812 u108 108),Z2556,Z2556⟩,Z3692⟩,⟨⟨(R u65 Z418 65),(R Z5210 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1592 93),(R (R Z6841 u4 4) u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2714 u84 84),Z3881⟩,⟨⟨Z758,(R (R (R Z5401 u26 26) u90 90) u112 112),Z758,Z758⟩,⟨(R Z1843 u4 4),(R Z7078 u108 108),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z2914,(R Z4335 u107 107)⟩,⟨⟨(R u93 Z1054 93),(R (R Z5691 u100 100) u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2198,(R Z7508 u108 108),Z2198,Z2198⟩,Z3327,(R Z4835 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5115 u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1374,(R Z6756 u4 4),Z1374,Z1374⟩,Z2620,Z3739⟩,⟨⟨(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R (R (R Z5342 u26 26) u90 90) u106 106),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6868 u4 4),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R Z2767 u118 118) u125 125),(R Z4039 u76 76)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R Z5417 u26 26) u90 90),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R u102 Z1963 102),(R Z7148 u108 108),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2962 121),(R Z4578 u106 106)⟩,⟨⟨Z1114,(R (R Z5759 u106 106) u107 107),Z1114,Z1114⟩,⟨Z2255,(R Z7592 u28 28),Z2255,Z2255⟩,Z3415,(R (R Z4884 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4945 u26 26) u78 78) u90 90) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1169 71),(R Z5802 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2415,(R Z7728 u108 108),Z2415,Z2415⟩,Z3524⟩,⟨⟨(R u71 Z328 71),(R (R Z5163 u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6795 u4 4),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2663,Z3805⟩,⟨⟨Z654,(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),Z654,Z654⟩,⟨Z1720,Z6894,Z1720,Z1720⟩,Z2856,(R Z4187 u84 84)⟩,⟨⟨Z909,Z5501,Z909,Z909⟩,⟨(R u71 Z2021 71),(R Z7254 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3069 u107 107),Z4722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5000 u78 78) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1207,(R Z5847 u112 112),Z1207,Z1207⟩,⟨(R u57 Z2509 57),(R (R Z7763 u28 28) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨(R u71 Z364 71),(R (R Z5195 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1579 u29 29),(R Z6815 u4 4),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2679,Z3854⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6961 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2877,(R (R (R Z4288 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z968 u84 84),(R (R Z5666 u100 100) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7444 u28 28),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3254,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),(R Z6731 u4 4),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7825,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3708⟩,⟨⟨(R u65 Z427 65),(R (R Z5314 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1598,(R (R Z6847 u4 4) u28 28),Z1598,Z1598⟩,(R (R Z2718 u84 84) u100 100),Z3885⟩,⟨⟨Z771,(R (R Z5405 u26 26) u90 90),Z771,Z771⟩,⟨(R Z1894 u38 38),Z7094,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z2928 u118 118) u128 128),Z4352⟩,⟨⟨(R u93 Z1067 93),(R Z5697 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2243,(R Z7529 u28 28),Z2243,Z2243⟩,Z3339,(R (R (R Z4842 u76 76) u100 100) u112 112)⟩⟩,⟨⟨⟨Z268,(R Z5125 u84 84),Z268,Z268⟩,⟨Z1379,(R Z6761 u4 4),Z1379,Z1379⟩,Z2635,Z3759⟩,⟨⟨Z515,(R (R Z5346 u26 26) u90 90),Z515,Z515⟩,⟨Z1659,(R (R Z6878 u4 4) u108 108),Z1659,Z1659⟩,Z2825,(R (R (R Z4059 u26 26) u78 78) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5444 u100 100) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),Z7166,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3019 57),(R Z4610 u107 107)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R (R Z5771 u106 106) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2259,(R Z7596 u28 28),Z2259,Z2259⟩,Z3427,(R (R (R (R Z4905 u26 26) u78 78) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4916 u78 78) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1139 7),(R Z5782 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7628 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3475⟩,⟨⟨(R u102 Z292 102),(R (R Z5135 u84 84) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1389,(R Z6768 u4 4),Z1389,Z1389⟩,Z2645,Z3775⟩,⟨⟨(R Z545 u107 107),(R (R Z5351 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1692 65),(R Z6883 u4 4),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2836,(R Z4131 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5451 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R Z7192 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3030 57),(R Z4662 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4950 u26 26) u78 78) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,(R (R Z5817 u109 109) u112 112),Z1182,Z1182⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7741 u28 28),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3551⟩,⟨⟨(R u71 Z333 71),(R (R Z5176 u84 84) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z6802 u4 4) u108 108),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2668,Z3824⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5378 u26 26) u90 90) u106 106),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u102 Z1744 102),Z6899,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2862,(R (R Z4261 u26 26) u90 90)⟩,⟨⟨Z917,(R Z5592 u100 100),Z917,Z917⟩,⟨Z2035,Z7352,Z2035,Z2035⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4746 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5039 u78 78) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1223,Z5858,Z1223,Z1223⟩,⟨(R u121 Z2541 121),(R Z7768 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5201 u26 26) u90 90) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1584,(R (R Z6825 u4 4) u108 108),Z1584,Z1584⟩,Z2684,Z3862⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5394 u26 26) u90 90) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,(R Z6999 u28 28),Z1823,Z1823⟩,Z2897,(R (R Z4301 u26 26) u90 90)⟩,⟨⟨Z983,(R (R Z5676 u100 100) u107 107),Z983,Z983⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z7463,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,(R (R Z3259 u125 125) u128 128),(R (R (R (R Z4792 u26 26) u76 76) u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1358,(R (R Z6744 u4 4) u108 108),Z1358,Z1358⟩,⟨Z2602,(R Z7845 u108 108),Z2602,Z2602⟩,Z3718⟩,⟨⟨Z447,(R (R Z5321 u26 26) u90 90),Z447,Z447⟩,⟨Z1614,(R (R Z6859 u4 4) u108 108),Z1614,Z1614⟩,(R (R Z2743 u54 54) u61 61),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨Z780,(R (R Z5410 u26 26) u90 90),Z780,Z780⟩,⟨(R u102 Z1951 102),Z7106,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z2945 57),Z4450⟩,⟨⟨(R u30 Z1081 30),(R Z5702 u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2248,(R Z7561 u108 108),Z2248,Z2248⟩,Z3376,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4935 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1148 7),(R (R Z5790 u107 107) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2401,(R Z7690 u28 28),Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1393,(R Z6782 u4 4),Z1393,Z1393⟩,Z2652,Z3782⟩,⟨⟨Z559,(R (R (R (R Z5356 u26 26) u90 90) u100 100) u112 112),Z559,Z559⟩,⟨(R u65 Z1700 65),Z6887,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2849,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z864,(R Z5471 u106 106),Z864,Z864⟩,⟨(R u71 Z2007 71),(R Z7217 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3034 57),Z4691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4979 u78 78) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1195,(R Z5830 u109 109),Z1195,Z1195⟩,⟨Z2463,(R Z7747 u28 28),Z2463,Z2463⟩,Z3609⟩,⟨⟨(R u7 Z338 7),(R Z5182 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6806 u4 4),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2672,Z3828⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z6927,Z1773,Z1773⟩,Z2866,(R (R (R Z4268 u26 26) u90 90) u100 100)⟩,⟨⟨Z928,(R Z5623 u107 107),Z928,Z928⟩,⟨Z2050,(R Z7413 u28 28),Z2050,Z2050⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5057 u26 26) u84 84) u90 90),Z88,Z88⟩,⟨(R Z1230 u84 84),(R Z6715 u4 4),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2548 121),(R Z7808 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨(R u1 Z392 1),(R (R Z5205 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1589,(R (R Z6835 u4 4) u108 108),Z1589,Z1589⟩,Z2694,Z3868⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5398 u26 26) u90 90) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,(R Z7064 u108 108),Z1830,Z1830⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4311 u26 26) u90 90)⟩,⟨⟨Z1023,(R (R Z5686 u100 100) u109 109),Z1023,Z1023⟩,⟨(R Z2160 u58 58),(R Z7483 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3319,(R (R (R Z4796 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1370,(R Z6751 u4 4),Z1370,Z1370⟩,(R (R Z2612 u118 118) u122 122),Z3735⟩,⟨⟨(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R Z5325 u26 26) u90 90),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1640,(R (R Z6865 u4 4) u108 108),Z1640,Z1640⟩,Z2761,(R Z4030 u76 76)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R Z5414 u26 26) u90 90),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R u102 Z1957 102),(R (R Z7133 u28 28) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2956 121),(R Z4494 u100 100)⟩,⟨⟨Z1103,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1103,Z1103⟩,⟨Z2252,(R Z7589 u28 28),Z2252,Z2252⟩,Z3386,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4942 u26 26) u78 78) u90 90) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1163 71),(R (R Z5798 u107 107) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2409,(R Z7695 u28 28),Z2409,Z2409⟩,Z3512⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6791 u4 4),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2660,Z3789⟩,⟨⟨(R u93 Z637 93),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1706,(R Z6891 u28 28),Z1706,Z1706⟩,Z2853,(R Z4172 u84 84)⟩,⟨⟨(R Z888 u26 26),(R (R Z5481 u109 109) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u71 Z2016 71),(R Z7244 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3055 121),Z4702⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4988 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,(R Z5844 u112 112),Z1203,Z1203⟩,⟨(R Z2479 u64 64),(R Z7753 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3613⟩,⟨⟨(R u71 Z361 71),(R Z5190 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R Z6811 u4 4),Z1553,Z1553⟩,Z2676,Z3833⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6942 u108 108),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2874,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩,⟨⟨(R Z964 u84 84),Z5652,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2055,Z7437,Z2055,Z2055⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5071 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1235,(R Z6720 u4 4),Z1235,Z1235⟩,⟨Z2560,(R Z7813 u108 108),Z2560,Z2560⟩,Z3694⟩,⟨⟨(R u65 Z421 65),(R Z5238 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1594 93),(R (R Z6843 u4 4) u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2715 u84 84) u100 100),Z3882⟩,⟨⟨Z762,(R (R (R Z5402 u26 26) u90 90) u112 112),Z762,Z762⟩,⟨(R Z1844 u4 4),Z7079,(R Z1844 u4 4),(R Z1844 u4 4)⟩,Z2923,(R Z4342 u112 112)⟩,⟨⟨Z1056,(R (R Z5692 u100 100) u112 112),Z1056,Z1056⟩,⟨Z2207,(R Z7518 u108 108),Z2207,Z2207⟩,Z3328,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5118 u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1375,(R Z6758 u4 4),Z1375,Z1375⟩,Z2623,Z3752⟩,⟨⟨Z493,(R (R (R Z5343 u26 26) u90 90) u107 107),Z493,Z493⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6870 u4 4) u108 108),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R Z2769 u118 118) u125 125),(R Z4042 u76 76)⟩,⟨⟨Z811,(R Z5431 u100 100),Z811,Z811⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z7154 u108 108),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R u121 Z2963 121),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R (R Z5766 u106 106) u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2256,(R (R Z7593 u28 28) u108 108),Z2256,Z2256⟩,Z3422,(R (R Z4886 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1171 71),(R Z5806 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2427,(R Z7729 u108 108),Z2427,Z2427⟩,Z3545⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5165 u84 84) u109 109) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1484 93),(R (R Z6796 u4 4) u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2664,Z3806⟩,⟨⟨(R u30 Z655 30),(R (R (R (R Z5374 u26 26) u90 90) u106 106) u109 109),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1726,Z6895,Z1726,Z1726⟩,Z2857,(R (R Z4189 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5502,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z7274 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3071,Z4732⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5015 u78 78) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1210,(R Z5851 u112 112),Z1210,Z1210⟩,⟨(R u57 Z2512 57),(R (R Z7764 u28 28) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1580 93),(R Z6816 u4 4),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2680,Z3858⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5390 u26 26) u90 90) u109 109) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u107 107),(R Z6967 u108 108),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2878,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z969,(R (R Z5668 u100 100) u106 106),Z969,Z969⟩,⟨Z2083,(R Z7448 u28 28),Z2083,Z2083⟩,Z3255,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R Z6732 u4 4),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7828 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3710⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1604,(R (R Z6852 u4 4) u108 108),Z1604,Z1604⟩,Z2719,(R Z3895 u76 76)⟩,⟨⟨Z773,(R (R Z5406 u26 26) u90 90),Z773,Z773⟩,⟨(R u102 Z1898 102),(R Z7097 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R Z2929 u128 128),Z4358⟩,⟨⟨Z1072,(R Z5698 u100 100),Z1072,Z1072⟩,⟨Z2244,Z7534,Z2244,Z2244⟩,Z3341,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5128 u84 84) u100 100) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1381,(R Z6762 u4 4),Z1381,Z1381⟩,Z2637,Z3760⟩,⟨⟨(R Z540 u76 76),(R (R Z5347 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z6879 u4 4) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2826,(R (R (R Z4060 u26 26) u78 78) u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5447 u100 100) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),(R Z7167 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3020 57),(R Z4611 u107 107)⟩,⟨⟨Z1129,(R (R Z5772 u106 106) u112 112),Z1129,Z1129⟩,⟨Z2260,(R Z7608 u108 108),Z2260,Z2260⟩,Z3437,(R (R Z4908 u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20967 ok20967)
