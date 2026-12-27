import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s32389 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008922873824018516) (lf 7969849213937586257956) (lf 155653)) (node (lf 828759099600830600) (lf 119852807700524) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916739) (lf 1080989262411497530) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 138003608223776) (lf 1859763) (lf 1859763))) (node (node (lf 1207006484530167821) (lf 819738700836945944) (lf 8781541996272953114686) (lf 1207006484530167821)) (node (lf 105015777091751) (lf 1117024657037197356) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930329) (lf 1117009263874179144) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178761) (lf 6124949611188743929864) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 9371981900930087698456) (lf 1237015) (lf 1237015)) (node (lf 1144019871287656606) (lf 9150566944242804670516) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6913040483) (lf 9371954912317672259668) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 8191246156226359771144) (lf 3473749) (lf 3473749))) (node (node (lf 12819095707) (lf 7822338307344378200092) (lf 12819095707) (lf 12819095707)) (node (lf 5973286981) (lf 9371972910223507357750) (lf 5973286981) (lf 5973286981)) (node (lf 131407546245323) (lf 9372026976508780085344) (lf 131407546245323) (lf 131407546245323)) (node (lf 918817895927611416) (lf 828755799991205910) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 1597579) (lf 1117015862219309152) (lf 7969849215037097885734) (lf 1597579)) (node (lf 3288703013) (lf 1080969471201902636) (lf 3288703013) (lf 3288703013)) (node (lf 121510599237829) (lf 1026926274868215872) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 1103500667102363686) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 864774696171208728) (lf 1695903) (lf 1695903)) (node (lf 136901614297269) (lf 954862082686664756) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029675162) (lf 1026943867054456904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 7969669054559328321544) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 1144000075715149852) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624713411) (lf 1080963973643714614) (lf 13624713411) (lf 13624713411)) (node (lf 55531981545509) (lf 1035947767908483158) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342687) (lf 828753600296828940) (lf 3342687) (lf 3342687))) (node (node (lf 6644080675) (lf 1053928081825906716) (lf 6644080675) (lf 6644080675)) (node (lf 129206509461699) (lf 1053947873035026490) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 1103473177297993736) (lf 1957999) (lf 1957999)) (node (lf 98965375057964) (lf 7453376400973216923670) (lf 98965375057964) (lf 98965375057964)))) (node (node (node (lf 9463472261) (lf 8486204919017992585240) (lf 8781650071668893925418) (lf 9463472261)) (node (lf 12953460881) (lf 981896874993221676) (lf 12953460881) (lf 12953460881)) (node (lf 65427317907479) (lf 1026926274868330560) (lf 65427317907479) (lf 65427317907479)) (node (lf 2089211) (lf 1103489672657010736) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 1116976278525247512) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 8633941016587685855284) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 1144050653250650184) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 7010501413119470108680) (lf 3326241) (lf 3326241))) (node (node (lf 972878684850667668) (lf 819740899860201500) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681115941660810297348) (lf 1026920777310076982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 1144040757645852758) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 7305586274501646270484) (lf 3441003) (lf 3441003))) (node (node (lf 15369281699) (lf 819754091852234796) (lf 15369281699) (lf 15369281699)) (node (lf 121509793849485) (lf 112155958018106) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773485263) (lf 1130507969470382092) (lf 140203773485263) (lf 140203773485263)) (node (lf 1080962875676033076) (lf 1071957876719599642) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 145137145552900) (lf 1143997876691894296) (lf 1071964475802632260) (lf 145137145552900)) (node (lf 3557072917) (lf 1008926169741606956) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882073) (lf 954875276826345544) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204310388927) (lf 1130511271360757822) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 86321931657349) (lf 1080947480969527320) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564735) (lf 8412670159695316156468) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 8634112166567665778764) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211591) (lf 8781442887394336833544) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 1116978477548388380) (lf 1286173) (lf 1286173)) (node (lf 56630687899719) (lf 1026920777310191670) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081639) (lf 9371981937213971415130) (lf 16712081639) (lf 16712081639)) (node (lf 3424633) (lf 972878684514615316) (lf 3424633) (lf 3424633))) (node (node (lf 1368229) (lf 864791188308672556) (lf 1368229) (lf 1368229)) (node (lf 1071978770998051014) (lf 126450683002938) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 811091) (lf 1130525562327777302) (lf 811091) (lf 811091)) (node (lf 112159246352456) (lf 130854232637472) (lf 112159246352456) (lf 112159246352456))))) (node (node (node (node (lf 1161964990027153412) (lf 131950455947350) (lf 828755801064947750) (lf 1161964990027153412)) (node (lf 7181131819) (lf 128649974464556) (lf 7181131819) (lf 7181131819)) (node (lf 981901281160872082) (lf 1080990361923141690) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007269) (lf 1130534359360454692) (lf 2007269) (lf 2007269))) (node (node (lf 7526974222789667537028) (lf 8855256894083166552088) (lf 8781623061066245931070) (lf 7526974222789667537028)) (node (lf 105015642742935) (lf 819754093060210740) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006204568) (lf 125351037157448) (lf 136354006204568) (lf 136354006204568)) (node (lf 3293449) (lf 6124985639985762959368) (lf 3293449) (lf 3293449))) (node (node (lf 1252047979033067543) (lf 819740897712635932) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 35738356162593) (lf 9371972909123995729972) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459491) (lf 8634112170965712289876) (lf 7181459491) (lf 7181459491)) (node (lf 3424599) (lf 5534689831825006821388) (lf 3424599) (lf 3424599))) (node (node (lf 14966841503) (lf 9371864809538799108124) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 9371999931821271629878) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498250) (lf 9372026978707803340900) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 1026904287253135384) (lf 855785094336987158) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 7158066364012550996100) (lf 1080992562489983082) (lf 7969786166841337839658) (lf 7158066364012550996100)) (node (lf 516145) (lf 116553870278700) (lf 516145) (lf 516145)) (node (lf 9003002018649834406084) (lf 1116998268757803072) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 1130534359494672422) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 8486367048604578218008) (lf 11879456905) (lf 11879456905)) (node (lf 12416639129) (lf 1026919677798334516) (lf 12416639129) (lf 12416639129)) (node (lf 15101305051) (lf 1117015860944044104) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 828747002958528520) (lf 3293463) (lf 3293463))) (node (node (lf 18143619751945) (lf 7527082315773431414812) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 7822284278442500816950) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 1144034160575987798) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 882806691430170636) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 8412724189696705167388) (lf 15235063971) (lf 15235063971)) (node (lf 8634004080183119200394) (lf 112155286896698) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574823) (lf 1130500272620437512) (lf 69826572574823) (lf 69826572574823)) (node (lf 116557561364524) (lf 8191327228716233981974) (lf 116557561364524) (lf 116557561364524)))) (node (node (node (lf 10000375941) (lf 810731499300421656) (lf 7969849220534656024624) (lf 10000375941)) (node (lf 1466419) (lf 116554004594732) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 8412697187890150195264) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056413) (lf 1130525564072607792) (lf 2056413) (lf 2056413))) (node (node (lf 1220629) (lf 8855355973274968883224) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 954862082686779444) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576329145255452762) (lf 981896874993303628) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3309863) (lf 7010510420318724866056) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 8855256896282189807644) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 1116992771199664182) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911075) (lf 1144046255204073558) (lf 16040911075) (lf 16040911075)) (node (lf 3441009) (lf 101165002129428) (lf 3441009) (lf 3441009))) (node (node (lf 15369281669) (lf 918833285130780716) (lf 15369281669) (lf 15369281669)) (node (lf 1062970472097464516) (lf 1080976068271767610) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1144046262788374734) (lf 1130494775867523092) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 1035927978913873974) (lf 891802890870751264) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 9731907717) (lf 7527082313574408159256) (lf 1071965575314260038) (lf 9731907717)) (node (lf 101716973625493) (lf 1117015860944044076) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 1026932871938015304) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555360443678910) (lf 1130522266477199422) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117108257235077) (lf 8412697165899917639704) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956087) (lf 9150539922645040398388) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338137) (lf 9372062994310682837068) (lf 6510338137) (lf 6510338137)) (node (lf 3162443) (lf 909828288926007304) (lf 3162443) (lf 3162443))) (node (node (lf 15944730714125) (lf 8855301932278463594524) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229559387750471) (lf 8634058111277509328950) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1974501) (lf 9150666044325327929434) (lf 1974501) (lf 1974501)) (node (lf 3539321) (lf 7969885233938512265236) (lf 3539321) (lf 3539321))) (node (node (lf 1515687) (lf 100061329932332) (lf 1515687) (lf 1515687)) (node (lf 7584096329) (lf 1008926169741606970) (lf 7584096329) (lf 7584096329)) (node (lf 2023669) (lf 1130496975293464602) (lf 2023669) (lf 2023669)) (node (lf 125353386082376) (lf 972886377069330464) (lf 125353386082376) (lf 125353386082376))))) (node (node (node (node (lf 1335429) (lf 1053962168901124186) (lf 855785095410728998) (lf 1335429)) (node (lf 128654337392778) (lf 105557948629036) (lf 128654337392778) (lf 128654337392778)) (node (lf 1531272257522516036) (lf 1117024657037197370) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523817079) (lf 134702523793446) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 83567716024344) (lf 8781623064364780814404) (lf 1187979)) (node (lf 9076653869361651925158) (lf 8412535051706494795828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 136347495612488) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7305577260705321746440) (lf 3244301) (lf 3244301))) (node (node (lf 6715326495144419672198) (lf 918820090991181852) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953567416) (lf 864791188308705334) (lf 12953567416) (lf 12953567416)) (node (lf 15369789603) (lf 8855491114249139077204) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 7305577262904345001996) (lf 3359067) (lf 3359067))) (node (node (lf 53330676293657) (lf 8486457122796149047324) (lf 53330676293657) (lf 53330676293657)) (node (lf 1486246157188948034) (lf 105557948629050) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 9224444022773874507946) (lf 9372063008604333998182) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 1080947482781679640) (lf 972878684648833046) (lf 1080947482781679640) (lf 1080947482781679640)))) (node (node (node (lf 2483101701) (lf 1144050654123114616) (lf 999900283755282474) (lf 2483101701)) (node (lf 909355) (lf 125351037042732) (lf 909355) (lf 909355)) (node (lf 9003002018649834291348) (lf 954868679890862144) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 1130507971483648042) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 918817891968155672) (lf 1812111379) (lf 1812111379)) (node (lf 106115288703129) (lf 1116991671687921716) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 1053968763756265544) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 101164196823048) (lf 3195163) (lf 3195163))) (node (node (lf 84122774184073) (lf 8486313007608072929308) (lf 84122774184073) (lf 84122774184073)) (node (lf 8338874188302428700867) (lf 8633941017687197483062) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497681061) (lf 1080987063388209238) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457381) (lf 999900281742016524) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 9371954881531346681884) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 123151745351738) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 1103489669972656136) (lf 7449960551) (lf 7449960551)) (node (lf 126453166161964) (lf 828753601236353050) (lf 126453166161964) (lf 126453166161964)))) (node (node (node (lf 13221666949) (lf 954846689523761176) (lf 909831590682116158) (lf 13221666949)) (node (lf 3959873587) (lf 1117009263874179116) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 8855446067257749012544) (lf 48934106603593) (lf 48934106603593)) (node (lf 137455329968348) (lf 134703329247300) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 46732801187861) (lf 8412670144302153367576) (lf 46732801187861) (lf 46732801187861)) (node (lf 483373) (lf 1116991671688036404) (lf 483373) (lf 483373)) (node (lf 123710025195679) (lf 1144026463994560588) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424567) (lf 8191102041038283653128) (lf 3424567) (lf 3424567))) (node (node (lf 1270064576834273307) (lf 85766739279900) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1026937276964839618) (lf 9371864823832450269238) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911015) (lf 8634085152666482901082) (lf 16040911015) (lf 16040911015)) (node (lf 3359091) (lf 828752501322055700) (lf 3359091) (lf 3359091))) (node (node (lf 3691307043) (lf 1008905279020367916) (lf 3691307043) (lf 3691307043)) (node (lf 8707854107422429315212) (lf 1026937269984591930) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210993) (lf 1130525562193559572) (lf 7584210993) (lf 7584210993)) (node (lf 112159514787898) (lf 891806189405683744) (lf 112159514787898) (lf 112159514787898)))) (node (node (node (lf 1269899) (lf 8412526029114077249560) (lf 1071975470918910040) (lf 1269899)) (node (lf 1098977826827436180) (lf 1080989262411497516) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287234073) (lf 1144026463994478664) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162371) (lf 1103492972668338246) (lf 3162371) (lf 3162371))) (node (node (lf 117110136348821) (lf 8855446045267516456984) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341879) (lf 1026919677798563892) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315872) (lf 1080980466318360660) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178833) (lf 7231979435594699227144) (lf 3178833) (lf 3178833))) (node (node (lf 86322065875085) (lf 85767678918684) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663250566) (lf 8412724203990356328502) (lf 126457663250566) (lf 126457663250566)) (node (lf 1925227) (lf 9150612004428334268512) (lf 1925227) (lf 1925227)) (node (lf 3359103) (lf 101165136347158) (lf 3359103) (lf 3359103))) (node (node (lf 1450149) (lf 1053942375476805676) (lf 1450149) (lf 1450149)) (node (lf 184725470445640) (lf 1026943867054456890) (lf 184725470445640) (lf 184725470445640)) (node (lf 2056439) (lf 1130512368456482842) (lf 2056439) (lf 2056439)) (node (lf 136348502523976) (lf 7969759141945038684196) (lf 136348502523976) (lf 136348502523976))))) (node (node (node (node (lf 1335431) (lf 1035951068658057312) (lf 972878685722574886) (lf 1335431)) (node (lf 26941055131661) (lf 1008911876090232876) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522401300) (lf 954868679756546112) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800679) (lf 1130511269750145062) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302667) (lf 1053925882802421784) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 9371765743541136310324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 1053962166686400584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 6493929528659879837704) (lf 3195157) (lf 3195157))) (node (node (lf 819742003734659206) (lf 1035913683047645212) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 100061329965110) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 9372026969911710318676) (lf 15772442819) (lf 15772442819)) (node (lf 3490139) (lf 7305604284502109274124) (lf 3490139) (lf 3490139))) (node (node (lf 1297089473536073752) (lf 9371900838335818137628) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 120410282221763) (lf 981890277923356730) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177957) (lf 1130484879457419272) (lf 16175177957) (lf 16175177957)) (node (lf 85771235459100) (lf 7453340372176197894166) (lf 85771235459100) (lf 85771235459100)))) (node (node (node (lf 4630618117) (lf 702645109585575960) (lf 7969849217236121141290) (lf 4630618117)) (node (lf 1450033) (lf 136347495497772) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 8634031095177303195712) (lf 52232641470535) (lf 52232641470535)) (node (lf 25233924184) (lf 1130534359763107882) (lf 25233924184) (lf 25233924184))) (node (node (lf 10403094675) (lf 1008889885857742872) (lf 10403094675) (lf 10403094675)) (node (lf 136901614280857) (lf 864790090273521716) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832803997) (lf 1117021358502264904) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 972852292208558088) (lf 3178785) (lf 3178785))) (node (node (lf 119307280490633) (lf 9371756723147742019612) (lf 119307280490633) (lf 119307280490633)) (node (lf 55531042054213) (lf 954863182198407222) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 1117018059967332438) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424615) (lf 8191327223218675843084) (lf 3424615) (lf 3424615))) (node (node (lf 55528894275619) (lf 9371981903129110954012) (lf 55528894275619) (lf 55528894275619)) (node (lf 1495237412451287052) (lf 131948912115770) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735783) (lf 1130525561388253192) (lf 140203907735783) (lf 140203907735783)) (node (lf 139647305891884) (lf 882806692369694746) (lf 139647305891884) (lf 139647305891884)))) (node (node (node (lf 1237127) (lf 1035911484024389656) (lf 891820490707484740) (lf 1237127)) (node (lf 12282388643) (lf 128649974693932) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 9371981922920320254016) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640382) (lf 134704671424600) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117108257235091) (lf 9150539907251877609496) (lf 117108257235091) (lf 117108257235091)) (node (lf 532509) (lf 8043699249423435006004) (lf 532509) (lf 532509)) (node (lf 140202699612319) (lf 9371927886321861476428) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195205) (lf 828759097586614280) (lf 3195205) (lf 3195205))) (node (node (lf 8043492070650799079562) (lf 1026906483658801180) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412670172895966150788) (lf 9150539923744552026166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 8855464095949909688410) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506547) (lf 7305703368091958116372) (lf 3506547) (lf 3506547))) (node (node (lf 15503515811) (lf 1080962874132037676) (lf 15503515811) (lf 15503515811)) (node (lf 16040714443) (lf 1144030862041055290) (lf 16040714443) (lf 16040714443)) (node (lf 16175177905) (lf 1130496975025029142) (lf 16175177905) (lf 16175177905)) (node (lf 136348770959418) (lf 108863999754272) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 42334217805837) (lf 9371756720948718764056) (lf 7969876249829001691198) (lf 42334217805837)) (node (lf 34638307581975) (lf 1144040757645852716) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 1026937269984591944) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3482023) (lf 1103512765085892696) (lf 3482023) (lf 3482023))) (node (node (lf 7822230220957885309074) (lf 8855464059666025971736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 140200551833759) (lf 1144013269855027252) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101313244) (lf 8412724220483030745172) (lf 15101313244) (lf 15101313244)) (node (lf 3342673) (lf 7305793433487435923464) (lf 3342673) (lf 3342673))) (node (node (lf 120956816408716) (lf 1053928081825792028) (lf 120956816408716) (lf 120956816408716)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098570) (lf 9371981940512506298464) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473791) (lf 999881586956828694) (lf 3473791) (lf 3473791))) (node (node (lf 12416589961) (lf 4832313388) (lf 12416589961) (lf 12416589961)) (node (lf 6107619411) (lf 1117015860944044090) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 137999849668640) (lf 2056419) (lf 2056419)) (node (lf 1008918475777507404) (lf 972878685588357156) (lf 1008918475777507404) (lf 1008918475777507404)))))) (node (node (node (node (node (lf 286725) (lf 1080980467862077524) (lf 8781505953182282924068) (lf 286725)) (node (lf 1400875) (lf 123151745237036) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1117018059967332410) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1130500274499485732) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 8264961083723387158552) (lf 7969903271426765963326) (lf 112710479126669)) (node (lf 105015777091735) (lf 1144050653250650156) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007636) (lf 1144030862041055304) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211529) (lf 6493884492663606050824) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 9150666008041444212760) (lf 47832447000599) (lf 47832447000599)) (node (lf 139650796011678) (lf 9371927873127721943092) (lf 139650796011678) (lf 139650796011678)) (node (lf 7181475939) (lf 8855464092651374805076) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 8781541966586139164680) (lf 3490133) (lf 3490133))) (node (node (lf 14966579355) (lf 918820091662532636) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 8855473083357955145782) (lf 4899512329) (lf 4899512329)) (node (lf 131407411962059) (lf 9372063005305799114848) (lf 131407411962059) (lf 131407411962059)) (node (lf 83571944112152) (lf 7010528442413815775254) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 1335443) (lf 1144037459715145824) (lf 7969876236634862157862) (lf 1335443)) (node (lf 26941055082509) (lf 1116998268757737516) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237781) (lf 1035933474257174592) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 1130522264866586662) (lf 7986667575) (lf 7986667575))) (node (node (lf 927828394321723526) (lf 7822284261949826400280) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12953526455) (lf 98961818337332) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 1035951066443415624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 8191029983444245594120) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 810733698726395932) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 1116992771199549494) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 1053962166686400598) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408225) (lf 828755799320117260) (lf 3408225) (lf 3408225))) (node (node (lf 2886000675) (lf 1080949679992782876) (lf 2886000675) (lf 2886000675)) (node (lf 129207314800843) (lf 1080969471201902650) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 1130494775062216712) (lf 62129856929895) (lf 62129856929895)) (node (lf 100064886702124) (lf 7969885235038023893014) (lf 100064886702124) (lf 100064886702124)))) (node (node (node (lf 10000343173) (lf 8633778871607937433624) (lf 855785096081817648) (lf 10000343173)) (node (lf 16174817457) (lf 1053954470104891436) (lf 16174817457) (lf 16174817457)) (node (lf 65426780905495) (lf 1035933474257289280) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1103490772168654896) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 1143997876692123672) (lf 14161207443) (lf 14161207443)) (node (lf 9150449853405433594008) (lf 8855301945472603127860) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825498701911) (lf 8634031101774372962380) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 7231862342004387381256) (lf 3195173) (lf 3195173))) (node (node (lf 972878684850667656) (lf 8264961085922410414108) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 117111747289283) (lf 1035927976699035702) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219142) (lf 1117021358502264918) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457387) (lf 7969669061156398088212) (lf 3457387) (lf 3457387))) (node (node (lf 125906229436579) (lf 98959939239980) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871693) (lf 1008918473160097850) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452495) (lf 1130525561656688652) (lf 140203773452495) (lf 140203773452495)) (node (lf 864791193073483830) (lf 8191246166121964421146) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 1188989885655097348) (lf 810731499703140376) (lf 909835988728627270) (lf 1188989885655097348)) (node (lf 1387137825643986964) (lf 1026943867054456876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332425) (lf 112155958018120) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310257855) (lf 1103490773108179006) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99516339658901) (lf 1116976278525362200) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738356244535) (lf 8486457135990288580660) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621381278) (lf 9150639015030982262860) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227975) (lf 855785093397463048) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 1144000075715264540) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687883331) (lf 1035927976699150390) (lf 56630687883331) (lf 56630687883331)) (node (lf 1974503) (lf 8855491117547673960538) (lf 1974503) (lf 1974503)) (node (lf 3449251) (lf 7305766418486741418004) (lf 3449251) (lf 3449251))) (node (node (lf 12416589991) (lf 100060390408236) (lf 12416589991) (lf 12416589991)) (node (lf 6510190665) (lf 128649974693946) (lf 6510190665) (lf 6510190665)) (node (lf 811059) (lf 137999044313114) (lf 811059) (lf 811059)) (node (lf 116557292929096) (lf 882809985133166624) (lf 116557292929096) (lf 116557292929096))))) (node (node (node (node (lf 1106053) (lf 136348770959446) (lf 7453250308979743342630) (lf 1106053)) (node (lf 11476942986) (lf 131948912001068) (lf 11476942986) (lf 11476942986)) (node (lf 1744981) (lf 1144040757645852730) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 1130496976098770982) (lf 2007253) (lf 2007253))) (node (node (lf 918813498284261508) (lf 9150404799263056248856) (lf 8781650082664010203198) (lf 918813498284261508)) (node (lf 135802505322663) (lf 7527091336166825705524) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007576) (lf 126450683002952) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326217) (lf 6493920521460625080328) (lf 3326217) (lf 3326217))) (node (node (lf 1252047979033059346) (lf 85765799641116) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 106115691389105) (lf 8855473082258443518004) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 8855473099850629562452) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 6124985642184786214924) (lf 3490135) (lf 3490135))) (node (node (lf 999903581552459926) (lf 954848888681562140) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 58829979623499) (lf 9150666024534118629430) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498218) (lf 9372063007504822370404) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 1035911486239457304) (lf 882806692101259286) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1089541) (lf 1117021359777448042) (lf 891813892698193962) (lf 1089541)) (node (lf 909361) (lf 5771952172) (lf 909361) (lf 909361)) (node (lf 9003002018649834406036) (lf 1144019866924679232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 1130500274902138922) (lf 17114783975) (lf 17114783975))) (node (node (lf 96766755176584) (lf 8633941001194523066392) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622839) (lf 1035926877187293236) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 1144037459110920264) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 738665108095631368) (lf 3326231) (lf 3326231))) (node (node (lf 48929945329673) (lf 810733700605444124) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235342531) (lf 864791189785149494) (lf 15235342531) (lf 15235342531)) (node (lf 195719848296484) (lf 1026943867054456918) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375461) (lf 891813890684928012) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 116553870278714) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584211047) (lf 134702523547656) (lf 7584211047) (lf 7584211047)) (node (lf 9328836652) (lf 8781650060673777647638) (lf 9328836652) (lf 9328836652)))) (node (node (node (lf 11074117765) (lf 83566776385560) (lf 7305793455477668479024) (lf 11074117765)) (node (lf 3691421747) (lf 1008922871206674476) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 9371927879724791709760) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007277) (lf 1103512762401538096) (lf 2007277) (lf 2007277))) (node (node (lf 29139004497941) (lf 954846689658306584) (lf 29139004497941) (lf 29139004497941)) (node (lf 11584834533905444192282) (lf 98961818452020) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1576329145255452758) (lf 1008918473160179788) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3391797) (lf 7231871349203642138632) (lf 3391797) (lf 3391797))) (node (node (lf 50031738707987) (lf 9150404801462079504412) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289221) (lf 1144014369366540342) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 1144050653250650198) (lf 15504007367) (lf 15504007367)) (node (lf 3457393) (lf 882786895388737556) (lf 3457393) (lf 3457393))) (node (node (lf 125906229436549) (lf 954862082686615596) (lf 125906229436549) (lf 125906229436549)) (node (lf 990904631520952460) (lf 1144026463994478650) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144046262788341966) (lf 1130496974890811412) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 1080963975187660854) (lf 101166210138144) (lf 1080963975187660854) (lf 1080963975187660854)))) (node (node (node (lf 10268844169) (lf 7822230218754297856024) (lf 972888582535184458) (lf 10268844169)) (node (lf 1098979476296319140) (lf 1144037459110920236) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972287513) (lf 1035940071326974024) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148555360443547838) (lf 1130525565012131902) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 117110136316053) (lf 8486484142194890063896) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341815) (lf 9371900851529957670964) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 1008922871206690900) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 972878683709308936) (lf 3195211) (lf 3195211))) (node (node (lf 18143888187405) (lf 9371810766343270563868) (lf 18143888187405) (lf 18143888187405)) (node (lf 113263053914246) (lf 8855419040162426601526) (lf 113263053914246) (lf 113263053914246)) (node (lf 2040037) (lf 9372026973210245202010) (lf 2040037) (lf 2040037)) (node (lf 3187075) (lf 8191246162823429537812) (lf 3187075) (lf 3187075))) (node (node (lf 1368201) (lf 981884780365135916) (lf 1368201) (lf 1368201)) (node (lf 184724396539976) (lf 1053962166686400570) (lf 184724396539976) (lf 184724396539976)) (node (lf 2007267) (lf 1130500273828397082) (lf 2007267) (lf 2007267)) (node (lf 126452897726536) (lf 999907975236206624) (lf 126452897726536) (lf 126452897726536))))) (node (node (node (node (lf 1597573) (lf 1117012563684425818) (lf 882806693175001126) (lf 1597573)) (node (lf 128654337392778) (lf 918839882200645676) (lf 128654337392778) (lf 128654337392778)) (node (lf 1531272257522515988) (lf 1144046255204073530) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147495) (lf 138001058676774) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 954846689523875864) (lf 8191327255104513048646) (lf 1187975)) (node (lf 9076653869361651925142) (lf 8486322028001467220020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 139646433149000) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 7969660047360073564168) (lf 3260685) (lf 3260685))) (node (node (lf 711652314142883974) (lf 954848888547016732) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953567408) (lf 100060390441014) (lf 12953567408) (lf 12953567408)) (node (lf 15772475619) (lf 9150639019429028773972) (lf 15772475619) (lf 15772475619)) (node (lf 3391835) (lf 828744804203675660) (lf 3391835) (lf 3391835))) (node (node (lf 1297071879269613592) (lf 8634031075386093895708) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 113813212455107) (lf 918839882200645690) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177963) (lf 9150666053121420951658) (lf 16175177963) (lf 16175177963)) (node (lf 1116976279532273688) (lf 999900282413105174) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 4630585349) (lf 702645107706527768) (lf 1071957877793341482) (lf 4630585349)) (node (lf 516135) (lf 126450682888236) (lf 516135) (lf 516135)) (node (lf 52232775721031) (lf 8265096213702441074752) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 1130512369530224682) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 954846689523990552) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184565) (lf 1144013269854797876) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 1080990361923141704) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 882780298318970888) (lf 3244315) (lf 3244315))) (node (node (lf 101715094462613) (lf 8633886960198017777692) (lf 101715094462613) (lf 101715094462613)) (node (lf 1613893) (lf 8855301946572114755638) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1117015860944044118) (lf 15906676933) (lf 15906676933)) (node (lf 3506533) (lf 1071957875780075532) (lf 3506533) (lf 3506533))) (node (node (lf 15235113123) (lf 8855464061865049227292) (lf 15235113123) (lf 15235113123)) (node (lf 5167996997) (lf 125351037042746) (lf 5167996997) (lf 5167996997)) (node (lf 8523735147) (lf 1130512367248523272) (lf 8523735147) (lf 8523735147)) (node (lf 128652189450284) (lf 7305658335394219212826) (lf 128652189450284) (lf 128652189450284)))) (node (node (node (lf 13221798021) (lf 83568655433752) (lf 972881985465417790) (lf 13221798021)) (node (lf 12282405043) (lf 1144030862041055276) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 8486529200181396406336) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 134703463465030) (lf 2089087) (lf 2089087))) (node (node (lf 83417800140907063963435012) (lf 8486457120597125791768) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483357) (lf 1144013269854912564) (lf 483357) (lf 483357)) (node (lf 140202833862863) (lf 8265123241897275113548) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522871) (lf 8781397851398063046664) (lf 3522871) (lf 3522871))) (node (node (lf 120407194837147) (lf 954848888547131420) (lf 120407194837147) (lf 120407194837147)) (node (lf 954875284410613892) (lf 8265096208204882935862) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781959) (lf 8855446081551400173658) (lf 16577781959) (lf 16577781959)) (node (lf 3391859) (lf 7305649324896429572116) (lf 3391859) (lf 3391859))) (node (node (lf 6912663591) (lf 1026919677798285356) (lf 6912663591) (lf 6912663591)) (node (lf 1062970472097415308) (lf 1053958868151468090) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 202317723713584) (lf 1130488178931875862) (lf 202317723713584) (lf 202317723713584)) (node (lf 123154631229498) (lf 891809487940616224) (lf 123154631229498) (lf 123154631229498)))) (node (node (node (lf 1400971) (lf 8486313005409049673752) (lf 1071978769453793374) (lf 1400971)) (node (lf 1098979476296204436) (lf 1117018059967332396) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769369) (lf 116554004594760) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 1130514570432561222) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283269) (lf 9150593950447406153752) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691372703) (lf 1035926877187522612) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025212121) (lf 1117009263874195540) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211601) (lf 7305766411889671651336) (lf 3211601) (lf 3211601))) (node (node (lf 121506572181645) (lf 1008892084880998428) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 8855446061760190873654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 9371972933313251541088) (lf 61030076801099) (lf 61030076801099)) (node (lf 3383707) (lf 882787994900365334) (lf 3383707) (lf 3383707))) (node (node (lf 12416491657) (lf 1080963973643681836) (lf 12416491657) (lf 12416491657)) (node (lf 1728595) (lf 1035951066443415610) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 1130514567479771162) (lf 2023651) (lf 2023651)) (node (lf 139647037456456) (lf 7969786163542802956324) (lf 139647037456456) (lf 139647037456456))))) (node (node (node (node (lf 1597575) (lf 1053965467167572064) (lf 999900283486847014) (lf 1597575)) (node (lf 3020251173) (lf 1026926274868150316) (lf 3020251173) (lf 3020251173)) (node (lf 119311307530437) (lf 105558888218688) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 1103490771497566246) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 1080947480969297944) (lf 1695883) (lf 1695883)) (node (lf 106115288719541) (lf 864790088797077556) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066907) (lf 1080983764853276744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 828744803935240200) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 1053928081825562652) (lf 1253401) (lf 1253401)) (node (lf 5033730115) (lf 1026920777309962294) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 9372062998708729348180) (lf 15772442787) (lf 15772442787)) (node (lf 3162463) (lf 101164465258508) (lf 3162463) (lf 3162463))) (node (node (lf 10625756967207516209176) (lf 1008892084881113116) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 129206375243971) (lf 1008911876090232890) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177933) (lf 1130485978969063432) (lf 16175177933) (lf 16175177933)) (node (lf 85771235573788) (lf 8781505945485701529622) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 2483200005) (lf 7822122132363240767512) (lf 8191210146121038413866) (lf 2483200005)) (node (lf 4362477613) (lf 139646433034284) (lf 4362477613) (lf 4362477613)) (node (lf 52232641470487) (lf 8855392024062220468288) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130777) (lf 134702523875376) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013707411) (lf 1026904284635660312) (lf 12013707411) (lf 12013707411)) (node (lf 12953526425) (lf 8043645206227906461748) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 1144042956669141064) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 6125057697579801018376) (lf 3211553) (lf 3211553))) (node (node (lf 119309428007061) (lf 819740897981153308) (lf 119309428007061) (lf 119309428007061)) (node (lf 55531042086981) (lf 100061330079798) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 1144039658134208598) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457383) (lf 5682272796012252938260) (lf 3457383) (lf 3457383))) (node (node (lf 55528894341157) (lf 9150666010240467468316) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849541) (lf 136347495497786) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735759) (lf 1130494775330652172) (lf 140203907735759) (lf 140203907735759)) (node (lf 98965375107124) (lf 891813891624452122) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 1368199) (lf 1053925882802307096) (lf 909834889216999492) (lf 1368199)) (node (lf 12282388627) (lf 131948912230444) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 9371999937318829768768) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563509310) (lf 138003206307928) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516339626131) (lf 9371900836136794882072) (lf 99516339626131) (lf 99516339626131)) (node (lf 434221) (lf 9371864822732938641460) (lf 434221) (lf 434221)) (node (lf 1144037465621479630) (lf 9150593979034708475980) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227973) (lf 7231916385199915925512) (lf 3227973) (lf 3227973))) (node (node (lf 981871590655615114) (lf 1035913683047759900) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1026937276964839556) (lf 9371900852629469298742) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175128805) (lf 9371972930014716657754) (lf 16175128805) (lf 16175128805)) (node (lf 3252619) (lf 855785094202769428) (lf 3252619) (lf 3252619))) (node (node (lf 15503646887) (lf 1116991671687872556) (lf 15503646887) (lf 15503646887)) (node (lf 14966972615) (lf 119852807929914) (lf 14966972615) (lf 14966972615)) (node (lf 132507124990128) (lf 1130500273559961622) (lf 132507124990128) (lf 132507124990128)) (node (lf 105562176553024) (lf 111063023042592) (lf 105562176553024) (lf 105562176553024)))) (node (node (node (lf 1206988891270258692) (lf 819738698957897752) (lf 8191237178713918963774) (lf 1206988891270258692)) (node (lf 11437512784544503578662) (lf 1080992560946429996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 1035944469373550664) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 1130534363252768862) (lf 3514795) (lf 3514795))) (node (node (lf 7822230218758660702340) (lf 9371972893730832941080) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105565935550622) (lf 8265123228703135580212) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101313240) (lf 8634085149367948017748) (lf 15101313240) (lf 15101313240)) (node (lf 3375445) (lf 7969876220142187741192) (lf 3375445) (lf 3375445))) (node (node (lf 990878240020267148) (lf 1080949679992668188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973286983) (lf 8634103147273783115830) (lf 5973286983) (lf 5973286983)) (node (lf 1630363545429098538) (lf 9150639026026098540640) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506559) (lf 828752501456273430) (lf 3506559) (lf 3506559))) (node (node (lf 1515697) (lf 112155286781996) (lf 1515697) (lf 1515697)) (node (lf 5839151171) (lf 1144037459110920250) (lf 5839151171) (lf 5839151171)) (node (lf 2056403) (lf 138000118136864) (lf 2056403) (lf 2056403)) (node (lf 1008918476045942860) (lf 999900283352629284) (lf 1008918476045942860) (lf 1008918476045942860)))))) (node (node (node (node (node (lf 548869) (lf 123154362794070) (lf 7305793448880598712356) (lf 548869)) (node (lf 7181017131) (lf 125351036928044) (lf 7181017131) (lf 7181017131)) (node (lf 14698569923) (lf 1144039658134208570) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 138001058660388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112710479093893) (lf 8412535036313332006936) (lf 8191264200311683235902) (lf 112710479093893)) (node (lf 105015642841255) (lf 819754092120686644) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866671256) (lf 119852807929928) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227913) (lf 828739306377019400) (lf 3227913) (lf 3227913))) (node (node (lf 1252030384833749010) (lf 9372062965723380514840) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1581121) (lf 9150593965840568942644) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 9150611997831264501844) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 8191327221019652587528) (lf 3359063) (lf 3359063))) (node (node (lf 12819095703) (lf 8855355975473992138780) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 9371981917422762115126) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962027) (lf 8855473108646722584676) (lf 131407411962027) (lf 131407411962027)) (node (lf 1008889888475185176) (lf 7453250300183650320406) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1597587) (lf 1144037459983581280) (lf 7969885243834116915238) (lf 1597587)) (node (lf 401451) (lf 1144019866924613676) (lf 401451) (lf 401451)) (node (lf 119311307415701) (lf 1053947873035092032) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114800375) (lf 1130525563401519142) (lf 17114800375) (lf 17114800375))) (node (node (lf 9731940489) (lf 864774697110732824) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719513) (lf 981883680853540916) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224362949183415074970) (lf 1053965465221333064) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 693629111553441800) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233367) (lf 7084360458003596869660) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235326147) (lf 864791188845625398) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 1080983764853276758) (lf 195719848542244) (lf 195719848542244)) (node (lf 3440993) (lf 7969759128750899150860) (lf 3440993) (lf 3440993))) (node (node (lf 11476967587) (lf 1116978477548617756) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 1116998268757737530) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 1130496974085505032) (lf 69826572574827) (lf 69826572574827)) (node (lf 9328607276) (lf 8191246163922941165590) (lf 9328607276) (lf 9328607276)))) (node (node (node (lf 11074084997) (lf 8855139800492854706200) (lf 972878686393663536) (lf 11074084997)) (node (lf 132504104607889) (lf 1080976068271767596) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151174) (lf 1053947873035206720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056411) (lf 1130512369932877872) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 7822338305145354944536) (lf 12013756563) (lf 12013756563)) (node (lf 4228341787) (lf 9371810779537410097204) (lf 4228341787) (lf 4228341787)) (node (lf 69825364451415) (lf 8855392030659290234956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 6494001586253917896712) (lf 3309861) (lf 3309861))) (node (node (lf 972878684850651272) (lf 8412535038512355262492) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 125907840311491) (lf 1053942375476953142) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219110) (lf 1144042956669141078) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3285391) (lf 828747003763834900) (lf 3285391) (lf 3285391))) (node (node (lf 12148056197) (lf 864790088797028396) (lf 12148056197) (lf 12148056197)) (node (lf 121509793800333) (lf 1035940071326974010) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788374758) (lf 1130485979774369812) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 100064618414134) (lf 8191327230915257237530) (lf 100064618414134) (lf 100064618414134)))) (node (node (node (lf 145140366778372) (lf 7084360455804573614104) (lf 972886383511928902) (lf 145140366778372)) (node (lf 101716973740181) (lf 1053965465221333036) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769429) (lf 981896874993221704) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203773386943) (lf 1130512370872401982) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108525703317) (lf 1143997876692238360) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362592315) (lf 8634031088580233429044) (lf 4362592315) (lf 4362592315)) (node (lf 1144036915530023070) (lf 9150666036628746534988) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260743) (lf 882806691161735176) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236557) (lf 864776895194464284) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468220762355195970) (lf 1116992771199778870) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2040039) (lf 9150639022727563657306) (lf 2040039) (lf 2040039)) (node (lf 3473785) (lf 7305793440084505690132) (lf 3473785) (lf 3473785))) (node (node (lf 11879637129) (lf 918834384642424876) (lf 11879637129) (lf 11879637129)) (node (lf 7583932489) (lf 136347495612474) (lf 7583932489) (lf 7583932489)) (node (lf 679987) (lf 1130493676758532122) (lf 679987) (lf 679987)) (node (lf 9060401224) (lf 891820483057057824) (lf 9060401224) (lf 9060401224))))) (node (node (node (node (lf 1138821) (lf 1008926172358901850) (lf 828759099599880230) (lf 1138821)) (node (lf 128654337392778) (lf 136347495383084) (lf 128654337392778) (lf 128654337392778)) (node (lf 46734814781461) (lf 1080992560946430010) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007221) (lf 1103478676869480486) (lf 2007221) (lf 2007221))) (node (node (lf 918820095555379338) (lf 9371765728147973521432) (lf 7969885260326791331908) (lf 918820095555379338)) (node (lf 135802505322647) (lf 7822239241346715402292) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454554264) (lf 128649974693960) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3178765) (lf 828743704423596040) (lf 3178765) (lf 3178765))) (node (node (lf 100615582834835) (lf 864776894657429532) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115624272048) (lf 9371981916323250487348) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772459235) (lf 9150621005030519259220) (lf 15772459235) (lf 15772459235)) (node (lf 3277145) (lf 6493920523659648335884) (lf 3277145) (lf 3277145))) (node (node (lf 53328528777241) (lf 8265096193911231774748) (lf 53328528777241) (lf 53328528777241)) (node (lf 1486237360156401730) (lf 9372026953419035902006) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 9224444023324234301610) (lf 9150639029324633423974) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 1035911486507892760) (lf 891813891356016662) (lf 1035911486507892760) (lf 1035911486507892760)))) (node (node (node (lf 872488965) (lf 1117024658043895920) (lf 909828291207708714) (lf 872488965)) (node (lf 352295) (lf 119852807815212) (lf 352295) (lf 352295)) (node (lf 9002984002601856041108) (lf 8265060184905422045248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 134702523826218) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 9150449835259330035736) (lf 1204243) (lf 1204243)) (node (lf 136901614297241) (lf 1053941275965210676) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853197) (lf 1080989262411497544) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 747672307484590088) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233353) (lf 8264952078723155656732) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161633475) (lf 8412580088802280210486) (lf 14161633475) (lf 14161633475)) (node (lf 15906676963) (lf 1035951066443415638) (lf 15906676963) (lf 15906676963)) (node (lf 3391845) (lf 909828289194442764) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 8855446047466539712540) (lf 12013854883) (lf 12013854883)) (node (lf 8634058123378647646346) (lf 5771952186) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523751535) (lf 138001058430984) (lf 8523751535) (lf 8523751535)) (node (lf 119856096297004) (lf 101165404782618) (lf 119856096297004) (lf 119856096297004)))) (node (node (node (lf 13221601413) (lf 864774695634173976) (lf 7969876242132420296752) (lf 13221601413)) (node (lf 3959857203) (lf 1026937269984591916) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 8412724209487914467392) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 1130534360165761072) (lf 2007261) (lf 2007261))) (node (node (lf 46731190542357) (lf 8043735262827291246616) (lf 46731190542357) (lf 46731190542357)) (node (lf 532539) (lf 981883680853655604) (lf 532539) (lf 532539)) (node (lf 123710025195727) (lf 1080976068271849548) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 7305658325498614562824) (lf 3359031) (lf 3359031))) (node (node (lf 1270046982634954770) (lf 9371765730346996776988) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 125907840311429) (lf 918834385313693750) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 8412724223781565628506) (lf 16577847527) (lf 16577847527)) (node (lf 3482023) (lf 891794094777696276) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682161262724) (lf 98961818288172) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062962225558880396) (lf 116554004594746) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1144045712696983758) (lf 1130507970007253012) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 1116992772475125814) (lf 891803990382395424) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 684626317392527492) (lf 810731501582188568) (lf 999910180299456586) (lf 684626317392527492)) (node (lf 1098979476296319124) (lf 1035953265466703916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426865689) (lf 1053954470104891464) (lf 66526426865689) (lf 66526426865689)) (node (lf 1148555359906676926) (lf 1130534361105285182) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 99516339626117) (lf 9371927857734559154200) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823216705591) (lf 981883680853770292) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338081) (lf 1026937269984608340) (lf 6510338081) (lf 6510338081)) (node (lf 3244363) (lf 999900281473581064) (lf 3244363) (lf 3244363))) (node (node (lf 2214830101) (lf 918820090991411228) (lf 2214830101) (lf 2214830101)) (node (lf 1035941177349128326) (lf 9150566945342316298294) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040049) (lf 9372063002007264231514) (lf 2040049) (lf 2040049)) (node (lf 3219847) (lf 8781541973183208931348) (lf 3219847) (lf 3219847))) (node (node (lf 12416589989) (lf 1026920777309929516) (lf 12416589989) (lf 12416589989)) (node (lf 184725470281800) (lf 1117012562409111610) (lf 184725470281800) (lf 184725470281800)) (node (lf 2007251) (lf 138001058578458) (lf 2007251) (lf 2007251)) (node (lf 128651921014856) (lf 828753601907441700) (lf 128651921014856) (lf 128651921014856))))) (node (node (node (node (lf 1138823) (lf 1144034161448697946) (lf 891813892429758502) (lf 1138823)) (node (lf 26941055131685) (lf 954868679756480556) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544182333624451366932) (lf 1144050653250650170) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147479) (lf 1130507971215212582) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 1008889885857628184) (lf 8781650087062056714310) (lf 1302673)) (node (lf 9076626847213796245654) (lf 8633895980591412068404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 1008926169741606984) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 6124994647185017716744) (lf 3326221) (lf 3326221))) (node (node (lf 819738705199775878) (lf 85767678689308) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953518256) (lf 918834384642457654) (lf 12953518256) (lf 12953518256)) (node (lf 15504007363) (lf 9371999948313946046548) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 7231799293808627335180) (lf 3440987) (lf 3440987))) (node (node (lf 1297089471455658008) (lf 8855392004271011168284) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 120410416455883) (lf 954868679756480570) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726117) (lf 9372063010803357253738) (lf 15906726117) (lf 15906726117)) (node (lf 1143997877296545816) (lf 1071957876451164182) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 1409392645) (lf 702645108646051864) (lf 7231979454286396899370) (lf 1409392645)) (node (lf 909351) (lf 128649974579244) (lf 909351) (lf 909351)) (node (lf 52232775720983) (lf 8412670166292385923136) (lf 52232775720983) (lf 52232775720983)) (node (lf 25233924214) (lf 1130514568553513002) (lf 25233924214) (lf 25233924214))) (node (node (lf 3422773267) (lf 83568655663128) (lf 3422773267) (lf 3422773267)) (node (lf 12416622745) (lf 864790089333997620) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 1144040757645852744) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 891787497707929608) (lf 3277083) (lf 3277083))) (node (node (lf 119307280507029) (lf 8855247889082935050268) (lf 119307280507029) (lf 119307280507029)) (node (lf 46734412161093) (lf 9150449851752004452406) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1144037459110920278) (lf 15906676901) (lf 15906676901)) (node (lf 3359079) (lf 8781505939988143390732) (lf 3359079) (lf 3359079))) (node (node (lf 8338730055520019054755) (lf 9150611967044938924060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996941) (lf 126450682888250) (lf 5167996941) (lf 5167996941)) (node (lf 132507192090855) (lf 1103500665089097736) (lf 132507192090855) (lf 132507192090855)) (node (lf 131950455947308) (lf 7305703371390492999706) (lf 131950455947308) (lf 131950455947308)))) (node (node (node (lf 7231862348606289805445) (lf 1008889885857513496) (lf 999903583229689918) (lf 7231862348606289805445)) (node (lf 12148170915) (lf 119852807929900) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603545) (lf 9371972915721065496640) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826438225983) (lf 138001998348358) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83418980732527781374738436) (lf 8634031073187070640152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532533) (lf 7822338320538517733428) (lf 532533) (lf 532533)) (node (lf 140202833862815) (lf 8855419052257054507084) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391803) (lf 828755799051681800) (lf 3391803) (lf 3391803))) (node (node (lf 120407060603027) (lf 85767678803996) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026932878448541828) (lf 8486457137089800208438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 9150593986731289870426) (lf 15503777959) (lf 15503777959)) (node (lf 3424627) (lf 828753600833699860) (lf 3424627) (lf 3424627))) (node (node (lf 1324114369164140578) (lf 1035926877187244076) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13893198023) (lf 1080980466318344250) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 137998775877654) (lf 16175194349) (lf 16175194349)) (node (lf 128652189450298) (lf 104465953177632) (lf 128652189450298) (lf 128652189450298)))) (node (node (node (lf 1663115) (lf 8633886957998994522136) (lf 7305793463174249873470) (lf 1663115)) (node (lf 1499191) (lf 1053968763756265516) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 981901273039798344) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 1103500669249847366) (lf 3227907) (lf 3227907))) (node (node (lf 6641530511650192507012) (lf 9371954879332323426328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 140200686117047) (lf 1080962874132316212) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958095064) (lf 1144030862041071700) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244369) (lf 7969849198544423469064) (lf 3244369) (lf 3244369))) (node (node (lf 86321998758028) (lf 1026906483658915868) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899528773) (lf 9150593966940080570422) (lf 4899528773) (lf 4899528773)) (node (lf 61030076604459) (lf 8855473106447699329120) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408255) (lf 891795194289324054) (lf 3408255) (lf 3408255))) (node (node (lf 1515685) (lf 1144014369366392876) (lf 1515685) (lf 1515685)) (node (lf 5839167571) (lf 1053965465221333050) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1130525562596212762) (lf 2023635) (lf 2023635)) (node (lf 112159246434380) (lf 882806693040783396) (lf 112159246434380) (lf 112159246434380))))) (node (node (node (node (lf 1204363) (lf 1080987064931844192) (lf 1071957877524906022) (lf 1204363)) (node (lf 24741897609229) (lf 1035933474257109036) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 981890277923422272) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800631) (lf 1130512369261789222) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 1116976278525132824) (lf 1302663) (lf 1302663)) (node (lf 12416639157) (lf 98960878813236) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 1117012562409111624) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 7231799291609604079624) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 1080949679992438812) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033746499) (lf 1035927976698921014) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 1008926169741606998) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244383) (lf 891789696731185164) (lf 3244383) (lf 3244383))) (node (node (lf 1335331) (lf 1026906483659030556) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 1026926274868150330) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 1130488177992351752) (lf 15906676941) (lf 15906676941)) (node (lf 85770967253020) (lf 7305793441184017317910) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 4630683653) (lf 702645110525100056) (lf 8781505956480817807402) (lf 4630683653)) (node (lf 7583834161) (lf 954875276826345516) (lf 7583834161) (lf 7583834161)) (node (lf 47834326425623) (lf 9371900858127027437632) (lf 47834326425623) (lf 47834326425623)) (node (lf 16711884985) (lf 138001058758704) (lf 16711884985) (lf 16711884985))) (node (node (lf 14161191059) (lf 1035911484024619032) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 8265006135112823734324) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1117024657037197384) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 6493992579054663139336) (lf 3244321) (lf 3244321))) (node (node (lf 828746454143238280) (lf 819740898920677404) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926090784102505085681668) (lf 981884780365283382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1053968763756265558) (lf 1892455) (lf 1892455)) (node (lf 3359083) (lf 675621310113693716) (lf 3359083) (lf 3359083))) (node (node (lf 10773348923200854310916) (lf 9372026939125384740892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886871749) (lf 139646433034298) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485287) (lf 1130496974353940492) (lf 140203773485287) (lf 140203773485287)) (node (lf 98965106786356) (lf 972878684917268506) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 1630343) (lf 1080947480969183256) (lf 972885284000301124) (lf 1630343)) (node (lf 819754100241744018) (lf 136347495612460) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426882121) (lf 9150666030031676768320) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884026638398) (lf 138003608961118) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117108525670547) (lf 981868287690981400) (lf 117108525670547) (lf 117108525670547)) (node (lf 434205) (lf 954862082821095476) (lf 434205) (lf 434205)) (node (lf 1008928926708908190) (lf 9371954907919625748556) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342661) (lf 7305703361494888349704) (lf 3342661) (lf 3342661))) (node (node (lf 981870491076804746) (lf 1053928081825677340) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1630279) (lf 981884780365398070) (lf 1630279) (lf 1630279)) (node (lf 16711999717) (lf 8634112174264247173210) (lf 16711999717) (lf 16711999717)) (node (lf 3375481) (lf 882806691967041556) (lf 3375481) (lf 3375481))) (node (node (lf 1035927981061849222) (lf 1144013269854748716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 123151745466426) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 1130507970141470742) (lf 974947) (lf 974947)) (node (lf 1008911878707740736) (lf 118759604551712) (lf 1008911878707740736) (lf 1008911878707740736)))) (node (node (node (lf 1207006483456303108) (lf 7084369463003828371480) (lf 8781532989073698357310) (lf 1207006483456303108)) (node (lf 11437512784544503578646) (lf 1117021358502264876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622493337) (lf 1053958868151468104) (lf 123709622493337) (lf 123709622493337)) (node (lf 3547567) (lf 5682227753418909384712) (lf 3547567) (lf 3547567))) (node (node (lf 7822230220957683957892) (lf 8634112137980363456536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139650863194294) (lf 8486484157588052852788) (lf 139650863194294) (lf 139650863194294)) (node (lf 15101296856) (lf 8855446078252865290324) (lf 15101296856) (lf 15101296856)) (node (lf 3391829) (lf 8191237149027105013768) (lf 3391829) (lf 3391829))) (node (node (lf 120956816359564) (lf 1116978477548503068) (lf 120956816359564) (lf 120956816359564)) (node (lf 4899528713) (lf 8855464076158700388406) (lf 4899528713) (lf 4899528713)) (node (lf 1630361895557480490) (lf 9371999954911015813216) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83572212203544) (lf 828753600967917590) (lf 83572212203544) (lf 83572212203544))) (node (node (lf 1450121) (lf 116553870164012) (lf 1450121) (lf 1450121)) (node (lf 5839151123) (lf 1035953265466703930) (lf 5839151123) (lf 5839151123)) (node (lf 2056371) (lf 138001460477984) (lf 2056371) (lf 2056371)) (node (lf 1080976069815566412) (lf 1071957877390688292) (lf 1080976069815566412) (lf 1080976069815566412)))))) (node (node (node (node (node (lf 548883) (lf 126452897726550) (lf 8191246171619522560036) (lf 548883)) (node (lf 58827831877675) (lf 126450682773548) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 1053968763756265530) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 1130507971080994852) (lf 2040053) (lf 2040053))) (node (node (lf 702640716170477700) (lf 8486322012608304431128) (lf 8191327250706466537534) (lf 702640716170477700)) (node (lf 105015642841239) (lf 7084369478396991160372) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454554264) (lf 123151745466440) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260681) (lf 6051198663690790535176) (lf 3260681) (lf 3260681))) (node (node (lf 1252047977019793426) (lf 810733698323677212) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 4362592305) (lf 9371954894725486215220) (lf 4362592305) (lf 4362592305)) (node (lf 6913024035) (lf 9371972926716181774420) (lf 6913024035) (lf 6913024035)) (node (lf 3408215) (lf 8781623031379431981064) (lf 3408215) (lf 3408215))) (node (node (lf 14966579351) (lf 9150503880653881835548) (lf 14966579351) (lf 14966579351)) (node (lf 5973286921) (lf 9150639002936354357302) (lf 5973286921) (lf 5973286921)) (node (lf 131407411765419) (lf 9150666049822886068324) (lf 131407411765419) (lf 131407411765419)) (node (lf 1026904286984699928) (lf 828759098526138390) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1597603) (lf 1080989263955099748) (lf 7453277332776530870314) (lf 1597603)) (node (lf 401447) (lf 112155286896684) (lf 401447) (lf 401447)) (node (lf 121510330671253) (lf 1080969471201968192) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 1103512761730449446) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 8412580072309605793816) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 1008905279020417076) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 1080987063388209224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 6125012661583527231496) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 810733699665920028) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624729795) (lf 7527136373262611120182) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 1117012562409111638) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490145) (lf 7969786150348663422988) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 1144000075715493916) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1144019866924613690) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211051) (lf 1103478674856214536) (lf 7584211051) (lf 7584211051)) (node (lf 9060286508) (lf 7969903249436533407766) (lf 9060286508) (lf 9060286508)))) (node (node (node (lf 13221568645) (lf 9371648634557661675544) (lf 1071957878195994672) (lf 13221568645)) (node (lf 131954281685136) (lf 1144026463994478636) (lf 131954281685136) (lf 131954281685136)) (node (lf 103367511432038939215151126) (lf 1144019866924793920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056429) (lf 1103500667773452336) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 8265060162915189489688) (lf 14161240211) (lf 14161240211)) (node (lf 3959775259) (lf 918833285130944564) (lf 3959775259) (lf 3959775259)) (node (lf 1576312652513886294) (lf 9150539935839179931724) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3260711) (lf 828753600028393480) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 8486322014807327686684) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 1080963973643829302) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 1117024657037197398) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408241) (lf 7305604288900155785236) (lf 3408241) (lf 3408241))) (node (node (lf 15369412773) (lf 98960878764076) (lf 15369412773) (lf 15369412773)) (node (lf 130305886822541) (lf 1053954470104891450) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796814) (lf 137998641659924) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 1008906381149601846) (lf 101166075904032) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 145140366901257) (lf 810731500642664472) (lf 999907981276201030) (lf 145140366901257)) (node (lf 99517816152213) (lf 1080987063388209196) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 1008918473160097864) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555360443678942) (lf 1130514569895690302) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99516071190661) (lf 8265123213309972791320) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823350956091) (lf 8855392017465150701620) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 9372026965513663807564) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 891813890416492552) (lf 3342663) (lf 3342663))) (node (node (lf 2214830107) (lf 8486367050803601473564) (lf 2214830107) (lf 2214830107)) (node (lf 1468229558448218178) (lf 1144014369366655030) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16712081637) (lf 9371999951612480929882) (lf 16712081637) (lf 16712081637)) (node (lf 3506553) (lf 7453376399873705295892) (lf 3506553) (lf 3506553))) (node (node (lf 1450151) (lf 954863182198259756) (lf 1450151) (lf 1450151)) (node (lf 7584096333) (lf 139646433148986) (lf 7584096333) (lf 7584096333)) (node (lf 1666396739890462770) (lf 1130494776270176282) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 123154362794056) (lf 999906875724562464) (lf 123154362794056) (lf 123154362794056))))) (node (node (node (node (lf 1204357) (lf 1008926172627337306) (lf 7453277330577507614758) (lf 1204357)) (node (lf 15704875146) (lf 139646432919596) (lf 15704875146) (lf 15704875146)) (node (lf 48933972254741) (lf 1144042956669141050) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 1130500274633703462) (lf 2023543) (lf 2023543))) (node (node (lf 918820095354028164) (lf 864774695634288664) (lf 8191246189211708604484) (lf 918820095354028164)) (node (lf 7010591510958326464662) (lf 819754093999734836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 131948912230472) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7231790284410349322248) (lf 3195149) (lf 3195149))) (node (node (lf 100615985504407) (lf 85766739165212) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115624272048) (lf 9372062981116543303732) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 9371981933915436531796) (lf 15369789635) (lf 15369789635)) (node (lf 3342681) (lf 828743704692031500) (lf 3342681) (lf 3342681))) (node (node (lf 53330676293661) (lf 8412670146501176623132) (lf 53330676293661) (lf 53330676293661)) (node (lf 1486246156249423938) (lf 9372062982216054931510) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 9224435015574619766954) (lf 9150666050922397696102) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 1080947482513244184) (lf 909828289865531414) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 1409359877) (lf 1117024658312331376) (lf 972878685991010346) (lf 1409359877)) (node (lf 516139) (lf 123151745351724) (lf 516139) (lf 516139)) (node (lf 9003002017000365523092) (lf 8855355995265201438784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 138001058709546) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 9371810764144247308312) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 1080962874132086836) (lf 12953526453) (lf 12953526453)) (node (lf 14832853149) (lf 1144039658134208584) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 792708304429383688) (lf 3162395) (lf 3162395))) (node (node (lf 10330573011789929414664) (lf 8412526031313100505116) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15235375299) (lf 8486367065097252634678) (lf 15235375299) (lf 15235375299)) (node (lf 15369789637) (lf 1053965465221333078) (lf 15369789637) (lf 15369789637)) (node (lf 3424613) (lf 972878683977744396) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 9150593952646429409308) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 119852807815226) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 1130507969201946632) (lf 69826438324327) (lf 69826438324327)) (node (lf 123154631229484) (lf 891797393312579610) (lf 123154631229484) (lf 123154631229484)))) (node (node (node (lf 11074183301) (lf 83567715909656) (lf 7969885249331675054128) (lf 11074183301)) (node (lf 3557187619) (lf 1053958868151468076) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348821) (lf 8634085138372831739968) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 138001461477438) (lf 1941725) (lf 1941725))) (node (node (lf 46732801155093) (lf 8265096191712208519192) (lf 46732801155093) (lf 46732801155093)) (node (lf 483381) (lf 1008905279020531764) (lf 483381) (lf 483381)) (node (lf 140202833862875) (lf 1117004865827684428) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408183) (lf 7969741112153366380552) (lf 3408183) (lf 3408183))) (node (node (lf 1270064574820999186) (lf 864776894657544220) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 125908377182341) (lf 9150503894947532996662) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 8486511200076538052698) (lf 16040911047) (lf 16040911047)) (node (lf 3506545) (lf 972858889278324756) (lf 3506545) (lf 3506545))) (node (node (lf 1368103) (lf 981883680853491756) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 1008922871206674490) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 1103490770289606676) (lf 1974385) (lf 1974385)) (node (lf 9060286522) (lf 972868784883023904) (lf 9060286522) (lf 9060286522)))) (node (node (node (lf 1155211) (lf 8264952076524132401176) (lf 999917876880851032) (lf 1155211)) (node (lf 9002839869819446395028) (lf 1053967664244621356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 1117004865827602504) (lf 66526963769417) (lf 66526963769417)) (node (lf 9408965512754617893054) (lf 1103490773510832196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108525670533) (lf 8412724187497681911832) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341883) (lf 1008905279020646452) (lf 8523341883) (lf 8523341883)) (node (lf 6510288929) (lf 1053958868151484500) (lf 6510288929) (lf 6510288929)) (node (lf 3391821) (lf 1071957875511640072) (lf 3391821) (lf 3391821))) (node (node (lf 2214830093) (lf 954848888547246108) (lf 2214830093) (lf 2214830093)) (node (lf 126457193447558) (lf 9371927874227233570870) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355549855972) (lf 8634103170363527299168) (lf 136355549855972) (lf 136355549855972)) (node (lf 3416479) (lf 828747003898052630) (lf 3416479) (lf 3416479))) (node (node (lf 11879620745) (lf 1035927976698888236) (lf 11879620745) (lf 11879620745)) (node (lf 184725470445644) (lf 1144034160575987770) (lf 184725470445644) (lf 184725470445644)) (node (lf 2007219) (lf 1130507970409906202) (lf 2007219) (lf 2007219)) (node (lf 131950455947336) (lf 828755800930730020) (lf 131950455947336) (lf 131950455947336))))) (node (node (node (node (lf 1204359) (lf 1026943869403299936) (lf 909828290939273254) (lf 1204359)) (node (lf 3288703019) (lf 105558888153132) (lf 3288703019) (lf 3288703019)) (node (lf 1531270608053633044) (lf 918839882200711232) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 1103489671985922086) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 1026904284635545624) (lf 8781650096957661364312) (lf 1695889)) (node (lf 9076653869361651826838) (lf 8855256909476329340980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 1035947767908483144) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178773) (lf 6272568599774962565128) (lf 3178773) (lf 3178773))) (node (node (lf 819742003801809030) (lf 1026906483658686492) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1597507) (lf 954863182198292534) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 9150666041026793046100) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 828747003226963980) (lf 3473755) (lf 3473755))) (node (node (lf 1297089473536073756) (lf 9150539909450900865052) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 129206509478091) (lf 105558888153146) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 9372063014101892137072) (lf 15906726093) (lf 15906726093)) (node (lf 1143997877564981272) (lf 7305766419586253045782) (lf 1143997877564981272) (lf 1143997877564981272)))) (node (node (node (lf 2483134469) (lf 7084252369413516525592) (lf 7453340383171314171946) (lf 2483134469)) (node (lf 909375) (lf 131948912115756) (lf 909375) (lf 909375)) (node (lf 48934106488855) (lf 8486457142587358347328) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161176) (lf 1130525563669954602) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 981868287690866712) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 7822284277342989189172) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 1080992560946430024) (lf 14832804045) (lf 14832804045)) (node (lf 3326235) (lf 909801896485847048) (lf 3326235) (lf 3326235))) (node (node (lf 119307280507017) (lf 9150395794262824747036) (lf 119307280507017) (lf 119307280507017)) (node (lf 55530505183301) (lf 918834384642572342) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 1080989262411497558) (lf 15369543845) (lf 15369543845)) (node (lf 3408231) (lf 8191246158425383026700) (lf 3408231) (lf 3408231))) (node (node (lf 1351717) (lf 8855473069064303984668) (lf 1351717) (lf 1351717)) (node (lf 5167947789) (lf 128649974579258) (lf 5167947789) (lf 5167947789)) (node (lf 140203907735787) (lf 1130522262853320712) (lf 140203907735787) (lf 140203907735787)) (node (lf 136348770959404) (lf 855785094605422618) (lf 136348770959404) (lf 136348770959404)))) (node (node (node (lf 1122439) (lf 1026904284635430936) (lf 1071961177267748926) (lf 1122439)) (node (lf 12148170899) (lf 125351037157420) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 8634112159970596012096) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884563640414) (lf 138002266783818) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 99516071190675) (lf 8855392002071987912728) (lf 99516071190675) (lf 99516071190675)) (node (lf 532525) (lf 918833285802065972) (lf 532525) (lf 532525)) (node (lf 140202699612367) (lf 9150566957436944203852) (lf 140202699612367) (lf 140202699612367)) (node (lf 3350935) (lf 7010528434717234380808) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 1008892084880883740) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026937276495052932) (lf 8855392018564662329398) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143297191) (lf 9371954915616207143002) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473779) (lf 7305658332095684329492) (lf 3473779) (lf 3473779))) (node (node (lf 12282290339) (lf 1053941275965161516) (lf 12282290339) (lf 12282290339)) (node (lf 14966972619) (lf 1117009263874179130) (lf 14966972619) (lf 14966972619)) (node (lf 16175194289) (lf 1130494776001740822) (lf 16175194289) (lf 16175194289)) (node (lf 131950724382778) (lf 107764488110112) (lf 131950724382778) (lf 131950724382778)))) (node (node (node (lf 1155085) (lf 8855247886883911794712) (lf 7453367415764194721854) (lf 1155085)) (node (lf 30239992635415) (lf 1080990361923141676) (lf 30239992635415) (lf 30239992635415)) (node (lf 103971162662587912732344344) (lf 1008922871206674504) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3449251) (lf 1130534361910591562) (lf 3449251) (lf 3449251))) (node (node (lf 7822122132367603810436) (lf 8486529178191163850776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 140200686117023) (lf 1116991671688151092) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709958095064) (lf 8855419056655101018196) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260753) (lf 8781505937789120135176) (lf 3260753) (lf 3260753))) (node (node (lf 120956816408724) (lf 1035913683047874588) (lf 120956816408724) (lf 120956816408724)) (node (lf 48933166964805) (lf 9371954895824997842998) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 9150621011627589025888) (lf 58830516477995) (lf 58830516477995)) (node (lf 3441023) (lf 972859988789952534) (lf 3441023) (lf 3441023))) (node (node (lf 1351817) (lf 105557411708972) (lf 1351817) (lf 1351817)) (node (lf 6107603027) (lf 1080987063388209210) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1130534358689366042) (lf 2023603) (lf 2023603)) (node (lf 981896878281670732) (lf 909828290805055524) (lf 981896878281670732) (lf 981896878281670732))))) (node (node (node (node (lf 1335435) (lf 1117015861950873696) (lf 7231979452087373643814) (lf 1335435)) (node (lf 3020251149) (lf 1053947873035026476) (lf 3020251149) (lf 3020251149)) (node (lf 117112149942421) (lf 1008911876090298432) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 1130514568285077542) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695879) (lf 1143997876692008984) (lf 1695879) (lf 1695879)) (node (lf 101717107974297) (lf 918833285130829876) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029675210) (lf 1144034160575987784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326229) (lf 7305586267904576503816) (lf 3326229) (lf 3326229))) (node (node (lf 13745439023113) (lf 1116978477548273692) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 1053942375476838454) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1026940568519524438) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 7969732107153134878732) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 1035913683047989276) (lf 2617548835) (lf 2617548835)) (node (lf 120410416439491) (lf 1035933474257109050) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080994218402152652) (lf 137997836353544) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 1008892087498440732) (lf 7969876227838769135638) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 4630814725) (lf 8412417942723020161048) (lf 8781541985277836836906) (lf 4630814725)) (node (lf 62126769446957) (lf 112155958018092) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 1008911876090413120) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521802424) (lf 1130507971886301232) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403111059) (lf 1080947480969412632) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184537) (lf 8486367063997741006900) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690034775) (lf 1144046255204073544) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 828752500516749320) (lf 3277089) (lf 3277089))) (node (node (lf 972861642219094152) (lf 7822239228152575868956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681079912863791333380) (lf 1008906378532159542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365607) (lf 1080990361923141718) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391851) (lf 828744804740546580) (lf 3391851) (lf 3391851))) (node (node (lf 12148056227) (lf 9372062967922403770396) (lf 12148056227) (lf 12148056227)) (node (lf 112713566560397) (lf 954875276826345530) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 138001058463756) (lf 131407411994831) (lf 131407411994831)) (node (lf 1008905281637974068) (lf 999900282681540634) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 1122313) (lf 1116976278525018136) (lf 999906881764573252) (lf 1122313)) (node (lf 1482805) (lf 139646433148972) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 9372062987713613070400) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310388959) (lf 138004682702958) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 117110136283283) (lf 1008889885857857560) (lf 117110136283283) (lf 117110136283283)) (node (lf 368669) (lf 8265096207105371308084) (lf 368669) (lf 368669)) (node (lf 1144037465621479582) (lf 9150611993433217990732) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162439) (lf 7969786148149640167432) (lf 3162439) (lf 3162439))) (node (node (lf 981871590588432522) (lf 1080949679992553500) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 47833655337027) (lf 1008906378532274230) (lf 47833655337027) (lf 47833655337027)) (node (lf 1892581) (lf 8855473103149164445786) (lf 1892581) (lf 1892581)) (node (lf 3408249) (lf 891813891221798932) (lf 3408249) (lf 3408249))) (node (node (lf 11879637157) (lf 100059450884140) (lf 11879637157) (lf 11879637157)) (node (lf 16040845519) (lf 125351037157434) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 1130514567211335702) (lf 974931) (lf 974931)) (node (lf 1080969472745799744) (lf 122058139484192) (lf 1080969472745799744) (lf 1080969472745799744)))) (node (node (node (lf 1207006484530044932) (lf 819738699897421848) (lf 7969885257028256448574) (lf 1207006484530044932)) (node (lf 11437512780695877238806) (lf 1144042956669141036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026649) (lf 1080980466318344264) (lf 136903762026649) (lf 136903762026649)) (node (lf 3383707) (lf 630578716770140168) (lf 3383707) (lf 3383707))) (node (node (lf 7822230220957885309060) (lf 8855473066865280729112) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139650863194270) (lf 8855419039062914973748) (lf 139650863194270) (lf 139650863194270)) (node (lf 1859683) (lf 9150593983432754987092) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 7969885227341442498568) (lf 3424597) (lf 3424597))) (node (node (lf 10671579287) (lf 1144000075715379228) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 9150611981338590085174) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407546245347) (lf 9150666047623862812768) (lf 131407546245347) (lf 131407546245347)) (node (lf 83571943997464) (lf 7969741119849947774998) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 1515657) (lf 5771837484) (lf 1515657) (lf 1515657)) (node (lf 14698586323) (lf 1053967664244621370) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 138002265882656) (lf 1859795) (lf 1859795)) (node (lf 1117004867103031372) (lf 7305766427282834440228) (lf 1117004867103031372) (lf 1117004867103031372)))))))
set_option maxRecDepth 524288 in
private def p32389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36ba607c2131c6129fe89c9111181e17f42f88293054629fa888c30514fd303e1898643181d29fe3208643141229fc1738a1e981b29ec3ea81f31bde19043218c0d141229fc1738a1f1b3b0a8c1874c0d981a37ba607cc0f1741303632086431b3a282253dc7d522221b4c6f547d583e617f42f886410c861f5460691ab227246940c0918705fe0a5412181db14f617148968a74a35b0c2c6f64c0d8c82190c53f47d5981a37bc3ea85fd0be219043218a7f05ce0bb450f89f10546079c1484d9d94fe0bb44f84c0f8c82190c60782e305da316a607c6410c862e241738b30981b07ec89c87d50bfa17c43208643052629fc4f882ed1c9d1f563218a0883e717f42f886410c860b4460781f30faa367489c91a50302461c17f82950486076c6068c070b8a44b26cec7d503e60b446f68de30c860aa40fc919b1b3a22623eac1f305a21f548d5c1fb1bd9077e0ef82908fab303c2fe85f10c8644e40fd8293163e0c448d58ba083e70b4460785fd0be2190c0f987d5227246b48d88e3f062646bc5d051b1a35a190c11d8ba1055e0b6c55651af85d22c7c0f48298a35b44e460785fd0be2190c187829317422c7c8d5c2e91c9d1f566f68deb0c860b443ea820f1bd208540fa8de483e7190c8a191111bd237b4154919b03e622646f18d9d9ba6048c6ce5111830244448c38e3ca353186c261865aa34f01c48c651a58c82468e0c0830283e707e40f98deb042a379289cc17f227146560388645005a00bc6e08dcd017205c40ae512d8b523932888c1810c8208e48c3912c9b8f048c08f8dc68ee31dcc3b891108d331a643b68682a2df37a42ba8df28da7465411c864122de465436982390bfa17c43208295030a44b28d0c54f0b99464e32086432325467e112919d844e382a8b3c3df09c11b4e11c916d062a1b4a085ce371c66459c08546d38c820bf40ed86d2a33719040c28283060545ce0529172a33302e48a85135812a026489a51978c82465a8cad1952309465e18182a505fd46563208643230e02848c9c5cd0ac617228c3c641230d464602c8185050604428c7c6450c8638d486f8e32a31b190c107518b8d7a46263ad8684a30f0bfc1518302a30b08ac726518381420c0a8c0c643228238d2154c64105760aa417e517f805e01828bec76d0d1d45ee853872aa2f314948a3c5e7228e1caa8bbc04b010d45b6726822b22d945d62d28d60a2e701bc0208086937316944dc51718082010c0bd46e38eb61b8a604c207181145be18a82fca2db39348ad82351c1d45ae0118212a27301c489c51698c8a1904272515b9c9a08c48a1915aa2cf02b405991511bd1459603080010209458e2ba8e56a2c31d6c352515f8b5e27528aec76b0d41042e21f810aa2b707a471746b58e8a1ad28acc641012a44b20d5c6430356084a8abc64106160a0417e51558eda1ac236fc76b0dbd39367268e5ea27f19140adc07102b544ce2fe85f100b2016c14a91329c9b450c71c864122aa393418582fd050244fa8aad143044a38e28a9c195029e12fc0835151830244928a7c6a10ed61a028a6c6bb22971db434c514983ce0c528a3c7730ea145161518314a287190c8a0c073041d44fe1168e28a19b01d4866513d8eea1cfe3b7873ea273191489c513b80e244e605f815ea26f07c418a51358092021a899c641013a0c0a898c641225f0254181474b8ef2174c33cc6790e9544b618a82fea257029403651298c2219fc32c5127838e4372892c645224701c40af50a98c2242a2890c6110c691b4e32186410b9a028417f467d8b7219a20d7c67d0da506b60d681af0c09447e1698916a23b104c88dc7030c6e19ee33d8766a233441c33fc67f0ee1445e0c684f0a22b020c1e951138c2618ca888c6110cb51b2e3b786caa21b1834886467f8cfe1d7431b510f8c3e0d84222510d84a609b250dca1b059a2812153c6290c0e0a9c31f510b8c2218da884c1a90051441e30e865a8d9b1dcc36647238dfa1dbc391510581ca05da881c4ad0ca14406081827ca1ff181c15e863e8eab1d542f346ff8ec61bfa87ec6410c4a19a2356c67b0d5943ee37d87118ee61c4233bc6770da209f287cc5e70e2a1d8c3aa50f7888a43d637d87058ee61c12879c245014543c601180250a3943be25d808302f143b60818446a1d717e42f590b6a1d312dc2ce83490791439e2cb84ad073a0f22392c7610ec61c92872c45121c70fd420850e1801e00941a9420d80e6069410644df864e137a86fc07507aa0c9c1d750dd8c1a0abc13550db812a025c26e50d98c82194286bc05d06d543563a286a6a1a7152c2a98604a1a3026c04f80288353069c0d48604a19f01741ea836aa19b0f5c1d750cb87be028a864c4b3079d1c6e3b5871aa18f02dc07b50c589660f4a861c6070c4a18fa607c6410c86303a860c3eb217f1b7c3b586f0a17b1894315856e89bf01d41ea83a686db017418f836c89b7137c05084daa177072c0e18028a17317ec2f690b78976194285ac1ab041542ce31a852521631d7c396c76f0e5942be2598650a15b0e2c24b50ab817a031c0bb50a98c6a19643ae90a78ee61dc2852d0a519fa114c69850a588b2119467850a38c2e18da850c401080600a284fc4bf213b0fe42494c3f987e116422e8c1e987f306c2378c3ea137426c59d846f16bd426e22c845d167d42661f283e919b5) (ReplayFast.packedGroup 6 0xf641d58e05075e38c4190919b07a6028c05391589c0f399c8cd8e569c0b01cc3218213004e19141ec83ae9c070b246fec4910006192432286470c8637dc03a83d907560ebc013832107a6190c11480a30426029c7154df79c6a01cc0d582331c3d37b68ab8e2e9bcb46647174ddf9bc212446ef4dd18ea637426eec6450c86399473590df0922399a6ebd18f092238da6e8ce31046239b26e4c11f020d062e09181068007000c0f3818a9b8719143208bef17ce124421f8dde981f07cc8b78df694ff15d41c8499385c6064a3a9c22f23711b261d78e348d8f462437a46b18c82190c8df418b8316000c0f48e3c8d43466435046a58246264a0c5c0032332062c8ad86a1a38e07561148e3083174594001c6430006061404c81d5046608b40c541d58c86000c0c280991c2a08bc0ea46858d0a08d411b8e148d0b38a41198e6c86d7083c71c42a984860c4a0d1c65506121244625418f841e38d20c5c20f1c61000e00180990c86062c1078dd88317000c1168dd68213190c32091aa80571dbc3a985e6800700ac001822d228637ea015cdf90007063c01580030316042413a8a7f1c2504260c7802b0006062471281091bce048c6e386a10ed61ae42768198831700ac0c4818f00060284320864322da173471286490a9e13e470e84ed087e0df464340038316000c113822d1c05000e320800304ea0bf40c583150246042414c86810d0a1dac3ad86a10d7a06640c981a3044e37aa0d1c161031202cc0b18165020e068c6e191351ba1068e3228641097e130c15488ec8317000c13a818902460424050809d14fe37b472e80b303163814018819f05321a043b586710d4200240838317087e0dac72a418ba30e08b4717402b831e048c084802b0316089c0d18def1c7e02cc6e389930d4205840b2876b0d923704340806310ea00c470341a38466062e01581010212062c0c781231bce385405986a5132636ec0b08163226a3722015c1010212062c0158de71c2a059c0848de70246026432181a28d4b04246f381230132190c0b281a383460b240eac20f1c15068e05986a5029900ae084864904f200ac0bc918d045a38c2015c2790346025404c86c90d8e00ac01680871b81063e0808641060a075413a82fd031e09e435886c903461b1c01680311b82381c43a822723691b1e0848def0166048c050809d0132191432180630d021dac3388009062e0ebc733831d06d639920d1c0990c8606740d18c0e8d63190413a82fd04f2048c0b086c7032a1af43ad86850d621b26050809d06fa0e0c7328e61063e0daa363c1090c8209d417e81010316191417246b18246019a352c6450c821ac43b686bb032a0b9627384da831f0c1432081d504ea0bf409181090c92379c70a80b305c60ba4709889f031e05840bb814d01ca04ec35986b117b2388c3ad876d0d4a1aec083844f0329063e0848de70c9219044b18163031e37245fd813b09f90756091810905ca000c6f38dc70d421dac34081d4853300c403041d5812a0264030802b005a021c6dd40038212000c0ea8de5230e08b46f441d58246042405086410c86067c14c82350e3e37dc36481d48007048c6e386a70e8a1b1c350876b0d0202843208643045a018411a8003006237740eac1d50a7a17326eece39230e3822172c2e50c9204240bc81231bba371c350876b0d021a9c3a286c702460284320864300c208b411a800303aa463429e85cd1c713776084822d231a37a2172c649021205e40b081230142026432286431bce02cc6e386a10d4a1dac3ad86810d6605340a782e51c3e437c1d583bf1c3a38641be82ef8066018a172c4911c4a06241728e14821304248de91c3233237740c181811bfa38c48cc8dfb014219243208643046e38e42e6855709f238cc276843f1a6a0bbc5ee51c7845e089471f4dfda38637740a381f30306060405086490c82190c1178231041237f473685cd0aae13e473291c589da10fc5ee51c3a332060c0c08e6b238308bc71b51bf8aae17328ded1bd234e382a8dec109030208bc70a51b9846e38e26eec109030244e46eb8ddd233208bc6ec51b789da0fc28b2c0a10d53190432185510b9904260c09139237208cc08442998d121aa48b24109a36e44e40c085fd0be2073c14c81830132191432091951bfa39ac09180610d021a14343876b0eb61d1435086bd237e04140848b6f015a130c8de51bf8d7e1a9c04c86450246041408480ad097e46f60ae91bb82c206528dbd1b7227206048dcc2331bb946de0c08279045a469c71851b59c7e09e46ed4e038c86380c1068e2aa36702dc8d85187834a461a8d8c059030e044a36dc75b0db546be05b91908dcf1b5c373518d80de46328d5c5d70b911a66017816300c61a64069519980e606aa8c3c643042301cc1085177a316064a892c07b00c637568c486909b8f02cc0824dc587f212fc24a4c0d859a2ab2572d1390bfa17c409e919905251b563b786d49327064c08291610d7924ce89280b92272371c6e281291ba9235637c86d70d2921d603780a722ed210e421887515ca033449948439086032c06789929087235406888428cf719ec3814a7f8c820c2c17e47138ede1c4a3b0c7630ec129ee6f791391bb91f5638587290ef51bf63b786fc83e707cc3ea8a7b14fe3032896c2271c2929fe53f8e3f234e0894718511183fe)) (q (ReplayFast.packedGroup 6 0x19145e2913902be008c05680b917b614f436486e5045e1d1471b8dd91b961a9c21f8dc897b717f42f881dd03c60a4a5e2c6e72332042c1178de88dcf026c00186450c861b9c0af8023042608bc1198e0a8dcf042c1198de68d63028c053817c8d570df421f86a180c616ce1b282e58dbe1a020a5c10b000619143218df1029638ca0c7c10b000619143218df31c6a052e8b5815e8217063c085916d02161aac2d9410b8216000c320814b06060b94354828117dd0b960c782e50d42089c6098e1c8d430f741138e1c85cb39141ee8c128297042c0c7814b0d42042c0a5912d021608a40a5420f8a86080e01587368297063c71f8e4507ba1ac46e1410b831e052c32285f90be21904323864306ba042c2ed82e522b639342ac8203041e383c2a091751ab90b9608582e50d5746646e842e582161a12101c5d1041d042e085837d0296191432086430b42080c17085c90b9a158464f90a91939080e08586a90b65042e10191990216456c6e8410b87b20f7c101919906fa063c0a580030c8a190432182e5060609d4144810b044a1aac691820917b51aae724843f1bb5042e1ae8e371c6a376418e810b087e1aac373836485cb063c8e3820323320b92107c6450c82190c6b58d630b5e357a101c18f041e080c408d19f045a383a107c09b031e190c107919d1c5516ce0c785b31c2a1a3e1138e3e8b67063c6e142e5831e07560ea8e2a831f0b940c785b30d1e455c6eb8e5c8d1f0b945e2818f0006190417f915705c216cc8cc814b0c92191432184bd1b7613e46ee868f0b920b2440882070f5916ce0c7919905ca455c2d98bef1c9a36ee1188e2e97df0f7472a45b385ca16cc7268231178929fe18e8a7e978b063c8ab8de48b670b940c7915707be3974172818f00061904181828907be192427c91990296191432185b30d1e0824375cd671aa2130c691468f8c8a19045f78be909862f6a2ebc43f020d16ce32484f90c8a37ec6ec84ed087e3472172c2e50b6608bc72745b3831e466471782e583c6063e0c782e50006190417f814b0c921914321916909f216cc6fc8e2509da355c6a8880f059217246a985a51c9916ce001864105fe0b8432182351bba090c2e4418f831e0b9472680030c820bfc18582351c25063e17283dd0006190417f830b1caa0b94001864105fe0c2c70982e507b2000c32082ff061608b40c78e57063a1b24001864105fe0c2c0a586e10eda1bac1c683b51c5e46346df418f8c82190c0c7436b8eda1baa172c2e500061914320836b09c90ebe03980a2875701d41d5436b85ca0f7c34242e586d60b941d78e6507ba1a121d7c2e50d0a0f741198e1c85cb0b941b5c1090d090b961728e150d0a052c320864307b2399c18e836b031e1b221b5c6e10eda1bac1c683b5045a37048c68e3085cb1a141ec814b0c92191432384f9045e08cc6fb8e251c1637e48c684ed079e36ec1da8cd2831f14f42eb85c48297052c32286410006063c27242c580ea0eba0c7c2c502960f6c1ef818f1cca45b40018641058a052c1ed85b3031f0b140a583df1bba08c40a583df031e0b146ee809b0c86083c1158e2a831f0b140c791991bda38c20c7c2c502960f7c6ee83d707b6026c2fc85f10ab20b940c7868f1b7a46341b5468f8c92191c03b83b5079e1a3a0c7c643031d1a3e3208643178e2f2c2d78bc485cb0b140a580030c82052434782e51b7a463471882ff061638ba6ded1431b791a3e0a583d723010b9601683b500fa1a3c3b686f305c937861c183ea858b08bc16242e58c8a19041be82e507d5377e1848964858b08dc1624dd7800645a2162c14b058a450c71c4dc3845208cc7074c138c82190c8d042c58c8a190400181ab87be13920a5c1ab058a39ac0a581ab22da000c3208dc305fd0b160a581ab046e39ea0d5c14b03560b141188ddc8b67399417f830b1ca90b1611781ab8c86052c0018641058a37740d591991bae38c418182ff04ea0a241828dd91bf602cc21f86a502922f8c2d98be68357304c0d5864300ea083a6eece4d1cd9304e0a58e3906d708d470542c582960dac8cc8e390caa190432382c503ce176c6098e2a86d7052c32181ab00ea0dac1078655029617c432186450356437c2fc85590c82375c7058541058a302a1b5c0750c860daa0d5c491029639dc0d58ddc9827174460941ab80e606aa6eec2311c6906ae0d582351c3d052e0a591928d930c741e9c37d06cd052e0a5809b07a639ac3648e370006190417f814b044a39246e1c30b1cb91b260d58e091c490f4e0a5809b1bba47020a5c14b23250b26879830b2265052e0a582c9092219241ee83d91ce6381c6ef8dc3087e130427c8bdc859308bc24886450c8637dc6fe807507b2006c1d7414b8292052c1e982c91bc2000c3208e051cd60c0c17f8275060a1a9470042c985920f648c942c9859212441e9814b0292000c3208ddf1cce0c0c17f8275060a1a946ff42c98922191432182c91c06006400a801b013e084c36443d387a63814735919b1cb938268a1822d1c6d38161648e3700e637760d582331c490f4e02c8e0307a63774001864105fe466c24886431c0e01d41ec80a30b9209148ac43d3892201647018e050c8e190c2488e0700ea19141ec83ab0c920ebc19083d300b2000c051808302920df410489789c0b016400186490c8a191c3218e0700ea) (ReplayFast.packedGroup 6 0x44160e38272a1e7168425e8656a19f0d2429d50c58c1a194285ac50d0b11412e256839d093d1c963928636a05b1d9c31b502784860c52807c75f0c6d39ee30486a89cef03bc2174e738a22143c0144e6d87fe127a735c0f104e1399e072842a9ccb071c1354e6185760c5272ec13b02ed395e15782729cab1d843a04dc59b8a1c54727c7610c6d15f6281857c892f0fdc24b4e49897643bc0518e4580de05e271fc4ad0949080e10185449c7b01340444e3987560b1419090c49c6f45f437042e585ca019271ac5130b1138ce25a817c9c6300cc1bc836705ca018a715ce2b209e0e148254e2b86f20dfc8264e29808202226f3c07b1bce0652712c0c502ad388e13c81049bb316546ec4e1f82ae056c063849e8d1f0614089451b8a361a3a70ec30b1abd386625b8e158c161942707c4b90ca1382e19583290c090a0614090509c131d341a94df783fa3ba22ddc5bb0ccd36e66fb8db92059381e129826a9c0b00b41c183b71c07018c6ea807c9c03165c2c74dff8b82199a6fec5b70b1937de1168df69bf7062417d4df98b3619426fbd0171b7307ec6dc4df58312432a6f9c0f701fe02ec1354df18b961724289858e9bdf13bc1f54ded86320d926f5c0b7023137a60ca807d1bcf45f435d4de58e9a0d5a6f1c02d02ca1a926e1c3df1b850a3614682870c0937761ed82c89bb70f6c1b84dd98a1a163a6ebc69b0d21374e0c28dd1816e044a6e6d18b0329372e18f8dc987b6435a6e1c6650b9537061db807c9b7f12dc2154dbd86ae16748644db99b72403c11690269b7713bc0ca4db9844a089c8054db7863e435a6d9c02706a936be30386509b5b103c06a4da98092021a6d2c185022d368e25b86509b3f06a40e64d9ba31201926ccc04500d9357e33282fe9abb0c641b34d23830a304e05b8110981f1bc41f547738b2e1942180c66506011dbe01180c104da07323b6c53706ad1dae38585e68ec71c44249475b81661a4434991610d7e04140c98275060a0bea3acd18900c11d5e29b8755863e0d5a3a6c325064618123a2c061229e371a3a1c0fb052f12e40bc428f851e17dc14b473d808601b234cc0b10d311ce63b187548e5f1d8c39c47098ec61c22368c7630da11ca63b1872e8ddf1dbc37740098eb6002234dc75b0d3519c63b586708dd31dac37447278e521c9a38cc7290e311c2e394870a8e071ca4381473b8e9a1d0a39ac74d0e751cc63a687308ceb1dcc33a47218ee61cf238fc7730e691b5e36b87208e1f1b5c38746f98dae1be236ec6d70db91b1638f86c48e1b1d1438646bf8e8a1afa339c76d0ce51b663b686d88d871db436145e78eb2179a3a8c7570bcd19d63a885e6801319d400446738ce60022338c67100112fbe25c91048cfb190433e43a780ea0e9a047c06f011d022e037808a84df183413742718c1a09c21d4c07507510eb603a83ac8b17190c2c541dd80b60772105c07304152f6e03990b48cdf1904337466d8c8219b2334c6410cd1199e32086668cd71904335442b8c1610aa250c6450941163e321858e8947191425144a58c8a129224fc645093d044602c81108233016408c408980de0222043c06f010d0236037808c82270164089453b8c1214ea218c60b086110b6305842c8853182c214442f8c1610ba2c6c6430b19164632185908b13190c2c4426d8c1a09b2139c60d04e509ae306826a8c7f181c31f415980e205620abc07102ad0576038815c894f1914253436f80ba0dba1b8c05d06e104ce09991ae978b0c9c8674ae5800636e253dc0031b6d29560018db29267000c6d448118006368a3a9c0031b3d1b9e0018d9a8d63000c6cc46af800636ba355c6bd03251aa62ce86508d4b45dc030469d8162058c0a6468f8a3200a2342c0b7022b016408a46498252058c8bb917e822f016408b43738082015c89542c980ba0dca144c63d09150a0680b82791f1d07e62618a5483ab07f40c7914303a907963b586ae83ab07e40018da3045a3692085c1e51c9e042c0ea810b1b85079608581ff000636bc1148da883c702bc08e81048217000c08581e303ca36b2109c02506b10816012800f06ad063e0018dac8217000c08581fd000608cc6d1415f800644420a5c3db0ab101b602b806c821707f46d741098e8a1a72001c1090006084c352915a8007042410980030c820c0c1448281233219140c780710006057c056913f02c20424320830304ea0bfc182810b03e6017c4998ae502960824102884a831f0424001864105fe042c0f98643031e37a41128209040a37ac32485c90f4a0b22324cde31ba619241ef83dd1bea13e48e28df08427042400186450bfa17c4320864305fe0c0c18282750d0a01c489c913f02be0a540b08023015a0c2c109881102951a1608480030c820bfc0858de7044e46b46f541098d0a042434781d51c291a3e08486850d1d07568cc81d48d4f17441f646a587b21aa2342c6850d4a46643a946a58212370a342d1930212000c322864301361a140af8023042607568e381d48d0b042c1148dea831f042c607414b9bb21a946fd410983ce1a1408580030c9219140848def00e244fc0af801701721ac40858a7b1bde1914038800302be02e46e6811f232a0f641ef83dd1cce39ac732831d0d550426084818f07ba026c117814a831f0f6404d86a7045e063a353c6e723320f7c04f809b0006))) (q (q (ReplayFast.packedGroup 6 0x1f423bed219204d19f62d78f948813486490187a30812481433e82d10f561df431f87ad0f621eca3bec79900de0074006807108f6120407b87a90efa03340818f088f6315c404d80990c4e18943d885cd06061ee42d782ed20ad1fde03a806f004200346de83ca8f5b026c03a80730be6189c31287ae8eb7033487a467d8f5a402a204c7ad0812402a2bfc62b0cf914b606484128813102416887aa8813486490d857f097a10243ad880f0c4a199c31f852d09091d6e03a8071095e128a204c4bd02c248649148607060a484c901809b0132005403a806f004200740068073003e01c408d8175062205e472480e301ca0c0c257825d0812189433386050c7e152409c82c906a636e43fb87fb087e1d6c79547fb876a0ecc78a47f78ff612fc3fb475b80e610fc773802d0d4a3f441168fcc8aff486c0b09219060a480c04d8099002a01bc010800d00e22094312863f062248b426e8f311f7e199c2968485023605d4724813906a615fc7ef875b1bc63bf46e0c0391b8115fe7bc8de31d4514b6303921300ea01bc00e801f00e212e40bd8651083a109407885d507960974302857f0a5a167a916c06f00e212bc0bc4825a432026440ac3030621203e412880f09862052412c4bf098a2092915c1031f2548a600f856503b9489e03a806f0b3a0f3a90dc2d124351e8e16887a28f5b0b443d6522585da2aca6fec5931bf9488e2f392218e06104290fc7030bcd48762cc8650a42b12ec1e747af8b1e16442c985ca8f5b1e8c3d687a90f5e486a7a2cf491e8a05947874f3b895248523d7c617240a1ebc23286370ebe1bf490e47ad8f464864901922124463cec3d680710efa487c3cc81491ede040c3d5521f80de01c40bd80f1243d488e910806f00e20b4c3cc80e502f5488625c921b85a61e6290cd21924360abc90fc2cf0f414876037807102f205d425780c91e7a1eb290dc7a524330b4415782db0f75485e17690a8a42b01d403884cf0945484e04c86410606042a908c38b09253cf61fb84129e7701d403884ab24213c2679d8f0902ca3cf2880c623220143d61fa8455082540de311810308aa033422390f508253e16103838b1f0a40da805c2d10f6d3e167c2827920151d0e037801d001a01c43a18174a4230ffc252520f8c9e05e2906c5490c09482e39885229bfb01d40398dfca413140c29247698c2e1da233bc6770eed06be0d7827c8ed309f431b81af835e1da2903c1ef062948160378071096a05e2901c01d01320462900c04d011547fe2ee85e1088947f60d881b30c0947ee0cf8670a3f30ac48fbc0e704e547d60249118a3e706040ab51f18c3219628f7c38320b947b61c18f5ca3d70f741b851e9834a082a536c2d714d91dc63b8875ca3cf140c85951e598520b5c51c51e38a5647868588634a3bf140c2944a4f98720b5c52751dd9caa15ea8edc5d30cf21d9254aca9505aa2cc28ecc5910b2e0e9a8ebc02d076a01f28eac49107193e7e1c383831f3d474e02780fa8aaf155c0ee51d18d6a1a4c03e51cf8eb21a426eacdd500f536b601e8daca39b031489151cb8ce61a0a8e4c17f017e04628b5c3d522d5471e31482a10c7d46be38c877b0e2e1cec2d285790bba195a88cc0a701152ace10385a520792a1e1769118857318943148a870bee0ae455982cd059e0b444e282d1059e0b4c15f91c9120d2ace3128ab305b6472c8d78a0e956718943148a87238e47342fb82b9156646bc55351cd857e12040a08311030a0c0a8e5c5f7150e0ae416d82dd238646fc48551afa38e0afc54386290c4a46bc16e82db121647261888303012a06040c2817702ea04f425d8041011546be8e382bf150e17dc15c8aa3239246bc49182df138546be18882e123521dd437e8713235d47262fb8a870572471c15f86290c4a270c16f89230622468e8d18176a38f2a1c2fb82b9238e0b5c16a89c2a35f12e425d84af15422a7c8d78aa4a38f17dc54382b915360b6c4fb51af87ea113c20883b3213d0ae615c826ca34346d426186fb214e195a543d1af150e46848e38a9b05ae270a8e3ca8723420b6c16a89f6a38b2acc16d8a0ea3872a9c16d8a02a3430afc18886290c4a0c5418181850c7607f40a14a87a35e0b4c16782d1150e0394483519f896213f2543d1af05a20b3c1698907235e2a1c15f82d1059e0324314862506220b841818189233e27444e689cb234227728e0c74b0cb12a1e16782d3059a03243148625150e24945628ab905da039455b91a1157a46fe240919aa35f17dc8cc91af121b46fc16682d305a224328dfd1bf129e0b5c48551bf85b20b7c4fb51bda30246828dcc5010a4946d61fa844f082546be2fb82b9226e09aa8d6c5450e3f1c7c39551a187ea46828d5c7750a021cb429251798a0245e28d0c44f2352104c37f8776a33f12048cec4b509ed466e25a84fca3330ae48cac0e304d9464e07182b504d9463e2588650a31b12c421440ff8172055a07cc0ff001e03e28c3c5a50cb146061708310a2ef0ffc21451758b2619428b7c2bf0c7d45ae19382c8a2d3148c1adc7290e810d461a8801306b545961df835aa2b301341df832106a5455e300853aa29f190c328513f89560ffc21551398c6215ba89ac6fd0e5a148c2f08410a2670fd437e8410a25b1824328512b87fe10ba888c2b104e543ce25686110a1a0e7424f90f30b11) (ReplayFast.packedGroup 6 0xf8c3f18191013e027402e848b1cea201c84b84dd0f021f14881482982463f92413c6090ca216742cc87fc9013017402c8f75023e3d32401c59b105220b44138503243618e23e5c6110cad1f061ce85888f6b197c02b805d1e02015c02e805b1d9a027411a8233044e3c0c7798e1d1db91d3e0c8848a8cbf0fa40c8837b06ea197c41686390ebe1bf43a7880321ca20223a7c37d06f6015c3a787cb1dd51d3e1f4865f0f6a0aec15a874f05aa1f023dac3e90cbe0dec1ba837d00b6015c7d587b51d9e07ec3f7c2271dbd1ed63da805b00b2015c3e4ce9503f6089c74c47b5832220b431c87670e4e016c02b87c90f6a3b2c3f3c1fb044e3b6a3dac0570fce1ed40fd81f51d16088474347ed8322120a3f3c13b084a123232fc37506fa0dec0c8809f013a015c32f8efb1dca3bf43f384dd03220ffc255842f0fd304ec24547e780ae0dd41be837b09063bea3f0c31d07191f7604e8017216e056232fc01b0016197c2b483568cbf1f741bd87e3013e027430587e1100e1f9426e42ab80b6015c76780591d4218b432f862b0cc63c1c1558ef48fcb12ac32847e3813e027402b86410c8a138457247e18fba108470a47df8fbe39fc0b48ea48fbf05ac0b18e7c8f970dd41be860b00ae063c77284210f9619443eec01b0016166c29983548f970df41ba80571dca109402c8e9b1d1a11341f48191105a18e43b387271d1e3eac3e4c11d09e11e7639384f0858301f46eb80d48323015c0c8863d05821e7423f87c906fa0dd477284250f7a3eac2b0878a8f9311fc31e924d0f951e7602e80570036002c3ce8ee7221e3a8a3cec0570036002c1be83750f911dfe7518ee68e9f1f741f487de8583064431d863d05821dfc3f3847f0fc61f943f687330e9e1f9c00d800b0aca15b42b587ef06ae0f9c3f487e085830b04925879c9053166c2cb88288fdb016402b8703236a032409e47eb8a02148a3f4c7e9013e027402d80570fd646e40db82010472174c2d085a90b461fcc3f6866721ce13727bdc27303e20c3a747c05700b204f23e5c56d1f561dfa3e4d10f1dc91f1e25690c48f8b1e147d583e30b361e023e1c05d0f860df41c18f648f87017402b8e9106ea3a3a3dec05900ae495a3cec7bd059e1f3a160c7c700060644160863d0c0e027c04e80590fce1f143f281030ad61fa47c984dd07fe12ac328879d0f861f841f3856d0fdd1f0e3de80590f863dec0dd87a68f3b000c328879d01e21f223cec7e700b21e740c68f708f93016400d800b003210bc1aa85970f9e1e9c10887ed040e3e023e3c7c70f8a3dfc3f247c7832218f402e80570f8e0fa49288f7f0f9615843e483611dcd3dfe0818f7ea4a315b44044f7f832218f402c80571d351f1e3e3880500b2015c0818e9a9d470df41c190589c6f38dc03e47db8036002c29983568583494c0c842ab84f21f220c8c2c11d461f6c403925f057a0aac0c8480780ba015c782837d2125064604e805900ae15942b68fab1efe425c7508eb90322040c13c8ef506023c1c403509780ba01641be8fa302463fa27d5c78507d21e3a3edc2c11d4601643bf925d057a0aac3ed87c51eee040c3f242c19d460b049304ea3a12e0b0492f863f013e189c312856d0b9649447518fab070e1fbc3f585a90fe549463f2837b24a1492e31482a1249538c618c8e309f9f017402d805706f60e1c7664f0780ba015c78385411dfd3dfe02d805900ae3b3c7bf81231f9d425e84b9263100a11c43f2526388b6117c3f350978f0a1dfc22b8782a12b1b6419e4ea380ba016402b8f051d4610dc7804fab80ba016484b9095086e3eaa92fc09f013a497a92ec09f013a016492e9261024e497c7c95261813e0274837925f8c7e1894271525d813e027402b863f0c4a138c776525b9dd6049474d52579e92495c746805900ae496608e8e9aa4af01647a480571d613d267a4812302523cfa7a4cf49023e3dc292ac1231fbd494e08d8484a4a3017483347c3801600642ce81cc83231f1c0c887c28fb71f9c3bf81910fb5368e2cd8da2a49f12bc328524d80ba016402b8f8d1dce048c7ec478b8f161dfc1b08782a2af455c135524b80b601641298294a21f15ac1ab476b8c3e1dac88752498d0e1b941be8365000a018a923c5ff0c0606d2922c0c5017605da921c17f026e044a920c31906ee0d9291fc99d08b226a291ec0fb01ea12e42144d9b87d6366c37a523b8db61bb291cc3dd059148de04b86650b9948d619083a6a46718b433452318936448a917c32f0c0948b60bc8e33245302e4891458387b2160c19783a88e2f1cec38b498f85ea2346151831090e321c4468883f019e263a468c0cb01a22342438c871125e0334570521b8ebe1cb429152198b72484e3158666a35f10041aa51698c520aac31f513d8672402e28185229ef312d427c4f2b853e443278ac62d05ea19aa784c3370a4536f62608dbd0bc2177c2bc913d0cad378e32086430b8a39326dec4c1235e1eca6dcc3392269203e32787fb82f205dc3ebc04901151f4e1ce83d08fa3140c8b485788f73095c06f82708f67130424947b18b4614142bc4213801e084a3d6c47d227d1eae026808e8f53032413947a3861e1e6e11c85d28f333b1c809837920291d2639487488efb11fc31f4409866610b200ac4090efa1e9416f879b0fae48143e9809b0132005403883e71c92)) (q (ReplayFast.packedGroup 6 0x12f427d837b06fa0fea293c003097a197c293882d15ca13d41fd4ae586f620b602e8057097a016477f8e9f09d210d427a88048a4f0df41c3805d1b9e149a3fec05d0ffa0df41c38f688ffb017402b882d1d21197e001805d00b2015c0fd87fd00ba016402b865f20ca3e3421a812702861e0a32fc05900ae0dfc7c8843f0286197c3c1480380ba200c1be838720c90fee02c80571d723a84276843f10090aae02e805900ae3ad477f84ef1d3e10d440240039c2a0df41fd82ab000638541c3805d07062b948464745805a1d1270ac00305560fec02e80571c2a3bfc1c08ae51df1385602b837b06ea3bec572cae509f9375e3b8912095cb006c0058427105312cc1a9480380ba015c773837b1dd51ff67738e9b1dd63ac40a18dd68fcf16f4334474f8036002c305860906ad000e00183fb00ae006c005874f0fce2b94776837502761ff477e47e787f60aac001874f00ae13cc1ba87e7027611f40c78dab1c2a3b923f3c0570036002c40187e7031e1ff4772480380b6015c00d800b10221ff476547e7900620a402b87e6905310943ed4803844e07ec02b89331b4e19423f6c63d027612223c3c58704211d3e001841f80ae017402d8ecd1dce089c0fd8edc80070e0c00182ab07f6200c02e801b00161fb4279841f027611f475183570fb644b220fc3fb0006017400d800b083e1ff4751441f87f60aac40187ed105213cc20f8003089a1d3c305847b0f0619443c9861506fa18cc3af875d0e5a1c148ff85231cf61e1a3a7c00300ba005c00580fb01ee183413481610ca21f6c1be874f200939ee2ce85990f020f943c748298006017400d800b10362004413c37d1fb1206e1be8fe48fdb000c00d800b0fda3f9c40d87fd884a0d5c3fe8352903704ec7ef4801884a0d5c1a9813b0ffb16743fe47ed883e017400b800b06fa423c8338425027603ec07b826902c21d3c80347e38036002c1ab8e7b06a51d3e6e68298883f000c00d80170016046c20f842506ae0d4c07b86090d63167485b441f80ba01641be882885570aac0c883fb0e9e1ac41be8057083e1efe1ba8ee4883f0aac0c887e907f50aae358837d0fda1ac44018191103e1f8c1fd809f013a016402b87bf1e0a3a84400841f1d12206440284e3087a110c1558633102f182c02e805b0ebe1cb441385590c0a16e42de8249103a206c01583e50a061fe41a488169d130d84402480180ae3a2a3f6c6b11006064440f8057100211a474487ed1d170dd477d47ed9006064440f880108d20ccc3f64e899006064440f880108d21ac41bc88010fdb3a2c31c46b19006064440f805d00ae3a24358880108d21fb473fce8f1dfd1ac673f83fb1d12200c358878500ba01641c1882990523e7273fc3fb1cfe064402e80570fd23b9a73fc05d1cfd3a3e1c1908c9d13200c1fd805d1d12109473fc5270f7e39fa744c191103e017440084690906149c73fd06503f6373e113904e8f7f200c0c8881f07f611d43c286b181ca03ac3cf82dd0f7d149e02e805b1f9e40921fdc8030036002c3e1852707f61fe41aa83e50d610fee2938e7f00ba015c74880591e82200c1fd878502463d321fdc8031cfe017402b8e911ebe0e1c7b4863d0a4e207c1c187c300b63d5c08d8dcf069220141fd88169b9f017402b8e91070e3da431e84828d6315a440e45279cfe017402b8e91070e3da41c187c31b9e3dac02c8f410d6213cc7a681231d123a1c02b805d1d2201647a08f691e9a048c7af863d00b63d5c3c9852709113a2e3af86fd0831149e1a487830f0e0fee30a86330ebe1d74396870523fe111429383fb07fa00c40cf91cb05313a2602e80571d220e1c7b487c30036002c1a9835508fa1e041f285690f1d39fe1be8e7e9d0f11f470a4e7f80ae3a3473ec05700b63a2411381fb1d15388e33a875c9baf049421b8782905b0dec7494827866613fc2978523102d200e27381088ffb005c00580fb01ee1f1630690b68f6b0ad407e476d9f16048c7eb465f9f22048c7ee43018036002c3b641098322017402b865f02123b9c1c38ea320ca0c047af874f884a120a180c10900ae0164064813d0cbe015c02e81091dce0e1c3a790648213197c02e80590212375c7d2410983220fa41f1865f0f6a20b43e287fd0906046c1c183870fc6027c04e805d02121f0c7b58f4d0842137424788030602001c00080b31e8e12747b3838d0eb21bb2180c05d1e9a0c0414c81f51ea50c0602d805d1eae0274340868722ba1afc711810503263d8c13a8305060208d47b648038c1601740b08e7d1e2205947a3849d104e0d2440183ce9cfb024c00580891c3b0f1c328410983220fa41f1865f0f6a20b43e287fd0906102c08d8383013a024c02e8017001600bc0578dd71fd6423c20d842105823cdc084816102c602247e183bf093e0562084c02f01aa0424343917e858305ac1604dd78f6a06441f483e30cbe20b43fe84830c160e0c1c387e3013e027426e83ff095610bc41383491bad209e00d800b104e0d52403c8071f5e05a478e480782d6058c78c47fd87060e1c3f1809f013a017473a8807211a13743fe913f095a38563ed8650905b027c04e87b5070e1f1409d880709ba0fa41f1865f00ba0e0c84687fd095a39d43f18191105a375e4018650905b027c04e84dd095a1f8c41347fd8036002c3fe856906a91f163da83870cbe) (q (ReplayFast.packedGroup 6 0x5123eec3d90b0e171a3edc3df0312199427047c9809e03f23dec9a705a62f9a3cfc45307ea11223cac4b108551e4e30f86150c3636423c7c78b196a168c65d478b8b52169465843bb805a0eea3a4c7490ba5031e06392308f0b015c05290ca8f0702947144781808602dc09880f68e9f0ffc25046c3830603fa33fc6050e9a197e28b80288037184400d45b986360ecc1c644218a9e48e21ddcdd500c10d7e05f91908603165c28c839b0b110a2628091b90b5246b20e8c45508b6118467f405b808e01b202cc6130a02486c31a403b9c4618d200cc4bb02f9005e0b586c28007016402b800303a2016c40d87c8800700641be8002801712dc21740038006002c00b811d0511005e00b87bd00320c0401d848a8603005c3de81d1060218f43c94301802e002c3de844d0032000c064805d00b618c43c1878b091210fc22184b1085e18cc2fa85ff0eca1d742ac8679214e168432b87950b721e3c2e98227100106462ce8609021312cc86c409387ee104201dc7e30321006e33f86568017005c00c80030036002c049811d00760d543c0878b07ca156c3c7403b8006024c08e8e150762027401d409f82da065204ec035077500ee3de81d10c7a005c01d8349091100ee0018093023a005c3de81d11c2a1e1400c837d015e006c00583570816200c1af81f5013e00ec084809d23f61a5c0b680d4813b016c02b809c82131fa43a7805b00ae089c4088e1d1d01027e02d80571d7607ec1138ebc812700641be81d100ae016c4028eac802f1ef400180af03a2006402d80570036002c40d880d0e9e0424572801700ee00d4049864f0fd21084748835306021f741d884bb0fbe1e7c03e8ead1d6e3aac346831d23f5024e00c87bd03a2206c084880d002e01dc02b81fb012611f43fc8e8b1d31024e00d800b06a61f6c1e740178032000c0e887bd10362034572805b00ae024c7568e811c2a005c04ec1fb1d89005e02b805b1d5a046c0578017013a041c8b082290d7a3b240ca816102c647cc753409d9012015c02d874f013e027421f8ed1045208ac7648ed30cca3a1c2714093901a1ef4049847d03a21f6c3f48ae50cbd024e0e8881b00ae024c402c22710591fe600d800b07620f8c1f28e8306a9024e00c87bd101a006c0058e15100a0d8421f8443087a20640c8848301260ec41f283550ab62072049c1d10f7a206c406844d1c2a106c40c8ae50126064440f863300ae08cc11382351bae3b84411854d102d024e00181d11c2a046c0b681950d82024c37c87f58b9e0fba084c80d0f7a006c0058dcf06a60d5423e80191d4a1fe43fa843f02113a961f183e51d07201440e83610ab620626e7cdcf1036015c7418e999d5e015c02d82271d593a0e40683bf0762206c02d80571d163a041138e829d1f12740ac4e8b8236000c01a8e1507752b9604e91970215203600c881b1002015c6e7822715c9200602d80571001024e04982bb048d1ef600c837d00061ef400c8121086e032402c805710191ef63de80570006032402c813f1d7200641ba8e151df61e143f484fc9b9f07ec0e847bd80ae000c08e8eb883a3000c06487bd03a1200e23e878283a3206c02b80190006016474d80af1d623854401916103c6041c1af805700b23a6c057805b1d8e089c0e88ed9001200ec0f88ebe9007015c02d8ec7002e1af40ca823302c2058c4018ee290370df400c48098036002c1e28e8e900f41cc836857520611fb62b584828d87088c03d401980ba1fb47ec801903f63f4a20fc40b06a50066001805d0fda107c04e8017003205843618157100d1b0e001841f0fda00640b08dce8033017402c8f75015e0324404917f0d061b0c8a5802f01aa102c02d805d1f9a006c00580190706206c18083571f92147c0cf81bd042a082c7e847ed9d16107c0018129005e1fb470ac4e71c293a2e00b8161013a000c0ab8e8a9d23006c00584ad1d1f10841a94e8b82c6017402d8fb31f7607ec1138fb49d131114385902c8f3f38543cf4e7d846a08b481f4e7b8eb21af270ac4ed0211373e049800b010d20a60b5807c901b04fc3c147e98036002c25888288f8712cc6fc43bb82d637a2160c03505810aae2ff842e80071fa41dd805d00ae20341dd80028513017402b8eb306ea3ad2001c7c3055604ec001828895cb0dd476d482d83f63aba001c7e90776017402b8003101b1efc7734803a3e63aa2001c2ab000612f41dd84f9002e002c25884b50f8604ec07b480186ea3b2a3fec1230fdb373403047e987061fa203fc22300fd1fa61be83bb0556000c02e90591eca1fa402e90590c7a3d9409d84bd0912108c27c47e98c7a1fa23f1c43f0f050eee1dd82ab0fc610943f647e38fc60df473e83ba8fc70eec3f1805b00ba3d5c11381fb1eb11f8e02e805714aa0eec155801b001620023dac5a90a8519ee33d863887770aac02e805707761094746837d1ebd0eee1dd8057031e1f8a32fc74f0ca10eee02b818f0e9e0aac001805d0036002c327842106a612cc25683bb0fba197c1be90631f76124440684ed1fb1197e02b818f0c9e006c005842106a61d3c25687dd077612cc7748ea9092220342768eb08a4f149c773838520b1149e1bf83771dc90fee1bc905c8557149c00184bd00ba006c00b800b10061ff427d83fb05560e1c7f48383212e13b48468785084e0d4c25d87b487f7) (ReplayFast.packedGroup 6 0x393e8d48e4f0eed371622c8dc4a52b06fc0e28028a52712f41c48492a5230aec813528f91aa0faa10dc1c504e1085e10b87470e5a1cfc904821b24ed1ca6394927693d30b6c4f450b18c6642c4904527f8e5a1bf4904927f0825413e311904ea51b167c328528b85ae216a944c61d0c4634d2827c103209d4a1e311824b0bcd413e8278494a50b3b7c8ef47638ec61caa917c4c51995425e0428018957b425c55e4deb9bd648bc6c05283828e05da8bdd17b24114a0616d8a76a4ff03240db827086b7078414a4221836e09aa10bc5030ba6085c110835b24ed45fe16a917ea4eb0ccc2944ac3a4ea2b0a93ec4c1098634920fcc4c103f149ee072847f085549e626084c311b949de281857aa4eb0b6c510527389ae0e54251527181e205f2827d04f088d49be1eb84dca4db0b5c52b526b87b23d4c16247178e2e15e2934c1030d9a09f2560cf4d158129be16b8a6ea4cf0b5c42b52658676024c76f852a9f9f0cec7e7526382ee05e402480faa16f42dc639845b116549369268c8708aa22e28cbd1970949498662282d714b1371630a8dc4a4bf168425e8f58a4bb0ac48ca525787ae0eaa929c5a5216949461c4833307914936228846b11bd42de22b847111951c561f390b68dff1c5437f8092a497130c7655243889e118c6474c2787ce0f8c613523387ce0f8c63f5231847e174a917c5a31af148b604b84e2a1cb0cd48725221849609f290ec2bb0289486e15d8310a237185c88d8092a3ff0cd404951fb8022009c1a951dd88ca11a423688b89d6f477431a4d019a0211bc6414dcf96ea118c5a44c338b4a42a2582ceb718652ba66e78ad1160a118c5744dcfa3f6373c2378ac8a3f72b3c2348ade9d6f11bc60c4b5396a611a459f4e15a3fe385475b91fa83a347fc70a912d11b2074467951ffa43a486c8ff521d99d633fc22e8c76a437114c2348c86a3ff32a42288d32a3f733cc22b8c80a3e7184430b8613170947b6089828ea3c314440e0853aa3b30f9c1f48ac6a3970f5c1ec8f58a35b14142d1857aa343273416b8ab8a32f0f5c2715191a3222c0c25f8af8a323130c2608aeca2bf457c437846115dd45fe4ec82d7158507b618881ed0625457e239845910d9453642f845b14b944b6239845908de22d2892d12508c211d464351259172117446f417b80e201bc0bd51178c2e185459550078972401c2144b5f8c2a185c5af5115866200a2887c0d5229a0652882c6092439440e2d287ca90530e2c41450f387ce0f8c64d50b787c628da85ad1db2241425e16d82d51431423630d8658a0db130c88b5059888a413e38487149e9b0b547a64f0789823c1a81fc2e9235140de0538086a05b13142608d32a00f10bc072848aa00b05c42174feb85b628727f4c46f19113f9e85886329fcb0b6c488451783b2145c0da467f8c5e19fa7e9c053009e10ba7e8d1e120153f3e7e1900a9f9b0fd47e4c339227a3f0e91087329e6f12ec88a44978676125a77fcf370c652afe77f8abe9f6b0b6c49c4fb38b5e186432b4faf867644d2562cac51f570b5416d8a24958b277416b8ac494bf27d452f810310c13e9606688789e8f3d1c3994f9d8986195a7bfc36108ba18dc3b287350a853dd612586210ce93db628285af1d213dae31782949ecf033c41c4f658486176a7b1d15f13b93d6631286669eaf114c48a4f53865a48ba7a6c2db143d3d1e38184189e830cec8714f378ebe1c4c84f4f2b8c4e156278cc5fb0ca13c4616989268e4b1c942784f078986347a55acf07156939de25b834b1ced393e3088e4e8e531d04394900a9e0f0b541678b908fe3000c3f84f03804a004c07d4eff859a2aaa55ecaa7059a2af255bcab71d330b3c74c4ee58496098a770c4c515dd00ee282861300753b7e38187328fd30f643f44edd8c5615623f4c211004e0b123d8c6130fd21ec23b0c7610eed3b6e232846919493b662f284129da70f642e44ed18ebe18d2766c75f0c713b2e30c85a90cad3b2616e897e9d7b3af46884ec5a3da3a3275ec5a91a113aee2d285af19650afe15f83109bd716942d78d749a1716942d78d0a908f0344067884688cf119c6f54eb788b211bc6394eaf87ee1eca24bc3f7092e43ec2084d2d898a34b2756c2e11bad3aae88983391d4f44d43af4ea5a3de3baa606d11b08311f7e3ef8142958330345604e9985aa2e5255bcaa1059a2ada687c5a31a1d1dc63b886369d230d842a14e8b8b4a006a743c33921c932de86b85588f171e2c65b4e838b4a44a2740c50300551d863b091209cab16a48f8435b86b614924a7c46308ca25f2492c94f124938a655782d31269388e312866a9c2b118c232844f192137ae231844f116924b649682dd059e255a496caa705a624b26eac2cf05ba254a4a7c2d505ba0b3c4a74925924a0b6416689229b9f118c2328ad0924b24941698a9a956b2ad41668a9c9b7b12d49164a878c3a2a1a65ac18702312b962cb90f28edf02dc3b747b58c321ed2416c61b23411e7e30a879e8f0b01bc3c2407f806e01fa414c5a51b791fde25987f68fa712b43e9482387ea40da34cc1290d31207e0169124903b060c747481b806a20a23bec2bf0ef9206605f9242902f0abc882480d8b2a42d2063c183018d20260718f2a900b012c0e6480385c20c4a400c0cf21e91fe617a92328fd3395431b47e3a3b2162a3efc1171bd6))))) (q (q (q (ReplayFast.packedGroup 6 0xdc03e53278dba1a5205fc0bf264d4e5e02180faa72b045c08a80952727003c0364def86f637ba9afc59526bd4e461ce8e3ea71f12a426784a09a0f23ec683847d1ae54e3637e8800a7170b744e45389859e27ea727c4591c9d035e97e802901ae09b214fc29f270f0bd4188538581e244329c1c3d7074d4e06078913ea6ff16a490b537d8c86165c6d747a38b521e8a9bdd27b230d4de6179830ca6ef1cd43bc53759caa49ec2e95373838e4db293dc2e124f54dc61d2849e8f4746e48d5872d05c21d1c3d151aba35639529b7c29b22194db614d8e06a16b16949948313047242d23e3c6450f8d4dae0298f24a6d310dc9205367863a0d929b2c0b1029d06ce8a0820b036616229b1c31906ee103c19e53618b0e17229afc50d0b154d762db858a8e9f12ac3a7535b84c246e233bd01904f2414a2a2c61b0cee46a21fec0af07fa111a0e9c1d30a8949567c992551dd94d661c485889ccf12e473353578b0e0ea28c5c1932316018a9aac4650e494d4e15d81428f3719e43cd53518c0217cc14a534d849219d298fc3f5223949ee11c830ea4e706241815249a3fa0842144c6190511005e01a8016a2ef047498f5109895a49ca867c4b924f51fa62c387e895771674867478583121e123e9c5970fa51a862578aba879b12ac8bb42ad8c520ab49a643cb879a193c1e542ef87060bba0c5c12324920df486a818b000e00043504045808a44228ccd2fd23314d3e58f82d113e14cfe254933ea69b120431f534b80a20d4a9a4c25704d94d1e26a84f8a68b11f43ca534386224d0617b80a2a67f133c27c4edb9db631f42378cfaa67b3d84775811f1f214cee2609106a673025c2e453378142172299ad045044e4062722c0711c890f46037807507a14cce0868294a6630294045530b82ea4bce8e4813ca5e318042f982929b9f14440e081d7036921ee173887a96a72d4c6e752d1869e4bc295fc3ff0806448a8e9c17d02f202e48e9525980a203ea816c25b2245317e81692f31aa9305660a8c5e8f271e4c9684eaf95be024c57d4b3583962cd237fc6ff1d5d3c9e0be817901b63c9a8a6c2cd138540a695f845308d2306a7f9d14d14d13d267a48eb124b23a327f8c347080210ba793c07100513c9603a930a9e3f3c7c8148f27043a3fca78fcf1f042a088c7924f1f9e3e08647f8532f85d20b9c4ef46d392661b4c085532d859a281a55dc15515754cae27184a2a6530b84854532782fe044a992c2cd141d4c8e0bf80bf02214c860c09122a6170c840144f4f9e9e2ec42348bce9e9f11949854f4385b60b3c5014eb985a20b3c4ee4e939d723d3c74981231e854c7e05781069eef11944494eb99d723a840948f769d73047408f8eb8a63b0bb45d5531b865a0e9a98ac2950d1e0a425a9cb5308de4c52272c09509c94c0e9818a82982b30541718b8ea633209c758531782a6128298acb39167e11945a441af8c2206bc885531385a20b5c5d34b35a1764bf49894b2396462cd2989c0db04d94c461738b12a61f00bc031530d863e4bf265accb5027944968969124a61711bc5d55001a092400410a9038a6130a54983c0c30c094c1604a82fea60736541038c14a603082c2c752ff81b600a2530c09314c14bf612a825700514bc61a392f0a5ef096497b52fb947229a42318a50a5f3061c0a152f784b600a297ad2f5116611cc63b52f588da119445c52f181e24bc259acba505da2cd2979c4c31a4d4bc63dc827104aa00a2973c3f51a3949e607882728ec312f43b04d01a5ce49e468052ef81c609ca976c60305214bae2628baca5d30b9c1748b189b9f373c5ac4b05960a11a42328c1ea5cf330468d84631b0549e62348465195542de829904506123f7244fc2e3113d239e93c88e7098a237a233c467216d23b647684bf11c94b9612e8604a5c72e541768b2896470ba41738b22a5c31f6c0c3828ea5bf18a496b52dd896a36ba96dc0bb017a18125b2c61116c94b6625c817ca5af096c14852d5895e127a969c0b902f12aee20384a095732aec2628ab8a5a3184c6a052cf87d243cc63247618ec21f2a966c643259712d432852c7a5964b1c235845111c94b2e67a88db08be320a964d2cb259211ac22888a4a59730c460c845f11454aee95d8453257611b445252c99142115460d52c79926115446152bd880a0ea28b4c44d22d14aee6188461114538e695e92bb08d611546484393a19238e41c990cca58b21ac23a8ac8a58711a423a88caa5834b04229846d10a54b06524846110a133be677846908a63232677cc7d08ba33ba95fcc1908ba30c209fd1c9027d4af667988d908be320295dc8c108a2238a598cb311156040c62252b98a063c22097c379025d3ff68e481769fef0ecc6cd4fef9fde3ff42ba8ff6a56f0c7c1b745798a0615e2876c4c521d94ad68f98632a5670abc813517f82063e42561d17f15854ac694a826aa55f16948ed910aa1db0fe48764e918b463a42956c8d507dd4a1694280928caf186c3ea8656a09f0fd43118103209e111c0a3870702ee14b637e852c96cb186c30e8b64a5570acc18852a9857a0c52953c36b0de5139604b84e4a54b451c8dc52a386760ce463252a18b46085a94fc4b90855215642a8475145d197e28a865ea53b1bec209529b868610ba3eac7d5088d440e3b09102a533169410b52978b42199a3b8c6110ee1) (ReplayFast.packedGroup 6 0x3b0aa36ce0b21ad51ae008802301ed2b8e07680db0cbd234e0288de49083210446980cd01a221ca469c8d301962b8aa34c5a524ed519e2db87f8a8cb0ac413554638c5619aa17dc2fb0cd5518617182ed185516ce2d981bca8bf05e40248176a35b081c8d6426f856a12c4075842b0c061004201826ea8bb02e40ac545b80920222a2cc3e31aad515e705836e9797360c23f88f4931326245e582d317792f2ea2b84b705a62f2aa2bc3e309620b7c535498992fe12dc4c484b107c626c2967c5590b42006a879d2e91655335696790f319a9515662f8d82a8a713448b247c18b2e1f027f3cfe70a555146013820aa3a300e40b291d1029d513e15a92ee8f3b186c7ce8657105a1dec08e879c8aff136c0c4857ea2eb16dc334434b8c8645d2187c34b0015077e129936d0536077c187544d859a3072a25c025002603d2a24d449019a033c49a5449932a032c5734bfb97f62c1a577caef17b94cf625f8d489a4334842618d4ea4df354c93e8d6a9d37060c937412b8306448a090d33d02423cfc0958e9a8243049c0908e8ca057081c1b0902aa88f144c286856ea88b079c1874e4d8c863c5c7264c15a4b63052a21c33327d951061aa943f809a05f2a1ec69b01a950ee5f8943985a2298a577c2cf15dd06be1768251020611840d7543788a63d02a19c5f70bea50caa1ac2d1154d3ff67fe813ca86703c413881b727820ccc2954bfb859e2feaa18c18909c53c4e1ce8e00913f3dbc0b28f1290f721ec44f82e905da223aa17c18102e950b62e285cb07b2163a787c5971c693c361df92009e173c2c787822703f63c32265c4ed09951b16019838300c91a262a791ea837b0df4032419f833e00c403281bd0d8a1a226aec3751ab950ae286853a86db153c1b684210b8e15bc19585950a7550a618f8420a8270c240cc4f0ba8263c2aa13c66509c950960968062a847004c036542181420dc2a0fc3751bd95076258842e86d310fc1b4541b830a0462a0cc31b071d4c1e0609306a82f015c05480a2a82b153c8b542c587ae0b12a09c1e91e1d48362a6920ca5eb10ac73380fea3bb166c4074efb86ea0df477d4f45a5ea477423a846f119d3166135910d009e03da511ca23059a283254dd15305a20b5c54d416982d23d12605cc5918160b8c5c25411970231541718c04a81f503c59682ed1739503e17482e716354cbe62c82e905ce2c727b8cf7113c227dc1768a249ee34cbc4fa82e3141d227e43d889f115d21ee43d888c982b3f7475881271ee12c8e5918c14a81b0b344fe5317908e236a988d311262e244c0678906a62f032c06689caa623214441980d1109145962579316a2a70b5416d82cf13ed435625d83c89f4b13bc1bd83f081fb012407e4dc7809a182430591649323014407e493987660fb235ad0d50d6a1afc8a948d591aa0fb2465c04d119524c60038364908321044c880cf126121ee43d887c908f211c7d28938988f0ba49884bd996b62f641718c3c93272f9c5b382e3188d1a4e16b82d9121d09be94a826e829b02cc348868d0d2645840f286bf1b8e264c0a6540b8902136aa04c0f1097205eaa03c3f508a6104a3ddc59d0f75501614e910c852f01bc03882968f7712dc1a483d08f4b12d486c47a18f4a1e8416887ba8f4b0b3c16d87a4a8074b0416b92ba8e2f0e2c38b8492a657026c04c807500e24caaa00c02121ad4236853908c9fab3f540918f889eb7047c7ad52698c4649a29ffc099002a0bea9fec091001a01b29fdc4a909494fe609c806ca7ef04e407b42ff81320bfa3d7c09b00ea01cc3d753f582ca06529f9c42506ad4fc68b583cea7df009c012825ca4eb0fcc2f0927527810aae25b834905562aea4b4c61527d9259e4b4896b1caa259a9f6cfe720154fae1ca84cd093d4fa603980751bb14f9e0538088a7cb133427c53e38676402a9f0c3970b114f7e2ac856ea7bb0df473a51f185c247c29edc46908da219a8a3d1470a454e6e9cd8144a7b307f418a4e4b846a089c7254e37a6ce0ed471b53d783ba08029b1c6070c163852465c6090c161d52436c86d107a034446548ed807a4d8a473c8e711da23d28bdd17b230d3ade25b937c9c1f14142d18eb6865b182c70742f985f2044a162c32d09320b129eac24106294f4e305930985220a540c2930902251b0e71f86c3093d4f4689a900e9b6700446d9408f8092023a9e7c4b7069210a29e6c5bd1eb119fe97b867ea797289450e8e5514414f2627681968fcb182c32287e4a78f13043e547d58c361f5432d53c587ea186c8d484c3089e1f52998c47d0861443e057910ea4770c6c1c7923b067d010602093308ec70fdc281833b0a460e2c3b153c3a27a11a47f350f7a1c60fd487b521187f248429dec22524ed3c5e1ef85c882d34ef40b48f16817b02e405e84a0a78312e421753bf853a381a2dac5b51c694ef60b58f16a5db17d49764c5998b22e7c1768b2ea77717142e383df0cd54ee69a0866a9f5b12dc21845e58bca112278bcf1b02c63c5a0b4c1691f594ede0188062a4b7496c09681231f21463e305918e9cf700b473d53b587ae127491a53b3896213e29d8c3d724694ebe0fd8312a3fb47f410553ad863a0d9a9d5c02d00c54ea630b861516754e9e007939ea74b27649d1c2cf14154e860c38116a73f00941aa539d804e009412e874ca73707f4730539982ca)) (q (ReplayFast.packedGroup 6 0x2f2e30183e907c6158c5e54cd78bfa33363058da297973334874800b288634da5b6cb6d1a5e32346a284c129292db61ae861507f233245b68d7c92d311341ae89691a8635ec6ca83f9097e186c222870b0ef646a411b8f9c92d32f1486b83db1cda026c226824906ba017457b83f919ae51545e5861b12d2111466d870721d23a046b84cd780ba435c04d83db15ee10842268c9f0c06186c5b28cc125ee0c3c1f18ce8993f09241ae8be5842215da57bc6031a66327c18792fd17ca0b3c57b4b6596ca188c5c7457787f212fc22287070e2600ac84f85730aee4102664c61507f212fc7444c9f99220f8c6674b6d898a3a224b4c3f912d12d766548c8719563294633861107f213144b4d059242119fea56867f21ae2f141ed8e6d06de108423f844d12d2327c64e85631cda52cc64d8e8b193125a633f805d21ae026ca558bc507b639b41b7842108fe11f42268b5d16da34746aa89690b6a3c3c6698d5292d339b43018d5112d2156c7458d5292d335344b48333001652ba5b6c47d08fe2f14210836f21ae026c1ed8e6d00ba52ac33f8b5d089a33242da8b6d00362f1486b83db1cda0174226847d08fe108404d94ab0cfe0dbc5ae8cc90b6a2db411b877096db39b43018cd916da0c3c1f18cd696db359404d92f71a4e08445f68b6d05da42142ba903a99b3026c30183e319ae0c3c97b8d2717da2db4176908a99932f1486b83db1cda1084a598cc907d235a2664cbc521ae0f6c7368603199243a4005833307d2358c69289691ab133267368cd496bb34a46b68d5716ba0fa46b54b5d889a180c2da8d67131210bc19989690ab6356a33fc05d21ae026c5e283db1cda025c1b7842108fe11f42fb8b5d1a3e19bca5994a3089a334c937867f28b2336233fd4a3199252d42b4867ea96b156ca574cc989860f8c66454b38c0217dc2fe86030c1652c68fe8590a953317c6b64cd387d20f946694d1f80ba435c04d94ab08422f143008d1f1e0f082c2c84d1f85c201745e2842106de435c04d809707b62d74736847f08fa113430194ad0dd6349ca54842f1312317c68f855b1d0649ba68fd4a31a3e52bc78384c3066e3322a57cd4d066e334aa54c333069e347a693c0a101364bdc1814d1f8dd619fca548d291a4e347c30893eca95b435c1ed836f0842484aa55c0d901d200a25aece6d08fe11f422685f70c0643a478794a700160c3c19992f70cce1bac33f94a91a522d746938d1f0c3a4fb2a54c4c31ab625a46b6467f9a9a515468e89691aa10436086867ea94f109407480e5010e0f2aa42c5132909262625c89889f3b186c7ce541987665062a48c4b1292152762f5949c9c9b190472653eb82721cf294dc4b725354de625493ea9e2f199478b536187b24d82920c43324814d960b19364a6bb164c9ae513b854a4de23c9c6310f2539b62558e6c8b6b164c2da504f82fe44ea02bc455209d011602b8044a603164c98054a58c2a3dfa65bc627196d4b6623e919ea1db039496c4e398c3643b23b7c00f0edd1e4e3088792919f233c71c54a3990a327c2618c94a9432f141e7549f8b120f740514e9b893a3a6a953c3b309da16e49538de09df712cc27e4ef9809a0c841df83548fdf1fbc7674e7f9cfe0dec77d4e7f9cfe0e041c38ef8a93b17cc30085f928ad526e07780dd0cbd1aae28084530d554f4619d846527a1493e322924e9d4f3a9c31c549985c6524a9aad1cb0b8d151608185448b77135c2dd50c98c820cb2355d0c921c50ff61fa861508ca18dc9aa875f0eba1bf4382940721c6111c1fe803d023a034c34d86aaa92f166c3f2454585da09442a2549588de1dc411b801aa9270944880549188f610aaa47c113055a0462743d0c91d0d523623e8e66a3b7476c31a528387ee3cf424a80c9250547fe23491fea917189c8b7548988c245fa864cedf0a452ab625984f893af275c1688aaca08f0d441ab804d2191363e8198f330432411a6c6cd8d1b1e16bc6c94d8d8b4a16a46c64d919b22365c2d18d949fab3f5477154879fc23e540918eee9c3f387c25154858b7a2f6c2c842f98c5a0a4417c82948d870e74361840701ee014402487d2a58733d423688e4a49b140476593770f6933ae2e58588919f233c22e92c2919f233c230846d18e5233e45984531169119e233924d18ee233c22f8ceaa90712dc214546f884a51ba9f9c05127e5520616789c6a8f34fbc7055269a4d2271c16789f8a53b3f2c7be81231d8d0a861508e06a4d349a450882cd13f149a6a3c82b326da51f413589f9049249a442792ef28fd49a622682b31456278c51483f501920c441709269253951fe169890ea8fb0acca3dc26b0bee18faa3cc0f1121e0b4c4fc477d8c4a1df2a15c04102794c9e17a81de941b0b3c50651678b2a50aa88ad115264e459aa3bc25100554c9e2278a2aa2cf28a488ac46308ae29223f9c039067a4c9c03e47f1998232ac22c8c9284bb06b412e474b8fe2459c3f9866503120c0c15193d48cbb1d2c32e4d5f81de109488a47f18cca357c17085a10fe1357ea3b86070aca51e23f9c1891abd1fc600187f121521fcaa3cc66507be370c1a585cca8ef12bc25a87daa2cf19940c48df500e205e490284af22cd51d609186a4a8e718ac26985c30ccd51c616f82d314194c3602e930c82af055c0ae8183093d51be0288f0306ad3b0e01680370072) (ReplayFast.packedGroup 6 0x2ea4a59c2d1144d52be5d794ad85a228b23f3c62b0fcd529e5d5949585a228a2a3fcd6317655166495856ea8570b3460c4c21859a308286cc64121b2192c85e91fca1b319046d790d90bd616242de856ea8230f7c27153718006341c9b88028a81f249c0dd8974a7bf32cc1f38c6a8a37000c28d5357899e199a958c00325612db6256877296bb2db45ae5317899e13da983cbad08a62eaa97fc5bd24254bee1a19482a52f000c07692fea5074c1c08947a78a2616445ed8f2a8007000c3d34e918a0a3a423e7d11902f91e9e3d382d10f9d48c618c833ca4230ac4188520b8b3a12cc86251db855e0c528d4c4bd2339464625e9296a2570ecc249510788e646043b850e987ea51da865c0f11cd6180c9e0509f81e239ac301842aa10b3ac42768eeca0b31304941503ba07609c202bc4bd00ad410e10387289d0f0ce42808e868f5306dc3d4504188aa438a81dc6030f293f6607893c09f8f12ac8954fbf8b4648c27cdc0b3091e053a7ccc08b02e93e5e396900a9f0703c45fd4f5b8c26168c8ed4f098e02140490546778cee3e42771c43f1fb13b8607893c10c0609b2745c50107ea187c744c339228d3a0628083610a461c7c3da4e4d8c2e476a714c5130b7a3b72707c62b288e16f49098dc90ab1368e3278d5a9b2b135c3a74d9385764f526c8c0eb056244dc8884d8d83c24f7a6b6c2d128fd35ae2e1856e9ac70b445184d5ba3fa163a6acc9511aa70b7c4fc4bc997922ea41f38bb897930f8c1f48bc89aa3281416f89589a9b0b7c4a84d4982ee05f48e4942a97f712e42184afba3222fec57d4d3b859e27f2517ca2f25f534be8ad810a9a53199c1814d27863e025c86b449989320f5c98d4d259fbe3cc40b28fbe8d471a8c36c833e99d31694674467f8c2a19fa68fd0a1085d347632286051a0f101c202802899b70ac41864a7f9f363e5c7c18a7f1f3133662d2908899af17441f847c99c9a042a2bdc7c9132214ea10ac6350ebe1cfc8ed82150af533563098e0e926f0b4c167893699a33d6c7714ccb87b24d5a664c0732195327e0c08e2497f73b845834bed898212fc6494beba5f62dae5b58a2f88d211945174be98a320e942c84be7978a15625f2c64f0b1d2f2ea24884501a221da5e0c2d305be27f241ec2df10792dbe017812900c12db68928ca908b623025b5d11514952da66c68d9096cb0bd414d831096bf180c2008403252a39aa5aed12511c632442388d32969f14047844b4d8c5a133c3354b0380d60802580d46d0ab12bde9e785ff15752bbe22b83f9097e1daa4ccc339244526266238bbc925716f471a4847908e4c5c4cc80cb15d51d5e02987568f9743844c846eba086174482b465b846608bc80445b39fae3f647588fc726320c6401f85b28bdf0b9c3b84577a81e50422b9c5f70bde17f430192488ab738a416782dd12bd0d76060941a82af055c252405d88fa2f1486b83db0ae6095412c8601084206c42c8805d125611fc2ad8bfb089a11f45e290d707b639b42b9825504b2180421081b10b220174495847f0ab62bbc5af835d22161d74382857715f60b3c5f4457787f21314222455b86de2f1486b83db1cda11341ae857721d2156c3e5867f0c661d74853865b16760f8c5a6465b9cda262432d82ed175a0f8c5e0465b8cb64cec32c926f0b4a1baa4c4caf9059e2f9a3e5ccc919a915de5e290d707b639b41b7835d0aee185466486330eba429c3e5898916de130c745856316d526264c48aa505b628024c4d0a712d20b3c581496985da46a23e5c6eb1ace2da45f582ed220d15de33f87cb0aed24ae2fb86668f97180c3e58af1059e2f7a3e5d3ed0666401c383c70715460b4c495470785ba0b3c4aa457793ae0b3c5f1405d978a435c1ed8e6d0c0210842b981b10b220dbc12c8255012e11fc226824906ba1c1c3e5805d197232442bb8b4880bb2f14210836f21ae025c1ed857304aa06c412c86011cda1644383835d089a11fc3e5824900ba25a41f18ccf169e15de311857692d30f8c671405d978a10841b790d7012e0f6c2b98255036209643008e6d0b221c1c226847d08fe1f2ca5383e900ba335c6c9405d8842435c1ed836f04920d7402e89690aee188c5b29219171525a604d8af68f9711fc7368bed059e2c02383c47f08fa35546bd8d3316ea0fe431187070e17157c6b8470788fa11fc65482490c06140c3a887310a463c241998cdb294e002a2b9cbc5084218042fb85fd0c06182ca5885728cff185c3088b668ae752b433f805d21ae026ca5583db08422f1423f847d089a092408d835d12d22db45e5861507f215cc64f8cab16ba1314874844519423a0438345738cfe11f423f805d21ae026ca5594ad023625a45e58615089a2db41ed842104920d745f2867f08fa11fc02e90d7013652aca56811b12d22f2c1fc8615089a2db41b78bc50492180c205835d0ae6262421783330e16341c28191468e1743a42ad8cdd07ca36022b9c3f90c2a131422287070e161c4c015877b0f9615cc84e4bcb889a2db41b78bc50c062f2c69a8c870c22334469590e90ab6332c1f28d3099a34fb419983370016332a5e5d0d70136180c02e8bcb0c2e18445b38c9325ee0c3c1f18cd097970dbc5e2844d0c062f2c2608989192610bc19983e91a92156c9f68d3a97972f2c64983e907c6352466b8cd097972f2c2b18e8b191d))) (q (q (ReplayFast.packedGroup 6 0x5b23e8c7d10c4219bc0b68c1d057a430c22694b3067625dc6478f410e021cc43f58565196525de19d83e712ee1c0439887eb0aca328a60eccad18d20f9c65049779e820f9c643466f82da15f40b694cd0cde51fc0b680570fa2188470a82cf292a307417a87f90b4225dc30a8b65159530769d482d10c661d7c89a833321ce278c51a850328ee0fd451547d1a67e015a337c16d292a19bc3e88c1b98de32f41f38ca88fa319bca3f816d1c2a0b449098a268cdf015c267947f02da0b4c3378f7912f919be267866f089a114c8ce89708cdf133c9098f7912d91886a62816d8c4215b40b6462182da2ecc02b8bb909262eac3108ba90f8e165c33746218fa20cec2549317175a113487187010e621fac310416d80ae05b460d859b0f8e124a60dc057176605b45dd8bab1752306c5d5833b1776133c90c94ba98372ec47a7849786764f442ee85df1f86148a0b6cbbb1766530c0b6849692ef18cc3cdc7650f360c4a0b6c16d092524ae2678aac82db2eac0b683f51759125ea618bb91756015c5d484971e2a133c3e8c3e717611ea67d7900e8f4f11b4909449797660cec5dd94bd1626133c30b80591fa22ed497f8bb680af015c2b68496893312644a84751a52207423a0c60104aa082c9ae473b85a625f239cc2cf15a1015ea5380570d5753345dc42c789764df202bc2c7092e1aac02b871785a2520202bc2c7092e531c35582b306220bdc02b8d6d09761c5a02bc2b30c4a4c9c86182d11ada28b44f1884f090a12ec02b8a2a8d572ecc4fc86ab1a991c96124826a8e2f497407191cd02ed1aae25d937d0cdf19bc5db405780ae3de2337c9f9254218862b28bb48bcf0b3c788449985ba2a7224bd4a7298e0b1ca3f8497093215f61688a3889330b1ca63947f092e0b4451682cf05a20b1c4e38b6507ee0b4424c89e304a2185c51a8d6d0a0651dc33a875f0e5618cc90492c1036e513a24cc60d07ee0b4c32085970f8a042449e89730c2e1194319875f0e2651dc280897712564a4c97f449797762ebc1fb816d09272a7416d89f882db2d94589861702da2edc98382af21621ea488e416d96ca2c4c30b860d0c82165c3e2810912a23d3c5d8911d0c660324066816d0ebe2244392872d222212f40db92ff23722ed2163c2c70ada125a163c497058e31945d48c610926305c2b1862107ee31a46378c6b0a02184c24c8c6d0afa16843fc85e7166d1886128824d166e2d94563457d8e721d0493b8207144d12666378c6b0c2631a428083f728ce2cdca3b875f18c6114c8894493859a2ea2163c497092612642b18d632546358c38c862118fa320463d86130afa1fe459c8251058d15f663e8503071616842bc87410afa1cec38b46218cde32e428183f70676402c310872b0c1e18b433a8251169119be1fb86ab1f9e1884229862d0cde322a355c33b19621aac64647198b2616dc7b2466f8676140430986ab228e094459d4499892650ac24b856309320cec3378c2918461aac60d466f859a124a24ccc210927125c5d98bab175e2eec19d83f7298612645db838b183a2ed490c9307097a024c87d849289332eaca33930722362c4a24bd4b5092e126438c866f29591cee39c84bd04a23c5459c466f89321cec3a8866f092e525438c4763a46631da3a8c49709321c641688a348e77125c24c8d630e332edc5d98bab175e19be19d838b0ec6497c3e84499892e12646328c6f175231b46308c6907ee140c16682cf182e2b1c5b28b370c2e51dc76845e784a200ea24cc49709322eac63a8c7d18f232041668c19059e2b245b28b3904a2185c163c2c70afb0fe463942c78a060e2c3a885e70e761c642be82c7215918861c5833b0c41126624b84991ac60cec3378c9d1932402c3998703286e3212337c4970ade12646b182d1067618ac51a838b0c431d8c8c887d08b7b44641894499976e2ecc5d78bbb07ee4c1c7e744978c82125c2f685f50bfe180c24c8dff0c424f342de94850f4e382c1ed8cb68c4352d424c8621292a1264310849707e619bc19d931b2996532464b844d1f861faa98dd4cb289919be24c8d630c432ecc3108baa8933125c30185ff0bea17b4320856f0b7a1264a4285591c16383a24cc5ff0bea4c6c26f849901423b7433781db1a51484e7d78ecca1b3114c5d64dff8bea4c6c24c8dfe983b0ceca5c4497892e1594a5a94a7092e51fc310833b21b2325c3f582cd0e66307438194c9089a438c64250d9892e532ca3f462186762ebc5da87eb0e661c0c049844d2992530a24bc4970c9e15bc28985bd1256137c76e81e903b6079c90944978c824364a5f86070c4a472c1d3832f0c0a09242b294b5294e52bc1c486211ac60cec1fb94c72992113424b809302921c0437d87310e221fac9ef849312ee328c8b4c4bd1ef118861fb8bb3176a0cec28087eb228e1ccc3108703162645a404954bfa1b215bc28984df0b7a3b740ed81e90c5601d497f83d70cd253046fd54bd97662eec5898bb10c2e4f42909c62b242619a418a8dfaa54731d464e8c9725461aac64250d9a1b252fca5a94af297a51fca5394cb8676532aa66c2d1146d532ea6394c9089a024c38087310fd62ed41688a32a993189487f54c7a986531616882cd1421530e4fc82d71721530600193d5268552fe86c856f297b144c2de8590a9772ed4a5cc6ab175952de6108bb2a96b) (ReplayFast.packedGroup 6 0x262482942e385c617bc59245b39c2a120c17e85b30bde414a3fec0310ff926260fd81e92092089c81045ef85c651845c845b396962d245928b13167a2cec26285ee85c726241718c471695015e2d9856d00ad2b4626e82fa8afb15f45dd473b8e762eea02bcc950e2e2b44a6385b300ae36446fd877c9d2f0b4c49e4ad195a235b46ac8ad180ae16cc56887178e2e124a568c6410962182c3e1867501e22b440bb85f508063d9a137c47d04dd3a561678b129bf7182c32084b901e219442cd848b2159179e17094928933179c24c4da5854a0c426a9d3bb0cd116ce2d98c9585a6354a2d9c5b30efb35b44a8476d8666478a3a1c60323191b766fd90fd0c4a19949dd465f896e182c302926b08360f222a8c5510a924f4a2dec04d223116cea6385bd299216f402b84b90cbe11ec7d084250b6605e436e8e9b07951b7602b85bd097216cc0bc8fa10cbe03741638e23264215947d345b380ae531c2de877d1f4203c4320860b01de189420e8d9f24d203741b985b3236242ec18a83110cca079c36e929d046a521a2d9c0571f4210740b884b90cbe1904a63860b0ca20f0c25285bd0efa0dcc04180f10e8603bc3128d9f24d2109423d82c70762102c7ac8e231e2a45046428da50b860f747a782bd0b661b7616888908b67495436e85b3210a3ba47548491192916ce0918ee30b651b7636e8e97045a3a5236ec76d00663cb436e868b0d893e8632f85bd0c4a190402b84b90c1619440bd801902ee02141e383c3000610bc0118e49818e3922796c33d24620c6c7d0465fa98e16f431290ff00ae531c2de877d0cbe03c43a180ef01ba189425c86410c16194423d841d1e5a05e485d8311217a3a6c332859f23fa146c2c850bd8c4a3d6472485810b3d42eea6382bd0b7942860558c7a9e5b015c32f85bd01de531c88c92a89c1f383c1da83b31e51383e82d83b71e5935ae11290088cbf16f4a6380570972197c1ff840302ee031c9908e228cbf189432084b90c164f040be804d06aa44643a68313062a0bd415993ee8b7b015c25c85bd1c1e03746b5865f0bea0ffc850465fa17a190402b860b298e16f470780ef01e212e46b5817901ca1d0c06e90bb0ca2401c1a183bd005206b472481832246135c86b865f1a3a0c4a32fc6650ade197c76e4e499c9219aa7e7c2f527fe31ea6b5c057298e16f470780dd217603bc037808321f617d42ff8a111ad63f3c889d3af06213f3ea638fcf18f535ae3338d6b190943ee32084b90c161944873c3c7200d42ee32084b90c1619442cb8ef902f24cfc990912321761354a3150bba642448c0508ffd89aa171c3364f67a642448c26a866a9df348140418f7909a613540514e0f8c8212e430586511c1e12e42fa83ff08063ff40bb4e0f89724f041e3817c8b7b015c32084b90c1619442cf85bd07fe10046ff856f290a383a2dec5bd00ae531c32084b90c1619442cf8ef901ca122c07890bb217a3d9a85dc98f298d3be625c90ad091605f485d85f50be64f046d9804d1df24464189820b0cc2164285dc4b902ee42ec1ff84031ff942ee25c817d2782364c90050ad897210ac2188401288142860bc8ffda642031c3354fcf87b619942b781d91db9392673693208b7b531c02b90bd0b792b463208e332782480499f80951c9116f67e786410972182c328859f15a2037407790a10b7a107427e45bd9ef21354902851b0c8247f43028ffd27de473417a85bca143133c9ab85811cd93ff6902851b1ef2134c26a87e3239a19942dec5bd02f13f3e0788ad18c823de426784d51c91219e568886708c22b2a7e1c4b901e2427c5fd879500a646ba7d3cf5926aa39b27b3c4b90c1610ac21480ef273a0d526fec6251eb237f417d4f4f8c8206b40ee4f2783ee3ff2792d32302ed3c469f7946c960317fc3018b009c9312e430586511c924afc0bb4ed186e638ca739c18102ed392625c842f1c6605dc1e3804d273e448a6fec0a10b8d13de25c948d01ca11f427b80c702ed37d63108f669abf0fd44bb4d4d95920b744b74d1fa8d609c268ec2410145341e4be845312e1332616e82df138d000e0018d1e9973000c6644cb780064d0a659c0031a3932c60018d0696bf000c5af4cad800652aa086c0030219328e001949e993b000ca4d4c978006357a137c00304dd197e001865e95c7000c5714c8d80064daa645c0031ce5321600193b898f7000c9a04c798006466206bc00301ad31de0018f2498eb000c7934b3580062cd2639c00325f931b600192d098d7000c97b4c6980064a521d7c003075d30a60018e489843000c6fa4c1d800642ea051c003014500a600180289423000c85049658e7e1cda337c1f10bb517a62f48fa68c430344066886686770cec45845e98c7a3e3a122c69312ca0b7c508416d899e4e3c95e84a280af19bc2b68057048a12b4337859b0c82431438b816c848b05b412294948b770aec2444245848a35b40b6424580ae19bc31082450cea05b470a8d6305a21c5c51c8a27146a28ac5b2833b0a060fd430a89e304a2488a122c003095e16dc2c98dfd069617a42dd9175268209142ed47d19472289ca1b8a2a8ceb133c7bc466f82da52540b68d6d0fa219bc31082c700ae24ac0b682d11ac61c5c51a82b316ca430c4f182511456140c1fa8623090a19d4977872b036e48224bbc5010c3e4a923e8c7d1292a)) (q (ReplayFast.packedGroup 6 0x2c4658882d113c127168a98a9b229a2712885ca1505a22e52883c2d1172543fe02780289a3f095468f4b638c2a185c5b14f2d9e0a3cb20e1c1c3142143f60ec8a109fe312e40788ff1213e10ac2018c1c9a930aec6a450fb94b60b7c4d150d989ca13e285ec1c7289d42ee1a382551461352625c80e51a9120f641e8852a15b0b6c4fa4ba38306138a17dcf6702a6133c17d4a2194420b3416b8a0a944328841688ba28f8f16743e3509ba66e0c0a824c4bd09f540860498afe82af12a40ab4907a0420b4416982cf120d408649189c305ba242a491c2df05b6248a542ca8505b6277a5cec6310925178e15a860d2326038c2fe85e29437286c16b8b9c9f8b0b5c4f64a7194e20b446004a05859e0b6c502413b82760c427d4c33118d53e9e9af8dd90b820e9a7d0d2db01ed012e025804f02f9224616788909e9f100c76c4f39a91a401a796c9d505a22aaa782c2db059e281a76fcedf1dc727641688aae9dbf0b6c9d14ed98392070401445118c6e1d7c37e86cb1db2098a287c50f0a2228c2268c4d109f11d1660a88e70e893a5e0e393be8e8b3ce47828fa90e8a3f12087c2a505e6043c1474e578c62120a727ceeb1ec204a47ee4e39897e35e25cfc2d5157d287650e82d1173d37ee1698b9e9b4b0b6416b89169ac70b6491f4b9d85a22e726acc8091219301660282cd18a9341e44b82d3107d14a676f8528996b4e144864ca5859a0b5c5034c998952194264ac00f0115322625781530ff506ce0d9858c990f0a0c14a4c6194221812623c09524592f9e305864507fe18125dac043085d2ece8998774975f0b5c501428384a60a0c08980b704d928c60798a30975711d46494ba9a7b64b125b6d2c308a6118446d4b3d852a1dbc62c4b138312028a574c207205d2aa678a83df0ff10a6e14d9384950f130c1fe4a3782024f12518c0df005128be151824106191f5626283f905220a5417081010fa928a612d933293a713347bc498985e6044a4b4c2f51b4921fe55482d113a51fc605b82948fa30b6c574477d8b3e43123b1c0b901ed1d463b18c608e9f16849944739823a443a0e7c493039e2eec36a92b30e711b5624991e48bc7095c517449384f61df4169827b1ab10b2e9d08f9084f7531c0e780571752178c13d844d0fe2426c165912d01ca399c85685fb19990b2e5d8887f1b2228a213dc4b90c160d2c3a88b3d0926358c4b4871705da442c3ae90a726760944366861104f62a1c25e875f0daa12e4305834b0fa21d3c0a3822d05951f463088c990a061f44a3b4969a21618443af8ca50a0651dc3e8887f859e2b3a3e8c3f3097203c4a21842e89271d445d98bb10926364444884b90c160d2c5db910b0ebe1cb407887d1175e0ffc217833310fe477a3e8c4c1055e441a3a8c4b90c160d2c02b8bbd195e2d2c65d86170a0618dc3af872d28ee28dc078887f24e9178e5d481cf298e1d440e794c7175228c458985e325222a1c02b89890fa212bc51347d1950e442c3ae90a70ebe289c32287d1145225a45b64a29917206bc64347d18dfa43142cd82d10fa228a22f1c1cf298e2ea458982a905c2178a5d4d4c7039e2c4c51aca3516a611345a44b6d859e2b2a5a9d1690ee12c4e02b8bbd256628de1678ad29463531c0e78a31162528d617082a894630b3c9598a88945f12d471987c3008232d427c4a27a94613042628c8692f350245af476d81c60ad40a045e39762393c5d645b38b361f120e7c1cf0af914ae5af842a839f073c6b68d59039f1c5c2d984b9167a185c0788979144e073c168852b089a1db2295ca3705da16b489441cf8b662cf44bc8a2701e2185c02b8a31089a442c517875f175e1cb41ff943327820ccc3f5852b0a462ed40db84ff0bc609cc0e782af05c5073e885875d0d9a185c894877104f6168425e81cf17ce39b2518c0f109721db684f8bfb036e1db2517c05722161d743828a2f05c636444488e39175928be9758770944f2ecca5b8d91131322ec0d78c8892f3015c64a8bbc90ff06dc72b45b38e2e21fc39d805710fe27e44c485b31ab20b4c168896f12f625d42f782ed0c3a1ea47418a2712f121fe43f857c945b11348cd487f8b66015c51682d11462113451a887f05da2d245178a28946b11348cd8d0094630b445a98a3114520b444f18a3705da18443d482d11d0628d4513c6450c1a2db45134b5380ae28ea516c60d00ae2ecc5d590d91626185c5de8bb90f522ea4a638645216a2db45db45b38b6635b42d98d5893f32ef4169897e93133a5c589452d8a5a1dd243fc44d23362d4a2d9c57d0b66015c4c4875f28fe28b417089f910fe311c236931d1905311e1708c4705da4844448487f967211b4908887e93f32cf44fc82ed192b0b4451d49f997562ee45de8faf175212ec4fc9299176e190c2cb90c4945b015c2d98a2d192a12f46eb8c8308da311a64ac44d233a3852623c44d1186340415880e316752d268d48dd6945b16cc02b89890eba429ca3f875f167a185c62382d1145a28a415786fd1f5e0fdc79e94770192140c1368a35144e17f45a44c4797562ee45de8faf230e2ea45db86431693165c3e24b3d96260b444f14b3b896a05dc8278140931318d48908617169516ce2d982448bdf341c4b745bf8b7e028a2d9c5ef056a015c2d9944f01c60ad425a8177209e07dc09e45ef80ae0b8c17e88cf0912) (q (ReplayFast.packedGroup 6 0x2d145ce89e31f7e15a45a348ab92b615a4599485b889229b454a88ab10b6141454785b129492a5622488ab152929b622488ab0f7a2a4c16a8b2e915724343de86130c661d7c396897901e229bc9e08333269e402c7e28b2c889324342248ab514de2e72224c90d0f7a184c4558449138a18cc3ae87050d9a1d7c396897901e229bc9e083332016229c6298c41020614141b08f7f089617942d085af097a0b843368c54915727144558a6d0a0a24343de86130c661d7c396875d12f203c453793c10666402c9368361294a16842d792670e0a1b3408185e508960b8425e866d180929b6455890d0f7a184c3198abf0ebe1cb44bc80f114de4f04199900b14d922ae48687bd0c2618cc3ae86cd158225e407893c1066623f44558a6f838e2852455c05914dd112630986330eba1c1436688ab1662311462b83610bca112422582e10bc212f47bf85a10caa19b462d48fd9a7a23f4a4c8c068a1f2aec3dd850f05552d865be8b7916f6256c5b04b3d8c064672268c4a909a1178e40485e2892f119424b4a15942a070ea0481c2966b50247f8492385a2248a0adc18102b52c7e25c909e9633015c657435d850e0d7252cc4012535295e20e8c968d8712b4361436d87ba0db24f8c25318b11ad605986b493bf4afc97a4989a28647f24adc61f1d2124ee59a911a91330b5461c88ab271a311242dc2d505b627823dec73313890fee1fd8eea8e672d7c15781af1b22216c317825303b64dcc9df910d10120a7c14881b70192254c4858d5105c2409c90491750e661c0ca0387bd0c2245ea42dc85b16be06bc6c886311276226470a493b90b62d7c00a81af1b2218c470a929122a6324c8ba485b835e2d7c6c882af0c62216c8c980e3289e22642418145028207bc1ae8cda9133038c00a9211096a454c8d1485b835e2d7c6c889de835f06bc129862f16be0abc249c1db052a443405b8989052106be5af81af089a0abc4b1893b233644920d7c493163206ba249cb5f055e2cf431889630912216c44c84930abe256c4f882d117be522458d49f194ae52244f6489991320b4458b889329122f3244cca4913ce5224428485b90b60b4444c8be329122c7a42dc85b13e2522452c4b3d835e2d7c31880f1281212e488f842b091603c440b9409055e33bc9599150835f2d7c15781af0abe2f04317825303b62cf49df4bc1835e277e2af8d5112a6124c485495d80a237ca249c6310a3e313c24949539782254c1688912835f2d7c157863112ba06bc245893b12c71a149a481149277258c16f82d1106a24eca44895492c7258c169884b13fe52244ef496392122454a448832835f2d7c4ae801522a606ba4aec2af0c5e094c0ed910d05220a5406f8988835f242c33f86330ebe1cb40d781b7038e48246a841af96be0abc135824912162d7c15781af05be0b442b1896323ca45d2485cc6d05be0b444ae41af8cfe18cc3ae81af13be0b4c48441af835e0b4c425827f13fd06be4858915106606bc4904c6d94120b4c48d4b5f8c6227dc636844d121a42f440491930c06399c5af8ba098db27dc48688a5217a2024a278a1b162206dc30b90b0989f4f0c2ef8fc89743442c16b940c96bf11a413d49f7921a229458c89f7089a500c50fc29701e22d7c94f488f8a06287a41bc83705a6223a5cacc4f187246d46224b198c5e094c0ed829d221a0a4414a80db0d1d27de4fb855f14352856a048c6c93ef2c64319875d0d9a1d7c588890d27da42c42818333036e432c5d089f705a22e5450f8b9693ef285450b90e913ed2e864868b1927da0ccc85881b72196140c319875d0d9a1d7c58882d7059a28544ff8a1f87ea4d3493f48a5914a287c1688ba0914b0b5c1668a08848b424412284751149424616b82d91066118448a4b198c2a185c88b82cd16312c062fa8b00a09b41342e89090918b0ce419b88c499df2d7c94d910e977f0ce419b8bbe914b11744524bd9a20e284a469cbd925c60ba41668b1684371834469821b1bc9324e67791f91926114c6414cefa16a33ba8fcc45d08d233d28f2ce8324f64aba8f1d2470051477e0e2805104e547160418018a35f180c94d919ca3530f1c719452ba81214aa634ca3118d209ca8cec25514620c3c6394a15942a27f4524949910a146662d287470eea4dec2e945e58206179488040d7856a31cc06b511f855e180c201840125613fae16882db155d34ee5cf89cb05a22a825cfc2db1a752afe5cf8feb157d35466a882d1223d45d68ba895f05a224728bac2d305be282a644c62b0cce0c4418a85c304823f3a13fc6cd02064404119827e8397025464440d781ae008c95841c381e2432c9e081cb0385454625a82af062a0c448878241004a004c2cf808b218a45440bc5169809644628a9c2af181751cca6041438286302ca0d514d856a48443ef818526a544d60e291f89a5b0b744a44ca585ba2512605c145016e050a4d3c2dd134d2d8e9978c0a943b329450e46138c262d8a690c0cf1119130669084c11a59256e44b82d110ad24664ad891905a6281a4adc2df05a2256a899c94705a62c72896c189062103fe64f818101fe09b2295c0f10a552e6e1688b9a9d733ae48e24a85950a0b4416789c0a21f446c0e281bf221d447616b8b6aa23709ac13980ed18e5443e94b8c7304d928969899325144921fe502887e96232c4416b82cd13bd) (ReplayFast.packedGroup 6 0x180c3008579066250e419982090e51129e13682730c0618040db84a706620ccc44c943b1f924a149734899949633e48218bce904f113431285650996223c2b582b10236015c00a8d930622450465b8c2123960c5443a81fd03e2209c7f781990d7a46242d382991ddd223e5b98d751a62329c5fb8cfd0c460944282836107ea1dac8c8820e899745d42b583e900ad11064d989a31f9a265221dc6fd113e34940cc86b90e36132c264844108763cf42048cf890eb4aac4328314904f04e475888271b9621be1c18fd690cf09ac136804f218d11265b4844890cb09cc07f887502d120de775837920c91eb689b82728e8714d4299874304d5077e314825326da0acc0ef82f303c2321a3d4cddb06611e2e4ae82728edb1e2c65d46ef856618fc2fb826d0bea51f415384b1231a037c8628537002a06fc63483430b3d0fee02780f7004a0dbc832856b03ee0d5c1fd46939f2a17447c3435b85664db49b782530c5227c405b835a8af32f745f9895b176111962018e4888631cb439f900b24a215e220bcc0112b62ff21dcc8f912b623da13fc155005103a602b8ad281b31eec1558abb01b203a4645412f825e2c4213dc483203104be09788a484ef1cb437e85230bc2105a137c6170f5109165d084650387219c1668bae827f1824927412f825e09144e281c3089a04fc137827f217a09da137c12f048a27140e1813f04de09dc0978245138a070c09f827b09661134071817723921db2137c27b089a185c075826f1f5909ee226863104f6385413fc0eb06923eb213dd11d089a185c31a875d214e03ac4328fac827f09140e1812f138a113413d813f04fd09de16c82d71eae09da13fc2d905ae1a4c22e891484f7070c122911d04f6070c22689c5166a243213dc1c3089a271430b82450c6a1d7c097827b077204fc13b872d05b210c209fc4b501c638cc09f817684f7447422686170c6a1d7c075827f1ac6140c13d90b284ff113430b827f0dde2c7a218c4530862260a1dcc0eb20760ee4377c1b723cd10c69f1899c84ff185c31a875d214e1eb20e1c90d138a04bc85e8245138a070c30b86350eba1d7c5d08a1b111e09fa0e1c9c5048a04bc0e180eb0dde12c423e84310692185c137c3331fa209bc6d246ef8c2e03ac258847d08620ccc7e893450bf60ee42588431207614e48c743b99b4a11f47e1413f808204fa0e1c12f048a271441b890d01d6185c31a875f0dde502444c81c3166a285425c8e5d06660d1c1a48c1d0ad205540be82cd00ee21bc1dc82d70716280241bc837121917be318898b08ba17ba450cee91dde15d476a486f97922f0a432c3331fa21eb63d68fe91a551eb622e8ca1207e2c62204c5030e5a00ac904822184920882122c245121909ee13d81b7049209c213dc5030e5a00ac80583f3081109be902826e848b04bc43286170c6a1d7c389872d048a04bc3d6886f205209ec6278a1a90df04bc12286170c6a1d7c396871317421eb625a948d01ca11f43d683f302ee2fec0a38333201631248248494848b0914432812e90cf2e6c50c4865a17a2712122c617048a2c14319875d0ebe271450d8ba1111e2e5c1688a16848b30fc122484d967a09b2122c84d183e0914433856910c9219e1a481c31579219662883e5185909161228c4c909b12e4305812f0c6220dc2b4884d0692167478c8f3884f718c413d484d909a309c1f48c2e909b309c60b48379436091630b90b11fa206dc19990cb138904be1229403025d09160978245106e219c097844d143e0b5c16a8848906f219c426812f089a0b6c4328a1f106d219e097844d10ce287c1224867825e11d4230863114560b6c433486b90d6119443748999dc250241a3893a8f7b03bc06e8c8a8d5b4abc1148e828c4334246618b4f18f917965ff87a9178d112e5e5944911ad11262e2907083a72f6416682d713f504be588812f24c2074c4fb8613025e18cc3ae87050892293c225928b0c2618cc3ae87050d9a040ca4c879f176e0d8447e444b93ee2cc462b879f06c230920e9c12f0c721d7c4eb8449113104be588812f089627144fb90a30eca1cd416682d703a609fc510895b140d074e0e98a32889715a42258617173a4f0c50d45478c4237d4493444b88922e8213fc2d7059a27fa13bc2d905ae244a0e9d0a30eca1cd430b81d2825f445c22486330ebe1cb40978b29164a44f4596855f164a2cac88b86330eca1cd44558b2e825f112431891170c661d7c244872d025e2d7c161855f173a09dc54a8c31227a310213bc8a3227a229a097d1170c661d9439a812f03a6310a097c449222e18cc3ae87050eca1cd409788a3115222841fa850500760d842a382770f3d04be22491170c661d743af87bd0c6212243b386ad0e0a1d9439a86fd02062a540fa844b0bca0fd43cf8abf184604bc0648271049209fa097c12f08292afe88b86330ebe14141b094771721179661b8c3b12b63062225c569020618cc3ae87050d9a1d7c396844b0f3e1794611913d18a517961b08b9c8897040c61a8c371832140c1b08f7f0bca112c2d085af05c212f43368c3c8f7b18c424482c3152a228c454886507ea1ef254aca95272a522255ac11723921a1404a8f98952b52243428e4e94db183496549798666216e4bc8fd88f7b14147ba41d38a0a16c40e944498f7a184c31987650cf2112442d8b251686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5242b2856b04a220f420bcd51227a1cac3908413133e24548d689548827033413b42518c4a0acc1ad831105c245042b5856512a619040a4896307ea0ee42098fc916c22c6c5bc825113d9104e1fa81030c463e0420984170eb625641038916882f1c0437d87350d9a524c20b44138a060ce47c591470492086a1dcc3f51f920ee442b88f704a2225a204cbcd05a6262a1fdcbd1040e293214fcb55162e279c4ad825192ca46b20b6c89305a620ea0a4c2b306b6258c0a4816d197e22fc4bd8b47191e31fc3ad80cd0206208c37d8f3f097a13143668c9b095202f495580f705c2013c392910082db05241ad816d04a2268c47080cd0ad634dc13bc3391e8e44f2128c35b02da0acc4b1825104ee25240818565137a171433e89b684ef0d6c0b682510eb61c0439a85650ad60fd47e48d891b0a186c7b6425187ea15ac7e488f8829305240c6c56b00ad05b66788d1911ae0acc4b18b57020615940b3c5c51a163e520a4c14921f60acc1ad83f502ce05b44a4895f0206188c188825105c209f436786fd081243944d98191130905b61fa835b0eb63f2437d86cd056615ac6008b7d0bce0c420b3c3f51136222412886231f9223e42ae819111fe1cdc464414985660d6c4b1899511ae2d5c6788bd502060c4417b80ff1ede052467b84a9099e24ac70f91cb02d9039e15780e702ce0a7c0c68cc1192225f46408ca911821694066882c831b039c0b3829f0622119c2428fdd05c2119c242818d0b4a41c42e483dd20ca0fa41ba88f319fe09dc30d91870eea1bf4820418d920a360c0c689be853f119c242863f28f617dc313826d0b8a0fec3c7907082cf039c23381671afe240c4dd8d471a2e365c3ad872320d9059e23384850c7e51ec2fb862704da17141fd9071022f3aec65f40e78622121423380d721860bdc17a80ff022e3ef47ee8f9104ee039c0b3897c84ef238c699818d1349039e1f488f302062dd206bd0c31206351c5b2896322fe2e2a03cc0d7055a10ec39d921105620c5414f852d055a15e413b85df082611446a589a50b4a219472f80e724164f9c6678f3300f22972209cd1b0826169472f920a8bbf0ac490882ad053e15e429690710b4a51c44df427785c208e43e3827708a234e46a5913d0b4a1d222bcc2ad099514b678b84fa853f0ac418a9211053e0bdc8a68015282e134c27d443b81ae0ab490882e105620c54226843b0af2177c6608c9112fa32042d2861b07ea219429686588bbf035c2bc843b089a0ab490882b1062a1ca42af827688270f94663427785c208e43e38277134a26fc4da83f50b4a186c32c84090ee909de1708865019209dc7e484131a72362c37d85a5211909de2ef83f51a72352c19c827723311f1e6798d1b0b4a186c8e0472985620c542738b690b8a397c7f0856f2416205c08d80e702724f9c3948eee8af30ab490882b1062a15e402b897d177606444328c6f14724504073820700f24f9c791457985620a7c21d844d055a15e40c8947107ca261a39bc505066a488a2bcc56f0af2202c60545798e6e0fd42bc894b12c226d431182510a063a222bccfc90af11cde4cb82d317ad1c2e1038a508af30b4c601443b855a10ea265ca8105a23042156c2b1062a0ab4240947b03de453206bc2b101ae385424184cb0af210ec3858cc1192232a42d284c320e241bc99b94108e17385439b8cff1a660fd47e4870a8e6f0fa421d4579890638541588579195226bc67f8d3317f235fc84c83f506223f2407f8d711f7a1f1c0a48d548af315e41f4857c8af30a7c2418e15056232f44dd8b8b1a8e345c608831107ea188c12880ff1f7a05246b485791b0e1f1c30ec3e319c915e6281899889970ac42418e1508920a7c2658ca919fe35dc5ba8d3317f215e46bf44cb88760fa439d443b93760b4c60840d78562035ca3e90c329161714903843b1bd641c477784410e6e25ca220c38506fe418495b906888770ac406b947d22de17dc13690c32916171421d83e90f1e41c407382b11b2607c40439115041a363a21dc2b128fa522c861843b197e31fc75d924320e110ee158843b0277078409d443b88c6115c678413ba0e208d480c40d78562035c89b936c81af1134158843b01ae04ec2ae84410996250c4c6899b136226a494483f508124662265c2b107d224f44b8896f12a225fc4ba861d07ea140ca3b9198888311044bd413b81ae10ec158860d0b8a04ec4b989ab131a266c4d68deb1362141430f83f506c2397c8cc802b20d218ec1249456827710ec2e280d7089a0ac409d84cb104e41cc1f48971098625fa413c5a31371132e4d184cb098626f206bc56501ad1efe6988d81098a49ba3b5d27d267a49ba06bc43b01ae0afa394cf331cf6066206bc0d70b8a0ac46f5918306e241a4394873785a62ec2394c2b110ea04e41be8eee81af45d415885c5226a005406b9141004e07741f4878f203a08b481944a79d461efa09dc2b124e604ec7bd443b856210ec09a831106ba09b221dc5650876129c4b989ab128626344cd89ad12ae15e628285a30c3e09441fa8361041d129e2b584a6899725244bd89a3136e257c4ca825107ea14143b544a7889a015c1f484408877159415886250ca6113408d84cb111e209c711866701fe16848f585c70136025c8e5856b00ae44d406b8087094e032409c8315263207c421d826b0e6e) (ReplayFast.packedGroup 6 0x1e44854117822e1db207bcc7301ed19f61f183e91191077e89281de8a4f05b466983e9245d035e18280d71215013e02782af27b10ab60e3856e82cf149c0b3404fa3b60abc156804f048609040f8936d1a3e1e2c135827322ce17dc300820b1be6004c3f1882d0ade51f424292ab0cfa3f3c2e082f709a634a2416c565091239fc0e747e3978a10842c847c798e231942628c628cfb082c8c183030b9613443f142ad855e1f1c9b6946504aa1ca4156867c904715949eb42ad8f8e4db4156914c87432f142a78590855b013c89a87c728ca095c12a820b0d260ab42b786010bee180c9b6848307424842349d16718ee37621d0c20b002a0abc321860d0abe302c0e788270606062427c864f1ab62f141ad42ad8f8e444489a8241010e0abca32825504164db400a8c7304ae1804301804f0aca15ac15692ab0d26208c413833106b60e8402b85ca904f0d4463b8e0090470c042c88be906a20e8465b943106b649a425388179e623fec10e9030901747ac2c847c7855e44da3dfc1f10e651dfe84c8ce507c635fa3b5d06506fa3baa3adc37d20291d26a16858a8e872f142a7880c8e6f162c2c680750a351cce15983148e53090c2b193d68e4b3a940e7472380a20d5a249c8bb116622c493288b685630ac42498310809f4acc02747219c2a3a92377cfed1e420874804469381ce460c1b845e98d263b3a13cd0551f2609e480d45e7a3d60cc22efcd13066a338a220d3a9263d013e485860d0bd2013c15781f721ba09cc2fe85f70c02010c7d0404f809e18c42f484890bce1ccc15781c7102e177c6f9801300a20dbc22046238eca19e431144419cfe3054220419f843e067a367c55328d91a4e8118379204917a62f482b127b119f615883148c4708e448c91750b46174a2f4c04f0bce0ac42f48273019209ac2fe8e070cfa0c54908914d241615cc226873303ce4f543498fcf09a613e432791570666188a349c2e10606426c8c184d106e20eac34988a106fa39f480a4693822e44a44fc46238c4618e233ec2b11c0e18c4241865982860c42311c75f0dfa10644a945e9838e013c2f3c6310e6615ba027c305009d177e4b1825310cd15e6129862f05220bcc129862f190d151670590d128d914b644e82d110bd129e51394a317da32aa249c26d06ba04f2220c83905be213a21dc02f005a3c2a08bc78f022d104e1be8f1c81af013c03c82af01ad0ee62cf90370795049e6cc806d01e609ca06bd3d901ae12c40c790c507721d0c775856f06fa049c83243b981ae12c40c790c507720d6c5e284130796167c893855f0bee376c8f5866716d2105e777838320c1104e258806f223e10bc0798409a7aa021a1dcc4250a6644342cf8015042d0d6e253877e842f1094103c3431099035e6c880d703bf077c238845711c5077e479845f1a65063625b911f290610ac1a180df167a4ac20a4c38706f63b9a06bc0d7055e36442458449024e41941be8eeb03d604ee0fe9334824f396c5e2854f0aa641ac8388575205e01cc306911f2491035e15780d681ff167470c40d79b22122c06b83e917f245045748a6880f30acc03c844d226e51f203cc0ff00f203fc2b2818d0b8a36440ef81270f1e102415989631f2a4aac939918320e60dc421f9068824f329c65f88bf168e323c2a28bb881ff0acc23d8e5b0ddd01e6159807928fa18fc86186270b8a04ea03cc0ff00f203fc2b2856b02920ee42d1812705a60fa44cd41499b22077c955856523060dc41598565062a07c40fe8273084a05243bf416d8ed61efa03cd0fb255636442b282b303be45046c8896323060dc403c884505a6226a093cbdf042e27fa07fd1751b220acc5b289630aca00540738311223e03fc8a0812702da0ee42d182070b8e472c18a81fd03e20d6c7a44207a066104c48a820712a9104e16982df13fd0ee64cf82d317c105b618891410aca05b41dc810308263c5c18a81fd24aa4c6421f81231dcd104e834903306c22c7410389ee87733e347b78f9506c2171c78b91cb1b2a3e4c2f4849107d2353a0b6c5650b4605b4081913282db16841888f810aea3e3c8e58c7b04821a4a093c56501ce36448ba883d024e05b441a82d1106505b61598b65002a0c4488f856502da171c8e5831510ca07c41adc0f3084a09ac63982518c020cc20b6d06902930d8448c41278b46246207bca3104d901e607b81031f023e341b0807881ef2c845c1902b13e5039e6ed91eb1eb101e66048a76809f01e4073844d119e471ca3e82b312c618fc86185f70c4e4b1c13685c5009e03dc012836f03ee052475d8f9520d23bbc21b8127116905260a484411ddd05262d28d0b0b5e114469f40e781ce052439d82af04a2039c0a484890892157c0b6829f84a618bc249416d92c63e440b6829f19e6040c5ac416d82da2362128c2af04a10a7e1ad8103053d0d6e4a5841316fd0a7e4d284131a710946073814904a2454c5b2801484a312242b781c7102e37cc009805100860dbc0b3c83720b905262b2816704a20524159835b12c617143c78f950f1e15ac14f83b9020610266b68bac8773278c10b8b40853f22f442792a11175059e1288167029105b641e83f51f92341a0b3c5650ad6059c0b684170ad60fd47e48d5082db0ee441e4167856615941ad896302da059c2048103053d059e2e281671a1e3e52128c18d12a6)) (q (ReplayFast.packedGroup 6 0x22160fb8e7e8757004c01380751ea632cc32183aa90eb1d6c03a910f002621d455a80270f0e0c84770804f05fa119c43e87bf85fa1efa43ec04f1cfe0dcc0fe81eb03ee42dc33b8f1f13c121d63ad8075221e0c84437cee10909219687982ed25d22e5a295cd191a1e3452260c4c10a551d9e1d283308e632c8c46982e3109e47cc60647019dee0e0c83e450f8906385426d850f210d17762bb8b2311a6213c19c84190e021c0c39887670c661774291433590760cd4682484f964611a4469484d838a47da422c4a7022e422a10ec5c5022e49a4801903d043a3cd2214c3e90851177e1d2840506610fee83c90390bbe20ec19a83fa907b082c7004335866a0ce466f483b866e0ce46634837a132306a41ad1670b2a31dc6ad483390b2217442b91ab10c120b60e89052904702543b54817822e415a405c889110e22148d5888c900f420c81c857521111dce32187728fc7191464c47cf96462da482b47c79dea0df483f47a989f2495c3d442b185623bd2399cc7328a21cca3dfc2e320a51ee691c916b03651dbe3b781148f5b190c70c478b90de3ac23bed0b70cee21f23b6cef506f241fa3b5c24727ad1d6e027890c8e93082c0ab47338c02188c639472984161d222c8c3d50b211c961888721896a0c0c0c484f88cfb0484445454589b61512311c39b1c01176628c85908b03465c25045458a1e41ba260c4c11ac212fc6a0452b898235e2287cc5f28aa52a425f8d4a89a33664036804304e5110653982d1180510ae6688f8888532dc45f88d6f14c648946b943a1866e0ce451e427784ee29941688bf484ef37ac13b8898868b190432183131266426c8c242b391f20ce446b42b1870641e2157c50d0b2a328a10bc21700f30e0c03c42179de20df483a418d8766319a07bd2c114a211ac42f404f809e0abc3d6404f855e03dc02780e301da4f5403640f7809e0634158834501ee0acc10b8485226e0e82204c1891ef10e861598311240a12ec9b6911b04d6180c2fe860125ba0e840bc83c7078615943d484f8874306048e6892b0605085ea0482171dc10d1602782b105660d141d08315096a09cc8b48e3287430ac41598315074207c49b643a1809e03b41588345056644dc1598311062a09ac2fe92dd2232483c0c091cd0cea0c0a1a2c04f056203dc0c6848509720acc0788ee123be1f3c39942b1831a013c15782b1240a12d418a80f7091203c4770817d23be085c88c42b189063644245418d831a1efca3e42079f3e3a820cfd40901e2081a0c6c19f009e0abc1d084bb031a14dc1a2922722350a7e1928025004e5144413418da566013c0cf82af0562466c0ef83a10ade0a7c8ef8015031a1d543b581ce8743013c15882af2336077c0cf92b3035e2cd429b936d04e603241d0836d118222cc22088b48743067c0278b3505624db48708115182906be093852b06a1067e0d78e97009e3e0c8cd8e1514f606bc1cf81af009e0abc00a893b0026009c7c1919b1c2a147c1d081c70abe459c9eb82112232079c7758ff9205e3cbc0cf90188743013c1578f8323361c821cfc59d0f8906d630680db01da09942a2914103690ac6071921c835f013c7c180f7119e4acc2b782af053e1c92093c4b909760d4207bc0e30561013e157804e81e722fc45883e7117101e61ba8ef2809f013c6c8807927aa049a03cd2b3009e3644079839f074201e49b6826b04e6258c00a8427217606340e784fd182a0db203cc04f00f203cc1cf83a1288e477c3218d910c1a071c0df81af002a03dc88f8321081209b421585f71b45102607991df009e01e41cf8d91038e06bc00a81bf01ee0c8488f856f288e190c3068267241a3c1a1dccfe70ee223ea1d0c4250f590e7e079804f0f7e09cc212947c829305243b5436d8cfa23c41f288c681e701e4027836d288e44dc9b6826b22ce180c0e7856f01e610a43278e7f178a153c71a40f384d6095413980f326da005407b85f70c06190c21190c52292082c1d083310b0215621b6c079009e15942b58eb70f7e4db4135827328fa0054301860104aa03cc23d80f710464464105815706620d6c1d2926900ae129c26d881682af2f1440540d7978a47ac4064079809e01e4258913726da09ac13980150bfa095407990c501ee035c1a190bb0e52167a06bc079009e12c489b826b0bfa43149b68015229208049ea85d901ae055c1ec8cb71da5055e03c913726da0054027827301e609ac12a80f727aa452410080d702ae2f1425885fd218a1764301918d08f618042fb85590ade143c92b84f882af13441cf80a281af452489b820100f2013c258826b0bfa43142ec827301e61024301918d08f611349b6801504aa03dc10886010bee1ee40ab833107720db42af8ddb0cce242c1e588071c1e1f1c06b87930c4618ca2bcc75b1d8d06be2b781e10af101e6027807904d609cc2fe81af0eda109c86285d906291db603c936d04d606bc3b6947d0c02180c02784290c9e14ec0e78d9103be3a923b6c04f04e609ac2fe8d910916108c6d785d90e651cee1ad8056835f013c03c826b04aa09cc079936d002a03dc2fe81af2176109c1a1877c835f01e43b6947d009e36440ef826b0c0610a432786010a764db43924079a56606bc03c82ac835f013c6c881af0aca1cec0278d910aca077c0d780d683bf077c5ae476d809e36442458079809e) (ReplayFast.packedGroup 6 0x85c50e854103d6407a292cd131a1a16bc68d4471a0fa40f419c84708997009c3ad819f009e01a42148211025e0cac2b4856d0daa158c17e84cb063e0d4493c81f70a2b143c50e88a50b5e4c4c541450fa1020df477b44cb825e0bf47708441107641f481a9303143a16bc452442980260094013859304161cda195c04f0ad215b436a856316462d8c2bb812f0b2614642c483211dc2213c75588d284ef14042a1871f0a49067e03482770602067c195804f05fa10a482b44719a261c2c5eb446b8a56342c75e432f80d2013c17e875b09b62114770821703ee09cc9778685090a119c43e432b809e01a413b8301025e2c8c2b5819f0aee2d8c7b88a21254222920cfc2770abe1d6c0278069060204bc17e85650daa2c8c0cf85d5063e3b8470a848328a2110440390790672344a0cfc04f0eb601a413b8301025e1594591855f0daa0bf4195819f064251442658e150906201c1f48d7a8657159428a80130042009c770832b066232c4287432b8aca0e6428742778eb601a419785d5063e14a41958027042209dc02782fd0eb601a437f856b105211ac0fb8701298d11ae17e8ee125de531c50d85b320fa41e483b903506da11c42ba846b19f520a6171881394420fa40e142778eb601a419785d5063e14a4027832b0dfe15ac2cf802704220bf4306844d1bb6493c2ab94c704ee07dc380c7010853288445285a3143909de17e8ee104e6032413b842914e109de2d9907b04ee13b47f145b3977e0b441d045579ee24c4c16882d71442070c45281d310522e62195c32b004e1d22294c04f0aca157c36a8529025e1dfa294c0270bb11156469886510f61154294432f809e0bf408585b300d21d6c30685570dfe15ac197812725190cbe197804f04a209ac409882d83ee223a128c60304a1204e3ad80690b66155c37f8ee10ad6013c17e881310591bfe027812f05fa2c8c2b78b6914de42f424681d12111155e2b285150aae157c1a8889303c249e2197c75b06423b842d98027009e0bf4108832f0dfe531c10b81f704e64bbc43a868510f91bfe3ad8ee1009e3dc41718e7f03fa07dc02088751e3d0cbe197856b0b66167c3ad83211dc20e2402782fd0c1a113492786ff105b20b444c432f8eb60c8419785b300d2013c0978b2305fa155c5b4908120fa0dd460d45b3804e01a42d985d984161762449c5570ab206bc2fb91950915209e2bb88d316c6219443d850107ea187c90f90f48dff15dc4698f7105c60ce416882d72626070c37f8b988b6716cc1908827112607dca3d4893809e223a43ad2ef08cd209e190875b1dc2209c416c75b03ee4bbc24248278642226c2d985650eb63b8402782fd1132204e2bb88d305c621947438b628b670c8444d80690eb616cc2b747cd98ba0b3460845b5a56a1d7c50d8ba11f5e074a2d9c3210a32155e770804f0abe1b542ab8d8d0ab24bbc0f5848d1cfd155e2fb826b0906209a034c04f05fa1d6c03485d50216155c25d8e45221e0c7c77088970b66013c097832905fa17142b2889c8aaf1d6c03485d5009e0bf4416910f003e01cc006801d2406155c72284af0b6a04bc43a85651056204c3ff87b70fb23e143e645b59c8a01cc1ee864f1be216d4164482d8eb601a42ea8027063e0cac770882d260215b4027812f16460ca417e8892905b01a441683dd0aca0dc2416c75b00d20c7c77083290baa013c17e882d025e227659188939126143a416c069063e20b444dc1c722cd20b6034854f0add175603a8327221d01a602782fd0eb601a408585b30baa01a43ad882d113615942e2489b8ad6225c8ef819f06ae009c192883c912f165c25d83d110df443c28c8623a8a2188a416c04f05fa1754085875b00d212ec30687730f8a04bc99b8b23105a0f1c3ad80690baa12ec722910f02f200941918893224520b63ad882d232a038c301860102f60cc4887482d8eb63b84243882c8bab01a4437856d0eb601d4887806910de013c1cd812f05fa18345918897232a42f497785fd0ba9225e3ad804f00d201d4887839b025e0c847708b2310de166c17e848d03a239a43e2486f8eb6013c03a910f073604bc1cc80250b8a4cdc44b8565009e0bf4591886f0f89225e89183c3241d21be2fe86af03ee09aa034c0690ada21ba449c4af25aa12941ef8ba28a5315dc4698b6310ca0fd42808529082921d686885cc90df01a42b588750eb621bc426919501c6180c300825504ae433c1a8833118f24344039817b17ca1722437c0690aca222c2b5875b10de0d44093920124e121be034856511161344027875b10de223e73f94c69117025c2e541118c06180408845d58daa175444981270ca1209e02781af1115044619887af221d01a63ad806925de07dc07190bd02220d449798bee8223013c4474069809e1d6c24582fd0216044403447bf8a324c02088c04f143e18342b481d106a21b5473f888b09a209cc135809501b6180c2fb91fd022221f2034c04f0eb6122c50f82fd10ea042c30681d10f7e225c0fb84d104e609ac04880692672036c30185f70c020954887820b106a209c1984897809e0bf43068e7f0f8e0d4487091df0a5e0d4c8fd83231646071c097826b0bee20d243ac8750eb6013c9778075221e0c8417e81f7112e226610b94c6912f013c1ad82e2912707dc10b488f8daa22360fb835a90cb21944c9488b8daa))) (q (q (ReplayFast.packedGroup 6 0x9c42fe8111143e46bc94684b5089a095c12a86010bee092430186d502f60ccc306826704f238cc0269371097a01e433f8639259e1d7c3ae872d0e0a06d443d857710ca148c2f0844702062d441f28b8c836b4c4c4fa8a5f0ed1044636a82fd096a0d44088812f164612d40bd9097261a0832088c2550c0205ec41e839d04cd01ce306826501e203b4391832306421b4c14f920d0912233c09782fd28a22c8c403900114f901a63ad822100d2094442d801d056a0adc0fa860d04e217f425a8111251901a63ad801d009e094409782b710b60ad40f481cf05fa01a45918ae309121abc13480730aa606d2128c75b10b6007415a82b7009e07ec36a84891cfe153c5e28f0f05fa0944591833505620e1c778425185fa0a04427825085030ac495d82d701ed09e628986430a9e2f14a584267a87e08fa128c6390ebe0bf415888d30aee3ebc19c801f209a339a118c48b143d088600e804f056e088203cc0791445088640986d4843b45ac3dc80270f7d085e459833b117501ce10b80730ed9086e1b0845f20c9085e83a8ef106fe41e2108d2f90fbd01a6097809b00d1083624488cf0f8d01ce1c283771de5007e00f82ed05d22e4a00fcb1505ce2c9a00ec75b003a183400f85e300e61f0c2fe856d04da03c4088c4891df501ce00e875b096a183400f834b0222071c2f1876f041a013c2b682fd025e2c8c03980f11da210ac29641af82ee04660d7817c8223013c17e875b003a12d4306801f069604bc2f1826b24f2180c2fe85f70f8644142b69249164601ce1a886d50912233c1fd401f8eb6007425a8073221e007c006806f18e901ce0888073003a1d6c30682ad0ad6085c20287e304220464136859f073246a412842118baa376c96a4119809e01cc08882ad0ad6007430682170fc603243ad80e301e2086c012840528a604642478317004e171417e84e70422167c1d8839926f24fec0b8821d03fa41441c686e90de21bac1f7421d86e215ac2cf802109ce05847ea821d04d607c405580a2843b0ec42e28267043a08847ff837d1d810886287822104623b5a110c03100c21a0434186e922fa29fc03e87fd0825086e1d282210661085e156801d0eb6085c07184811675085e00e82ad0ad60094088804f05fa01cc3ad84b5022a085c139826d02fa06dc30185fd04920dcca4892dd03c2167c19883c3078e09441b88ddb0142448c215880b1f6e0a0413c849111ba23a44758d5f1199085e02782fd003a1d6c25a82ad085201cc2b5832f019203c413581b7074a1abc30682171bb6382c31d84f4842f1d6c00e82ad065e013c17e84b5085201cc088856b019203c413581b7074a078401281151faa20cc40582170cee0b5c96442178ad612d421486af01e218ec10d85c5042e205a197c01d0eb612d42148025004e01cc0278267065e208c89190ef0ed50cc6469857716c6219474582e2865f0074156875b0c02180c25a80f10ad6044403983510f510ab603981110b8a013c09782fd0f9d044602782fd00e61d6c088826b232a09b40db81c70192036c0788115074a0cbc8878091055a13447ea432f8eb6044413680f1003a0cbc13581c70c864b742cb8351037e01cc28c87490bbe013c17e875b022209b4078801d065e09ac0e3864325ba01cc0df85190e9246540db80c9074a183406d81150a32165c1a881b703ee0ee419885f50c7e11347ea821709250ee632184b51ea618ec27e43a591a615dc171833908a90cbe088826b038e0cba156c7910f2e1e348d58788822300743ad819f0eb601cc30087af221e004c12a8603003a12d41dc81c704ce0b2439983a5055a52443a4835102210f3e1b586ba855b01cc15683b98eb601cc30087af221e004c12a8249003a12d4027827324f203241dc856b0e661d241a88111074a209c1e78429a1b213421e7c35105fa22621dcc75b04ae01cc30087af221e004c12a85f70c06190c3068835065f01cc2b742c984ce08fe12b817d0e6605dc0d7c08b012a448a03cc2d105ae2e92039c75b009e0bf403c919504d639943b781f103ee07842b2826d01e2233c244807280f31d6c00e804f0abe159436a819f00f2443c00680910136502426890d709120d5c73f40698b9201a20cfc4b501c63c9c97740798aca095c02782fd0eb6045403c85d5063e15542a78ee1119e122433b819f05fa04bc5918b87171633645c7419f84aa176203cc257022a00842b2855f0c0217dc02782fd003a1d6c0cf827303ee07846c68079025e4cdc0d7823f19de233c24486770cf908fe306859f0fc506be3ad8257003a12d4891817680f3168413981b704ae045400980210daa180c17e84b50e6605dc7198f49011621ec1ad8079012a0c840d7912325aa113425e82c910be240c4568905047e1972164c67f0771067e3ad85650abe013c07880c905fa122446786d50bba414a039cc150ef901a603982fd10561edc3ec8831105e2c8c559401d8eb6067c887804f052e391425784bb0c9e01cc006801d00d21cdc09783cf01360d4c2b685650aae0b2419743cf8ffe20841f1857c865701040be419f833e01a402782fd0eb615b42b185690daa0cac214812f099612ec2cd844106420c7c1e780830a2a07dc977805a8883067c265859b0eb6009c027806908520844097832b0ad215b436a856305fa3b8422084710a4a0ce486a832720ea) (ReplayFast.packedGroup 6 0x3ce2f28bd281db12fc1fe40e390aa11cc22c885281b74284189401f81420bdc7fe401d803a1594079401d81e60adc3ad801d04a618a440494050542036c0e2401d809e03cc00f856d0c1a00743ad84bb0ee61b746fe407999620e6471f8171242901661a6853a803b1d6c0e18059003a094c4049405277e036c0ee80f280b3190403c875b0386016430680f30ad615b42cf87a50ca212e410680f30ad61d6c306864100f215b42cf86510972493c3d286250386430c0278485039e4bbc071884d011607dc98540798eb6070c02c804f03a6057c0e3801d04a63a5c4049405277e03b406d81bf033e146c10e856d00f108761a884850e9222140ee8c1a838f070c0e3874104ae09aa0e3c25102be074c3ad81c300b2071c106c8090419071e3ad81c304ca465412a86010bee213407192ef04a2057c0e98059009e0d4410e874903ee071c25781cf01164c2a0e3c2550c02038c72281c7050631e2132c25102be074c0e18059041b083410e425182be0164027856b106e1f320afc75b03860164027815f003a094c4049405277e036c03c81dd8c5207160f0931482bf1d6c25a81c302be071406d81dd01c6094c17c81e1277d07763ad81c3096a057c30687a5038a036c07685950696074c128826b0bee09547b381dd02f2010488c820084a3070c1a880570ade039c44641c584da09cc0e281c683a71d6c0e1804f270a49e47708a6f003e06fc0e28057053a28841f281d2848b0d8413b423f83ae1ca2110c283005108763bf8056842747a42c7420d890a430a0e7c095012e2b420e3c17b047d03ce02780f28387013c15b80f380b201e2008c0130022170410583a70b1d03c61b680f280b3016474b805901e2007c320839f0eb506f601881bc81e301640e3804f025e226c00f875b14de47ec87080f101da037a078c89b038e29bc8fd85950a1a4fa4078820b0b1503c630682710bee19043018d5b06421e1c2e0924f039d037e105869280b303c42b1804f04a2016465a820d0c62037c2268efb1c29037e10686310502122477d80df04a2016402781c3280a0324129826b036e286c3c986330ebe1bf4396920923722e541668c06841b094402c804f196a070c13281b701be0944318804f0eb620244678793143618cc3af86fd0e5a42c48dc8d3d19c23d0468441c384ca037c128825300b218340f082210c5a190417c90f12611037e106828104ca07140df826704a2016402781c30426037c8864213833e09a20e1c267041a0a0413281c504a2094c02c8631009e233c2448efb048a070c361876310ce09d40f081f7051e09e49828086841b0834140863101e209940df81c5042612242c9821d009e20b2106c20d04a10a761aa93a718ee1efa141ccb10ecd0a0611082508427084c1ac8c8d0f7d09e626d8744804300841ab83d084d3146c311802884cf03c42c985b70cde09969df8251809e04bc078801f0b6e164c337825084af16dc2c9866e84a303c400f804f025e01643a0826a84632c0c051420d80b208320cfc09905fe1ebc08992f081e303c402c820d0462067c0279402848b0164886423181e208860278d58841b4e143ad419f81e2094c02c875b1012067c31781db1ed60a440c28282833f03c4129805904d606dc0278ecd0e5a286c8dc8a1c82330f7c67540f1803e0464027812f00b218343ad84b5033e057c078820c82bf12d42678f3b0d42443c013801326e1046602c804f025e1d6c08c815f038712ec722886e8233013c097805902321d6c25c80f181e249e442d940904da477c1644119809e18c4097801f0232165c1ce9458823312ac31880590eb603c49c081770656472409e848a80b3070c15a86310442070c258829d003e0164027812f121a03c442d94091b664e9c0bb82fb0bee39ac0e28119099e4dc202cc1c3056a18c402c822184621d6a02cc04f053a04bc00f860d00b1070e14e804f003e0ad40e1860d041b04bc50d8ba100b2074ca01921283870a740278a1b1742091475383391739057e0e18a1b1742125c0e9410983d23b7202cc5970211007e02c8569003d016600f801d056e013c02c815f164604bc321859314da24320afc059009e0bf400f801d056e01e4486812f0b26057c5364059803a0adc0278221003a0adc02780790eb6013c128820d0eb6007c2b1804f1436287402c89790b6909462268a1f0489083600f875b0b26190c3e240698126290200fc04f003a0adc110804f1442013c00e82b700f2013c512801f009e01a42af91f30c6a1d7485382d71ee23954996401f809e0074034855f23e618d43af86fd1136165419982b50c1a007c5d38c2b115e11d41068a6f187a024c9278c4a803f013c034855f23e6071c31a875d214e226c306825104e2180c2fb825504ae14343218835069a287472a82e307ca007a128c04f003a0adc034855f23e618d43ae90a70ebe1bf444d8333056a0324028825114de036c95d826523f6099c50e8e5511a63cf420a83f315ca0b445cc42679ee24f2a132c33318ee20342d08731215109462ca86430c1a0944213865084a3032419987311caa37ec4b34221825e01e2106c2d312d5073e13383a717c906d6a2980a280d3007415b80690add055ea4e81568223165c3d64069803a07fc034407399d2338a034c06904421d6c25a801d056a0adc027860d03f607d40f4807302f6)) (q (ReplayFast.packedGroup 6 0x4e22149c2e705a22722137c1fd1d4904ce099835f02ed0776079851f04de167c0e781dd065a1f947bc810b031244c415b41dd839e3de425e81dd04820a4c19780c7036a0a720eece6106263ab40ee426f839e4814318826f0482466c149832f0606028c14e8311054a16ea197c1831ef10ba61ff81b4853b0a4c14e912284df073c390831283bb09bc1d240f38a3e0ba430581cf01e612e41a581dd2522015c2b19125150a185c319875f0e5a0cbc16d842b25724e22197c9d7257209aa174c51f0c6203cc0ee87192522015c0e88563150a185c319875f0e5a0ba416d83a1201610aa174c72d13ae0ba46dc8ad483bb073c948824301e618c428f84b5062619d4170805703ba182c1a5919b0ac6113430986330ebe1d7439686cd065e0f4412582db0856140c95c83fb005510ae53a8b4f14850f464eb92b9153e21a4a498ad6865f4d3c95c920913ca06ec54541dda5220486244919a81e73ae428f81cf01e612e4305834b03ba2e740908a850ac6485c16789d705a23d8a090d1210ebe1cb417382db02424ae44fd42e7954e0f8c54f41dd85ce4a4428f867f03ba18cc3af8563065d0b9e51a81ce81e710ac94883d105ce147c5ce863103a24484542875f01e6485c2b1844081e7184428f80f3177e3f42220c72d1b723cb42d7862087a34a441e8856323e611021e8c1cf04860c4c17092910c6212245a442e785ce0f42215d2910486158c8f9844106261d3c21544418a3e0cbc5b6900e8857164c2ed44298b2e06fc9f0442796ee11bc5a5441585ba24fa209c2dd1299104617087e688031ba46074215a2421d7c39682db13ae140c9048ee30c22169410a4255a78e09543d943fd87fe1f0482585a10ec10fee52083f9147d038e07182db22bd0f465838aeb092e2b6a10bc8c5042d0ee6a498aae874b21e457587a715b509be16d826e873f090400a80a286ff4b0416d8ba884d33d0c13442afa7d20aba1b6c40125f50d665f3865e869b18bc2a8434781ba295a19dc01d1dc50cd600e8d9e8663469c8fe42d385a64dc2197c72d06620b6c197433195b62c345a780e8865f29e451d8b4f148d0cae5428e4d1dbd0bfe4e889cd1b8a273a0dad20513a606d217ec2cf179d0bee30b8b5a85d34ae49f18ac885cf0b6c17341218972182c1a58a08811b1eac047808d1f8e0482173ca6b148e125c529426f90c227d45238a5308da09ba106c63104190ade15b829285c74fbc7a942d380e201d425142a5899a0e8c73640118022024a12ac5a126b107760ee846108ba230a0eecbab11c901a62ff87bd2781004612a81dd0ff218b417a801105a601a20eec1dd089a073c2b4919b0022095417182a522490b8e31890a51db642d468042a5854a0394876804102890776008825500d2077417a862d0ff20b4e121855f27750b2625c80ef02f90ade990829d992a36f2139c27313ad07760e7856904aa007413882a303b90a4e25a87fa83bb0c441708b531d71073e00e8906824312c486c40dfa5ae46c41474069a28a095200dc2a50629004606f81fd00d2004400d9125089a0484072921c81bf0954286801100d2459c1a3834f27d231ac00d844d224a44ec06f81210972399c0728403035d048600881210035037e1ff8be7095618b44ef85808037157c06f825500d2190c8b3834727d20d3c63580110b2a15a415181cf065a45d400d81dd13f1006e8ba801b0b5224620e7c2f50c5a1fe478a8fa70526436c0c38cb88037006c0b684a707ca149a09fc4db20de4194775837d094d037e0e78069802218c470a916701be15a409f801106660074034863881e31654286872881bf459c87091fb01e2011c06f40f18c62004412a859522ce14342b4855f090600743e590e123f60a8c0a287291e2a46c407840118b2a004430484b1229d00462ca850d22ce09542b4855f053a0bd45a68010853b47ec39442818bea119212ac25504ef0074542425584aa00742b482719dbe095c16782db1e860f9c4fd4257a3b209a2049c01d138901a63af86fd0126095c16d806904ed095e16d828081271d7c37e8eaf01260f9c138413f8b2a04fa12ac257145a095212bc01d04ae0a7416782db0e2e0ad61f289fa85430b6c504427385b609ca14ec6170c661d9414e825705421cd400e89d7056a0adc135801d07160b443d8855f15550ade00e8aed159a256c2af8afc856b27241f289c6855b0b44552425785420a7430b86330ebe15a400e82ad13ae157c12b42a1a67e0a82158c01d1dbd0ab616d93a485430a740978569003a3b7c14f82cf05b63ae43568a08853f275c85a8eb8853b165412a860925990a0e304859525990a065338715148909e61678a0080d30f9c0348a3c84ef29845254273859e2822138d02115cd09ae4e482d1153d09a6a1a89d084cf11a4208409395aa024c56c426595a60f9456d425184a224a212ac569003a09542ad425796162bfc57a8a970a0a0fe4a3b8aae84ab007424c83e504a23f94494425185be4e2a10eccc912e508363e88bea83bb0fa465583e519b9048600e892d08de1c5a078c12101e1073e2ca87e4802316548b3850d23f643840e7801101bd074e2348092839f082c9af41c781c63fca0e2c6411bf1070e31581c30b8607148e28c84838b136424d90ef0145070e333866909ae126c8778fce837f1704051419f88e63dda0afc46d1129) (q (ReplayFast.packedGroup 6 0x18641b084c321ed071e41b8d7f0c3a32f20e2d04b0f823c4c9c88c47030632e20e1c59720960e7406d419f84162fa20a9c397036500867b580b726290036006802082670d0c180839b0bcd0466011825903ae4c52084c6c700cd03ce01b8de881c7002c04940db82321622005c01d001500fe25786a105a5002e06d803f0c16073c07984bb0a3e038c0cf800b06660d0c8cd844d27e619fc71981770c660f1c0a3875f25963e5c0f9400b807e038c0e7860b01e613dc0888109052e036c25d81c302a6071452c941d0016000c0e385f50bfe4cdc0994153a596054c0c781fb068907160e180db007e038c0e780f302120a5c0e241c7a1ae0f6c7bc41c58c16191c392811103d207ec0fa83132282460c84d8409160246340e290d327de435a0e2cc9d01ba15642fb851700520d1c1e183991b79054e79b806c821303bc84b40e381e6038c088803e81c7038c15480db0526038c1398eb9042a4e942d2879a81c7071c0e282e101b600fc0e782970c1603cc25d8631230644bc93981d1193a038c1a581531d72375c57d82db059e07e450140e38c62073c079803f038a074406d867f01c618cc3af872d021209cc2cd900b21720ccc80341d1897605dc73992bf091636fa084c0db0c6219fc0e280e30c661d7c39681c7007e073c14b82732162402c0db83330212327407780dd2136450430581d122b643f412e860483a3401c9238a10838f00fc0e7860b01e612ec3b980db230600fc07985cd038e3334121916c838f0b840e280db0cfe038c319820d0cfe038c1378632801712ec0058176838b036c0e780f3097600fc07291a281b703cc0e780db1df23de499f84d51b7904ce0ec855881b7073c01f860b01e6036c189823909760714099862b03ba19a2099c1cf007e182c079811101b6005425d81c5219218c409980a11aa6171c2fa866d0306439c0bc41338626044430584bb038a432468e81d11aa60f1c084c5f5200d036e0e780f3007e432417b813301c60adc31580f3039e00fc86482f70266038c15b81c7062a0bdc00a90c902124afc17381d103fe036a173c4bb078e4012084c2f7097605dc6148c9d0b86199c1ed8108856f00fc30581cf01e612ec0e2863921920bdc09982e102220834137c27304de3d6c1128cd484df1d74366875f274a0b6c1d28a9707722bd2106c75d0d9a3c144398a9315e6524c55541c7839e03cc01f90c905ee147c1cf830b03a20f1c0e38c8907b607f439d41c7839e03cc0e3803e83a312ec00c817901ba4afc89184d7072a4b520e3c60b097607140e1c6310a3e15ba099c4bb01ca43b40bb83c700174afc005403f841a444c0e381cf01e6147c099830b007e395c0fe8658807f074417b839f061612ec18281610c62070c15b83c705ce498c0118303090e0dfc82e8fdd04de3fe40fe925b007e462c77542e782c218c40b8848706fe3d8482e8fdd1f2200f40fe94751dd50ade17b84bb003205e405c92590656448a0e8c2f7073e090418593ff0c8212ec32890eb085245040f38e2d045a38420e1cd231e4904ce1069113038e073c07984bb0c62147c18a8e6105ce192c2cb859b06be020c1e383c31f9e070c0e881cf0c62147c099817724c63c0c01190ab248a121c17f86410a3e147430286630cc20dbc1f04133839e04cc318851f028e05c424382b705ff18ac2e1866707b607fc73f8b9c856f18c424386390ebe0adc0ff8e92856f0e9415b82fe874b1cfc16d89d710c621dc8d688728387020c7e793ff2212135c0b892d5038644e21afc4bb1cc20c5417b8631003205e478180b9272e4964891832b173a12347a290d703d21fbc2f482271c550cae1ca83ca85cf071c31881d1039e03cc106911327fe43ac17384bb038e190432886310c721d7c19585a1086209ca195c4871c8e08ac73c42e785ee0b9c04184291f9d0b9e25d82e700310a4e89086390c6a185c213420d85260cac1398edf041a0b846198eb8841b071c106829306563b7c13986390f360cbe2d28eb88657158c079859b0526090c18991830b9a3d92070c0e1212d0c0e40291d2854b21ac236847315bd0a4e41281c7052603cc2cb81cf0976444c8c1912f054a17fc2f585f30a2626248f985cb0c6a16343af839d06050a969399183039e0a940a9c597073a1f040a985bf19d50c0e106832a854b08340e784bb0c721d7c37e8713054a18e43af87130dfa073c25d830305a20cba0a9c4bb073a054c251432b839e0d7c19589dd13b227044e1937f13a90d7e38986fd054b0b6c152432f93a227744e59059139d0cae38986fd039e0b44181ceb904d22a8482c8aa4855b0ab44e742e782f202e492c87d322450a4e07981c70526073a152c2cf1402280c507905913f90a4e25d834b0c62090c948820d091a396472381e9044e38820e3c0f3038e073c7bc84cf09a613541cf83131f9e020c6de41c7838e49cc88941c79ef2073a0cfcaad0b3648141218f6506263084041874a82bf067c0af8bce81e70a4c0e780f3089a466c31882db054a35240e342a5889a466c5b541dd8b420caa079c293054a03cc28f81cf03ba0a4c17390c90b3e352454280570c721d7c16d875d0d9a1cb45a783e50496217452d928108224402173c6390ebe3ebc5cf429384d603cc0ee8ee30a3e0f9402b41dd83ba0a4a15bc2cf10950a4e28f8b9d04d20f8c14982a585b6) (ReplayFast.packedGroup 6 0x3668968d1c80474fa400e8643000615ac2ca850d27d2006c15183050ad2157c0cf823f01e2043c0e081bf0b2a09646e791e10382008c286823f01ae046c9f480db09b6448c0a985a10fd2071c06c8e15090640647ee906b1f7a151483784ed092208cc8548d5682a716540a981c78022071a06dc0db05d106fe68e823081b7123c9b080db05ce385424191fb20ca3f74835906f076213b418e838d079e06620cfd3e900360a8c0df819e81e315a42af80f080370074321801b000600743d0401b803606ce90281ce80370a8c18a88d105e6347400d801d042a06cc1ef81e2842b23441798241003a193c2cb82b7053a241a00dc01b11a20bcc00e8d1d07ae078e7bc890683c3182432086b081d315ac07441df83be007456541df859e2eb20edc37d03b507761678bbc83b710ec031412382460bba046c08d02f9075e7748eed09223aa20e6c1a5003a07320eac4591dfd06d61fa86190986113c7ce81dd0cae1dd43bb877b0dfa1c2439391b5088a13c401e81e306c61a8a0b6c44f09860fd43ce41579e22435a07fc60901fd052e1db90c11ab904fe3af875d0e26429c12a413b87663782099d15d0dbe10fc49885d6822f09fca3640ff8b3a42ba077c37106de025ca1140c3918624041b088e4811b4b4c9cb4055a89603d463587f0805318a431f4003805215ac00180550912046202ac0030052015406184b10119030e1519136811b182407f40038546000c014856b0916077c09d82a3005215ac001808d00aa045c0ef848b1dd6030c008853723de1c5a061c56b03be0a8c2458eeb0ad2157c0468609060a1ac43c986330eba429c07c80ef01862104423807923e1045e0ef848b0ad2157c181801103ee14dc0998eeb23de04fc06b811681bf4f54195408d8c5a0bd406f8f14800707ac00180290ad618240468489119e03e44c7856902960784358801082970a8c0ed856b089214342ca823e811b00a402a856b011a12c430481e101ff1aa4008408d89160c0c0a54055836a00a2001c0290ad60a8c0018489119e079c8228bdb044a40ba001c02900060784155801080070a8c0148157270e076c001902701fd000e151802902ae4e1c0eb81e71b3a0a1414584b10c120784155808d000614bc1a78c608007015400141578ad60a8c24581df060644fc4c785450297078400840ef86fe3d82061c28f017e3ef43248fdc80530a8c9c388d10546055c31780ef03b60bcc01491451a3a030c9a8814b09f64ecc244414b87be052a061c0ef228a030c08cd19b120d030e46882f30226055c0ed82a301de030c68e80bf042a374414385630c5e04641058241051a08e41708029089a122430584b1069a50743288177274e0f1c27c8169097a05b40ea87711f6907561518293137505b648e8921123e494c48d415780520a8c0ab40ef8052077c24582a301de055e813856e81df0a8c317811901de082c81740ef8546076c1169018810b3d741ba8f5e80530a8c0148085120d01e622588470b522102014c2a30c5215941538607090a0754179830f00f2241c19684b927aa028c19580ef044200a208bc4db0b8a045c253907280530a8c314829504b609242b685650b8a0a9c24284b927aa0cac0b081190c0e0c14014859f09b60aa4a37815711ce1304253816d290e4a7429f85a90b460b4c6be41579dda417c7ef9255061503be17982a7090a0a8c31481190aca0b1c164820b0402055c077432b80da016c5da430f83ce45120eac2a303a909fe1ed84f884df32c4572425d89860c3a088c4b501ca0d2499840ff862215ac08880fe810b466c1378085091103fe12e8b691bc603fa0dac56b03f102160da808484df09bc088827e861f186c7d993771ed904ce2458303079a14dc00840d98a1a0d2425b80d923c207245088003026632b2185c0330d490c0e1b68af71e9e4f3a034c52f00d10c0618f8ed8859318a408c81cd100a0b22174c3a303650086317802085a7359c5778d44805312e49c3924f0052167a146c5130b7e028c2c88558851306ec3d14273a35608cc1444085896a0b4c04241b58c860b1c0da41bf8ff20bd41748a2f037d088694190f10225067e78a8aa905ea1fe413984dc81df12e44c786430232182c14681e7017e0a54816819f044203bca1f41d5839651140ea42ff9ea60eb2174c4d91e290b9e06d8e6c851b0904407865083ab4b7c8f640858c521594303831506224f540e581e71a3a36f414e80851ef20f5c1ed81d5259601e41e3828d26a23ea414a428d8c0e523c878828c85a70c540e582b7a7ca3472149c2f305c2076c317801d0472347427e84f9089a12f41ed85590c020a4c32e85a51a861f546b242a994b20c3c8684293937e0b74587427fa04e0c5418893d503960ba46de8d1d04ba3de478b83db0ade18bc0ed85590bfe43ac64e83c7283900a61ff81cb1cee00a42c0834304fd09cea2292e0836b0c549ea81cb03ce0a7403c81b484df11ec1534111822209720e5c2f30621067e01f81cb1bb6138c1ef8221033e0d5212ec31127aa0bcc174829c848b06ec12240dd91ca230c46d8e87120101e631486070bfe180c98440299f8e0ffc2558e7701ba00a41cc8079094a0b9c1e542219f8e03bc06e851b0441085625493e4841b24dc55882dd12c107e60fc89db05a22ac20fcc2db141907765d98f9c83b3130c92641d188c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c01682b70296056c34886b30d7a1bb437a816f202605441f593f507620ed47d88193a76a405a0a8c4e721b6123c11f83b5202e12747d8816503260b340a8423f812a206c03e87e1059105be0b78e04845f01ec15b80a51d8e056c033807b056e1a0434586f9045e0fc427380a7201a08a4808829d0cca311a117c6df00f6043c052815b039a404c053900d1d8e40547088e130b9e174480e82292022370c29e920d0d92106c8ac9016839b029c80680a51d8e405415b8097006638c4031853d0d021a2c37486f9039a173c2e8901d1b86171c8088571045e50648048587202d0736053900d056e38447098939202e08a4115822520224074154900882b73f2c13f8ec6821f01ec04b8e111c261b3c6ed407b80f602f680d84ed1f9501ee80d80bd202a056c7908fcb021e0adc03d8ec7015240341129009039a1bd437986e306d645f411f9017063a0ed49b391d5071a10fc7d8848f209e3df211fc21f00fe3fb40d28786843f0ec41db8ccb0642404a0e6c2b7012e38441f583f107620ed42e782d3202d01ee08782b7005a052c34886f507d60ec41da83b7202e404c1908ccb2012087c0b7807a8297017c15b8095047d043e15b901d045640340548fcb1d8e052c80b831d076a0fac37a86f3039a0dac087414ba03a08ac80680a91d8e3f2c15b8095029646dc37a823fa312096a0a5c22b201a3f2c0548ec7056e025c2d585ad0296404c0e686f50e3a0fac26483b1091e48d20e6c2b7012a1b8c8c4836927563df408d823e837b046c05f415b817a4054053900d02b60a7480b80a51d8e406c15b81cd037a404a0e6c0331fed06f6053900d1ad6013480b8fcb014e40340528ec7048206f429b81cc837b3b1c0de8fec84830c7415b8097012a384470986810d0e1a2c36f82290d7e1be4364836520220fc429e843f0b9e08f444585c71efa0664330858502364a0a0adc0a7201a0adc0ad86810d161b7c37c822504820fac66b9009062e0ec4665901c85a7160c66587dd0a9a0eaa120c2b7014e403466b901d07e2173c0528ec707a614f43ee8d6a82b7029c80680970456089480e90090b0e056c1d480270f0d056e05282411d8d02f680d815b202e0c9c05e8f21014a029c763900d04560894181901d20121bd4665918904830efc18740bda036056c80b82b7017a1a4434a91890df20c0c80680a91f963b1c9d5824102523d5205ed01b02b6405c193809105a63b1c054900d1f9608ac112901d2012332c2c383b121be01fc40d84ad1fda3d5405e81a521fd0b4e15b8fcb05a63d54094816b061737349d542d3856e025c120868b0df20b4a120c05f056e02541a193aa82b70adc04a830b0dea1bcc8c4836b22fa056c80680a701523c847e58ec7076a206c12093aa8687046c6e8929c82b708a480883431e42056c693901282b716e46e0848f092205840ad8fb086870adc0528ec71f96019c5b7811b253a374c7aa430f8d8a404a185c2b707d60ed41d98f212026029c179d00d04560bca181c2b719ae505480e42d387d60edc16942f3a8524072174cbc5202d0ade04b82b720320e041bd901305cf36dc80a42c99eaa0a2c80b42b7856e1a2415b8097203a0b24169cdb720250b26164901b07063b1c05480a5201a3c847e585d1076e0a5427692ac85930adc6e5901307063b1c05482c58456403215bc579202a02a41ba900d2026005c14ec22b203903667d888191ef9005e054900d1f96029479080170d1a08a480886950df21ba414e80d920360adc80b831d0fc20e3c24785710fb63c5c27387f4856f02a480682292022384470982a91ad50aae09b8f7c81b302a480680a51e423f2c00b829d0d2a1be427683ef0b9e0362154c5870ae60b149069236853b0ec41da90170642332c6b54017808e0a541d883b5202e0c8400b8353084a3d5214ac07f03ee3fb206cc0d9052a405a00bc235002e14dc7f64295808e02a480683211c22384c11290091996161c3ee83bd0ae615342a4855f06b2379206cc047014a3c84054900d012e384470983b5063a07dc7f6807f0d1a1ba41148225071e404480485710b92171c2b986610abe48343a680d885270734804428fa8524052146d0131b964052145c16102ca3ec405c8e8e850f147c02b42859d8e3f2c04a825484ff046c94e812923663d5212dd3ab04ab046c94e823f825208fa120c11b253a08fe6e88f54846b0d549f983b110363d52119cfcb1d8e4a740948c131ea908c60e185ed0ee505560aa8407272108b62a388b312de032c5644221870e366a10ac6090a76191c30242078a6e0d420f1c43306ee4904372870d08f1071e24e938282a704e4078c42524b1036e07792b706de009408a820681b3106c1ab409983fa090490d815301320f6ca0080d88133026415d81e70af208d4777837d20d1026604c80f1057607f4758409981e20aec06d81fd1dce0f6c06c807100de0264902801502f225a425784e0833f1e143a540db81b603c415d811b02c20904182819f038e07f4777854103ce3b1a0e3d3ad0dca1afc0c9419f8622054e610806f0e95036615d83db01b1036e07880db057637da078c11b02c20c1403386870d7e064c15d80db1fb6046c15d80f100ce1a0c8be816123ae054c0cf83df1a3a01bc78d419f85763f820a9c2bb046a079c7e5410f8b620e3a078c2bb2259036e15d807507ae) (ReplayFast.packedGroup 6 0x17dc0c940018122025400085f71f96001479080a51d8e00b40b08017023604a41198f5504a6012402a4017800a3c840528ec7014e403400b901b1f9613b415b80670d0e1a2c35f86f9033208f48db402d800a01147904005802e406c7e584ed056e01ac1f586f30dee45f435f8005279201f401b802d1fda3b1c0f7900d04760202002c07b1eaa3f2c002809502c2059401c406b876e01ac809407b802e406c7e584ed056e00d40b5807b202601ac947807c80d7001404b83b1076a48d480b4005891e00140358fb1011e3c840b28fca811f005c0008603091e01ac25084ad1f6200140b08fcb02c6023c7aa406b800a058400080951c4900167e580451e42005c80d8001056e13b4035901106ba3df403d90130152131c38e86d722c21b048bb81951eaa4a740928005203102a600b901b012e10fc173407b876e4a3c6e0406b802e406c27680451e42000404a806b032a4f2408d8309201a02a494e80c1022501ae00b901b09da0adc35c86c10e361be426491b707d6194c32a85cf076a407499c90170b0e196a022c001014e4034022835d00d5011600b901b1f9613b4052929d032a1af48c480ac802f000415b8fcb008a404c0a58ec7050a0bbc01986810d061a1c0f2917d0d7e03147d880171b82462c0ca8f2109ce029c86d900d091e0c240a790110166069a00bc04520260adc0a582851d8e0bbc34586f90d0e1afc7e580171e42029c806807b21b6139c66b8199203a0c24a13901080f7005c7908fcb018a3ec40b18f550092000405d80452026052c14281cd1d8e0bbc34086e900f6024424785b9202e0c9c63980fd01ea01741e640c5808a404c0a582851d8e0bbc34086e900f6000404a80c502b220740a84017808a404c0a582851d8e0bbc34086e900f63f2c000809502ca005c7d89017018a05640a9c48f0b71052e03d8fcb000202540528f2102a6011480980a51e420edc054900d00f6000415b8dc10d1a1a540f286f90d4e40740a5835d193e509c7be8f9b1f61052e054807b056e087a03dc04520263f2c15b816100f6052c05480a5201a3c8490783b71b823cdc34a86f90d4e40740cf9011061a0c2460b414b80f63ec40b08045202600047e582b71d8e0a1417780331c0a1a04343918b1e42079435f80a7032a4034273830921b64044247835d029e02cc7be407b82c2011480980010bee180c708807b1d8e0a147028f21014e40341988d6a80f705840229013056e02a4052900d1e420edc6e086950df21a9c80e819f00d708a4808404582963b1c05480a5201a0114114901104561d2c80e40459f96052c76380a51e42011480c81970152000415b821f06ba3df403d806b1071087e8068fcb20220c346ef4197800202540cb404582963b1c0528f2100023f2c04a8045032f05840a9c1651c4a3ec2022c19702963b1c0528f211f9636ec36086f902a6011418f8321202a405c1da8dee82a7065c7e584ef02963b1c0528f21015240340a98de6834f0d747be4045814a3c8400085f70c0602447088e13006e00d47f68f55017601120cbcfcb000218042fb80951c22384c08d812525063df200bc16b002d052e000805f1f96372c80a814b014e403411290090362082a0c9ce111c26046c941929c82a7000411182191fda40240d3820a82a3123c2dc9016815b3b1c15b806680f700040ad8fcb023a3d54002c01d0176054a000c0ad1e42029c806829d000240640028ec71f9604b415b8067015a3c840009019000a3b1c7e5812d09de029c806807b0d0e1afc0a894132021054604b8665284e50c425484fc821f0bbc34586f902760ba2056cfcb000a3b1c0168001203201ec15b84ef284a04b4343868b0d7e1be49fa8fb1015a404c08783b1076a064a087c2b707d502b60028ec70002406401682b7284a1a2c37c868322fa13bc03d8095076e370409d881b0591005e1458f54800b000480c807b056e02540528f211f9613bc00b9013076e00140b0816b02ca3d547d8828b28ba405c24784010b7100160528f21002e404c1db8005202a02a480682b71b821a5437c86a700ff1a2480e4017800a349c80a4005814a3c847e580a9201a000480c807b002e404c00283b1076a405c19093b1038e123c7d8816500fe4d940a78f55015a02cc7be8131236101fe27786b703ca1be435c8fa5047a065a002cfcb014a3c84000901900f60adc04a8def0dea1bcc371836b22fa206c7aa807f000a0d9421b8f7d0262374203fc0a51e423f2c40d8f55012a01f411f816102ca123c01cd45d1f61005e7e580a51e420adc1db80391bde1bd437986e30db645f49b4923111da01f47be840b1eaa05843c0400180f6043c80a822f1e42054400b9013076e02a480682b70002407435386f322fa0a52000c07f20220004a13407f8152010e114900c800300e41db8319056e123c0218fb1093a405c2dc86ed0db60004143833e80870edc7e580a9201a0adc0b291d10fe608a405680b1081640447aa819f00864fda00bc151015240341178f21002e0ed480b822b203a087c6b5401782a202a4806822f1e42043c80a82b704823fb403f86950df21a9c00b901c848308bc790810f202a01ec15b80010a6e015a000cfcb056e025462384e509ce123c1f586f322aa0dac8be823f0fc2206c00090171eaa1274145814f1f61054603d822f021e40547e5814b9e42)) (q (ReplayFast.packedGroup 6 0x139c0ef8073203601ec021853d0abe0d441ab83b1062e0fac85f83668087139c806808f0b9e370c0219010811f00041f886f70d7e08940338cb9201101ee806901d0ba21aac2b485db0b360d42039c433087e0aac80c405f80be0c7c039804706ae157c95b407380be0c7c5e2901700f63b1c0148f55005e139c002807307de1d6437a407380be1d5c18f8bc5202e01ec210901d256e435ca3983db014200045568351055e00442ae807280f70ec41da8353009a3c82033c0291eaa00140c18fcb1f62058c0ca405f89ce0014809805f00ce404c27380291eaa00145e2901707663f2c04e8f2122e6058425a8195268e1aec360836b0df250641f785710b4e173c99b901c80bf404c27380051f96017c033c10f1d8d017e5e29013202e0ecc27380291eaa0014000809d1e4201bc8b98161032a1aec360836b0df2028ca0c83ef07ba169c80e404585de1b1c09d4029839e00a425a84fd000a01148098fcb0052139c0b081950d7a46241778ec700024faa022cfcb02c200a42738005032a1af48c4805f008a3b1c2bc8066808b017c80a8fcb0052139c0028161000201ec80c84fb06f601147be81312365017e01484b50002017c763807b09f9017e7e5802909ce00140b081950d7a462402f806680cb0ec41f5405f9f9600a4273800502c2065435f83872032109402f4051800a0c2a022c195086e011435c40498d7e0652022c6df22ba0d940038106806f0014084403387b63a6c0c1901702a61372018c001045608a480e8c21202100a67e58031006600049f58ec7005236a4002901302de3c82019c00100624fac76380370052404c0028161006638147904033808a05840008e13009205c40b980510d564fe400280011d8e00cc8c58305047a091c8064051a3ba36ba01bc031006e120a018c0372032385480c8029202600dc861803108ce0e040ef805100ca405402ac5651bb5014626d848f000a3b1c17786810dd216e480b83d725f2138a018d01b218618c480c8fcb0052404c00284eb03c640545e2901700623b1c1c284a7091e4a9a018c03708ce00a480981311efa10d41c081de8053015480a8031203200a480d843306f6077a014c031006e406470a846700aa40541bd81df00ca00a4108403180620ec401b84851f9604d47be800100f63b1c2418055202a15e40c5843f20360144391805706460c94190940b202e123c71f81c50fc2060c37484e30de20f7c1f6901d1e561e3a028d015090600142b386ab0a6e157431d8fed276e1a0434186df0dd245f4028901722b23a6c79093991f61014618e93ad0fc20e3c2d5848f0ae240743ed93ba8063000403d8ec7006e12147e581351efa120c2268055202a014419980c9000a3844709934b06a20c5c19090170af2062c21f8443087a159c3a884190df61c44103863b1fda382401893b704921a0434192230dbe1ba40d083d30ce614140598495072101ee09c805a80ab014401b8e111c261d5402a807b256e142c96d86271c2a09ea03dc01d1321015601b8051063e0d4c3aa84bb244e015401b80510eaa14bc18f8e111c264b6c2a9836e80ab00dc0288755063e24ec1a980fb00aa50a480e807b010307f4162407b86023fb480c831f07623b1c0188dc9203613a41104055806e058402a8fb1000a00046e593eb026a406c7638f7d1f961ad402fc7570d0e001414c8fec80ab00dc028875500e202e4645831f06a6167402a84bb02e2157c9f8405580a21d5418f83530b3a00742bd4037800a00dc80c8055202a020402f88b901d6039410e405f80aa405402f831f006e40642748dc92035017e03d8ec7006e406402a90152026017c002810e80f700dc80c8055202a02047e584ef00f6404c047832706da063480b407b80aa01ec80a408f83fa1084035408187020e1c8098ec700f707f4179406b853a403202ac03720320dec0ef805501d63f2c2778acf059e2ec2032c43700aa04c47be405f89de3f2a02ac433086e406c8d98f7c806f01541d8803680ab109480980450816001402f813900a9017e2129013008a102c00280010e7a0156763803305de1a0c36c9231067a405418d82e8808b00041c193eb1d8d00de2129013081600140008037202a4fac5e28ec7202e0e0c01982ef07660c6c0224037884a404c205800106ea0c6401b80e5026a04e4a2d8f7d1f963b1c790803302460edc022d0950d0500de002800111620edc3eb8f20800b00147e5402d9c22384c3284027878a3872010c8d500f9001608d8001000a3b1c0108f7d023a1cf47aa4021800a3b1c08d801780024e4c0fe900d04521a3c80840058236017c094929d1eaa02dc0028017022a044c0109420802f001402f812d2032056c0948f55253a02dc08d9015002e3ec401b8027005a102c21290130f320c6400e80f500923c840b28039876e1fca016c01d01f1009e00e8185016e017c07890130f32045417c92ed05224594307862909123ec480d842302f2102c0c29011202a00b421c865b04160c6401981852022028401c8367004e1a0c0324027834a3fb40ce80270632404436c867324620d0405a83b10a420e9c8fa8203202e403418681a280731b8436c923104520ec48fa900c805b4054019802c806f017c12a402d85ca37b200bc05f037a4a72002c05f02523d5494e811b000a1a140c2901104b2082c32d40058c02) (q (ReplayFast.packedGroup 6 0xcc763802f00c61a2c37c868103ca4574016800f202a0084790804d006e3df405781050062060c0c48fb120220bac34e4037a03600b40108f21009a003c80a800500523d540198ec7005e018c340868b0df2061c018c06f000e405c18e86df06ce000401880a3201a0f7c80e85ab008e0fb2019c02d006e00ca01ec161010d00de000805b08fa010a019c0211e4200b40198fb1030600dc1ef8081203900de0378001014500ce000805b0052051c0198e3d02ee2fbc3f6812680670f148b98147005205da016c007202e003c80a831d202600dc01686f300660d9c1d989390b9e14f40148f55007a001c80b85ab203a0f7c2e385cb0ae2015c28f923a806f404c003901700523d5400284e7076601141f58ec70de61bdc8be86bf10363c8401ad1bb22e500ce0039017001e405418e86e10dc61bd401684e707660faa016c0291eaa00f400390170db20dac1d985b9067e123c28f805709b5003e0148dcb07b6435c194800f283a017a007cddb0aca003c1ed90d70652004c00080291b96120c7e393c109ba02240c18f2102d200ca007cddb07b6435c0148a5900be15942414007800e00d47904007805a3f2c003901300523d540028001008202841ea83d707b2405480d8053203a0dd4276819502c2058c3c180891f623b1c00782ef1c6200dc0ac8681236e123c38d85a909910106024805100823b1a028c00720260c64028805d097a3f2c0148f55007a0e2400282ef1c621a0436f81e5283e187c03084e71d363ec405881630d32053c34e8671213a0fe4126850721f10186002800720260bbc34386bf00ba01d40008067014501767e580291eaa001480d84ed013e014e02486b900a2001400390130d7a46241778ec70dc6406ca0f80730266005e00b8f7c80a3001c80983750091011e1d89118807307f4806400780523d5401c80071e4100e60008f0c805b0f0c1e0802c806b00a47aa8007800e3f2a010c0291eaa001e0b58006801312c41a840078072403401a8ec7000e008402980291eaa00240588fb1015e3df40028537008e207c10c8292808f3b1c02980711c22384c2bc8387063e1d5c80c836f017e472420d810c807307c4010403583ee00860108fed00523d5400480af1efa001c01a8005000207f402d900d026e088c80c8fcb09de379a010c0211d8e00141dd40219d8e00a47aa8009015e3df40588fb102fe00d403b800500021bbc1d780610d0645f48eb9017011e0f5c80d80511f9500260148f55006a00140049019007201740238ec700424eaa023c039178a001c0049019007201740148f55006a001480a807b0762011c06a86970d3e0794387807d203610cc274847680fb0c840148f55038e0252023c039000e0c8403d83b1008e107a03dc009203200e402e80291eaa00d4002807d0d221a5434d86f901aa0fac22781de80bb0dec024cbc5202900e60049019000e00a47aa8035000a405c1da807d0d221a5434d86f901aa00e4763804906f6118c80a83ef03fa50a480685d120390126003800500523d5401a9019202e0ed401c8ec7008e102c03e86950df201dc1f584e9089e406c71b9015063e37741ab83530aca167490a894e80730e1c701400980523d5401a800500123b1c01c9017239e475a01cc0091d8e00a47aa803500ee00145e290150af2076c010c07b103d00262268007066600a47aa80050002011c02d8fcb026e3df401990150012405c1908021006a027439c83b1083d008603a802109ce13b480d83d71d363ec401c83e307ce1aaa01cc0291eaa00d4002800100fa05345899010801300d41da831d00fa0b04348868d0d36458400486e901a645dc127838f087a110c28492228067001c7e580291eaa00146e5901b178a13b480b83b50139001e0148f55006a00148098e051b823b1c348869b000e0e0480c803903ee034c1308fec800f404c6e0868d0dd21a4434d80051c0a3b1c1db80291eaa00d403b80492032001c205840d0072034c02e901500be2f140ef9017079616e4633896d097e05d4019901a80bb370434886db0dc61a341db8319283e357419f86710c3e06e41279178807300a47aa80af01620362003cdc10d221a6c01a8039000e0352024cdc10d221a6c2078dad000e00e2010c0291eaa00d40028021203201248098381081e370401c8691000e50f2024c0212032173c0148f55006a012418f805d202e0ed403e86950df20fbc2b184e91bba406a02ecbc50093008480c85cf202a3f2c00284ef1f4a012437b40218b9e00a47aa8035004240545e29017076a01f434686950dd21be41f7805d1b9602f202ec4e7178a405c80985b9091e02f46ed83db0afe1372010c5cf00523d5401a805d20260edc1ba802080bb01740148f55000a000402d8fcb026e3df40578091202e0ed404e82c109ce102c2b68482812300a47aa805d0002016c09b8f7d015e3f2c0238035000a0c842b4823506ae1a44205943c80bb173c0148f55006a00147638e05202601749d58e030d021a2c1d883b503ca1be480b83f109ce024480d8e9b012b4ec47d8848f26ca3f2a048d1b71f9501760028ec71c0a404c2e78e111c2615e45e2901723ae0ed434a86f907de139c95b85530a96158418f84830916106c02e8604811f2f142bc405180523d540b584ed00a101ee341914b05b6034a021c1fd0002011c036805f202a) (ReplayFast.packedGroup 6 0xac15389e9054e00ac023807300ea2cfc8cd804480eb001c31f85f5054e0f9c8de8b3729062ce2023c04707d22dc48cd8ca480e7015c1b085a9005618fc30782a71d0209149268339098a27ac1e689e6805701d403980570c7e183c2b583e90b52092ca3f81df0a02076492587750eee1de401586d10cf210f42e9822904f901d686181dd07d201ce2b293d900e601d40b391eb1d4a3bbc1c2906080eb15ac1258f4303be097c02b863f0bea466c8c68d4d28fe097c1fa82dd12ee503c4874073a7b2015c12f90c30b5201cc655919b1d9101ce003863f0bea1594153816706de0dc401280131d8a02843ef923c80af00742b28f2c800f18fc2fb8565019209b40038f2c805f0ae431f40078ada001c017863f0bee032413685f52186015c94f870680af2b7467a856b19e233b41448a48800f00bc31f85f7019209b42fa856d0ad6001c03980e9159251fc3558dbf227e2b1c02b8acc80e718fc2fb826d0bea1594861836100e6524489f842d04d2136c57d92b708ae424a039c36115d62b9c57083e9249a0f9413484bd15aa005e25984f4800f15ac2b6802f002e032431f85f30bea1594861824b00e601d46df800700f601fc1f48d1880ff0fa412e8d111a06070c2808aef19ed01ee64186ab28fe0984139407580e615ac2b6802f002e18fc06485f50aca430c153807700ea44fc21692b7274e045403d836109b64194833845f11cd01ee26d8035094e48aa03ac0070ea20fa41f18cc480e715ac2b6863f0bee032413685f52186466c3ca8efb2736112c116887100ba3a04423403388b601fa017c40b00e6033c0198565218615ac03b802e80e700cc31f85f7019209b48618af90ad603a47438b08806700cc03a8073233618fc2fb80c904da0a9c2b6856b0102033401081450282472403d4081926a249c49783391d0100ce03a83f500e6466c20580170c7e17dc064826d0c1e1594861824b01a2033c2b6856b273620fc03c80330a02083a03ac073233618fc2fb80c904da1c1a039c63f0bee0324136807300ea09a42b68af507d2077a03ac073019e15b40ef807711be0fa4470407380e601d40678077081600d42b6856b11e20acc0e84075802e18fc2fb80c904da0a9c134844f098601d4010810300ff0b2c8374075819201d48c093c480f745cc0b4407387ea18fc2fb80c904da16a40398269089e05b426180210cae01d6080814080e7033c03b856b006a3a1c1f488ee802f01ec2b682a700ea01fc04080d11282159400b80870c7e17dc064826d011215ac03940898c1e24f41228908810301d4040807f054e105203ac0810ada0a9c8cd807516ae001c1f48b3880eb466c2b68077010e01fc03d82a7019e220403a8882810f020403f8565054e2d540678077110d020631f85f501920a9ca48929f00fe15b47a18d2d07d23a5203fc56d0c7e17dc064826d0bea0a9c54b807f292236fc13483e7151501fe153863f0bee03241368a8d054e159431f85f704da2a4c5478a891d0e01f62b58a9080f7430c31f85f7019209b41538a990826430c31f85f7019209b41538a990bea4a7c03b8d2116b501de15382bf27b2050a03ac0cf01920a9c03a8889057e0b8451b814080eb130c76585a907d21dd41f3872d26b606d2039ca9101a22512035c1fb06b5019e033807325b201aa039c07508ba114c03985ef00ee013c6a6407580e601d44c58077009e375456e407785b240a203ac46903bd01ce516806a80df1694830406b803a01ac22c826880d70074134846f03bd019e892844d00cb007408c40639ee63acc08f8f4a80c30074161405f931e002a01bc01d006d010e0218e54806b224401a405d90e20cdc19c82171302032c56a405787f2131476587750e5a1c4c89587ea80a71c0c94340518c2e4882024c61503a9011e12f8716808b0b7449e40438a021dd43bb872d0e5e1fac1ba87b4808300748e1403d9576004201cc2cf006900de01082db109500d600e8020806708b4420836110d900c60d585da805f037447d402d86e60232014c3f7027d009e1ff815507fa39dc28d402190920b444314017929216a44a3400f971a2e142d18b88800f007417e8ade800b0b6c07b40019f960084790802f2026000400283b124010016017901300623df40078005285240741158026800b00847909015000a15e41bd802d06e500160039017063a462437180291eaa00141b28017261e3b1a007c0211e4200bc809804d001e13b400280010d7a00f40ca40318062009e80680211e4200bc809804d1c22384c0139118806300a47aa80af005e404c00784ed000a08ac80e803107de1bd48b085d7051d00c60148f55015e00bc809800f09da001411e819928521af480a91610bad00be0108f21001e13b40039017000a0ecc0228ec7005e0dd480a81fd201a08ac03f402f87d61bdc35f8034802f003c21f8073002d00b609b9018801f003c80d802d006640740189011001e406480d80291eaa000401b8ec7005e5094343865b0d7e32e42778066806f00c48088229007100ce0188237202100c60079019000e405c0148f55000a000401084ef1e4200c4763802f008a0e1ca1290130d16013437c8065011500c60fe80211e42406c000806f184201aa016d01907020dec146400fa036003c01680210af23c840fe900d045240443c2829c805b00140148f552036)))) (q (q (ReplayFast.packedGroup 6 0xb6c15a40a981220ac204cc35b012f1d0c06b40698002021c1a4859d007a024400e8059014a04449658f371b3207d40c7403d810e00440e78097007a1eec0344097812e021c0e78091003a016404c80a584d20fa476f40998002007c008859d25961f8c2fd85f10bf217f40068215066602647bc810b0f92372c84d846b1a5e156204bc097001a021c8b383330a1a00f400e8059013234ea04ec03922420bec31a409988d219ec0e94097810e143401e803922ce0ccc0088091003a01641ce8f13107a06c404b83f30cfe18d43af8d3b0dfa099a04bc0010f82190c90681c2812315a4043c0e3010d023e0008fd30669021e0438a1a80ff000401792ca80a70d6c02c404787ea014c4004031a2421d74853861105e2461a006c01d008d000600081ff0019000603f8e3b001a07ac1138000801b003402c838700610036006803180fe02646d3400d801a023c03f864b0d12176a006c059001a0e0c02c86090c160d4404e400d80b200341c1809d00b100360468e750c16181c241808f00fe192c2ed860b0c1219340068091006239c46e380ab1842025a018c09109ce023c03f864b0bb6390c304860b0762173c1c483ef208e1bcc18b836b04520e34731848f0cca0624018409f86ea0162048c091011e01fc32585db00b21a2405293dd0c9a181c305809e814b024432686070c1636d404fc4f909050276737837d1b61026611380991b410246326844d09ea4d8a047c0590122023c04e82271b410276048808f07060df404e8e171c3650a41158e26813b089c048c08f00fe369c706805907060df47208e432852392a047c0910aaa02640f4808e813307a46d5409780fe390c1148e6281231824303856e80ff01fc048864b178a193404b94a111960f2204bc6090c160d440fd8e51012b0e0c02c409183f6023e729808d86fa016203fc1fb03fa36aa03dc01d0005016600e8716809703e47fa805d1ea1010e00e8d3a8077072402c4039802a024a00fc015025d005e78490e2802b023400e801503c2241a00ac01f011a182403f801d0c8200444c780150b2a14341098dff05c606a41058fa6802b263c00a8017011a004400f860900fe190402184b1039e1e940258039035200ea021c0170c62073c0218120802f007448380170087023400881f11cc1005e00f808d002207040e4804305ea4ffc01d81b70ad2005a01dc609003a190486484b9142214e4298842f25b64b9200bc01d007618e43af80170093095c77140178d96005c1258a84808702340f6801080770a94167815e803f073c0468043002200ec2b4862b00fe0a0c25a804b003e023c88c8f790cc60c4a021c08d032200ee00e8907011a0784008803b23d24d7c33081ec8077073c046809100f618b4315807f003a0c140b081e1150a3cb41348d3b0076275c135804305a22a8c0768aa48087273c4e6838b009100ee02182cf04960b6c1fb803b1411024600e808d120e0784138408f82f248a40be407f80fe023600e898f001621fa044c0991cc1021e0058081803a21fa03fc60900fe493c0e7407f8b3a14d4008407d804224a40668ad480ef007403b8af280f7166486481ce80b301640084077859e2f8203acf49027a00d2039cfbb1f720de4754405f8c7a0d6a02bc47b000d011e02182ac808b033c288404385b609e201cc647096a17d430182ff00720a04a2f4039880612d48cd841d035d00d601c8036805f0f1c907817d017203c2015c0670c71009e00e8027005e3ae2013c035039e00ac005829b04d2009c16d82d104d60f8c54e4027803a248c015800b22421d7485382db006a0a6c134802705a22a949e3804313ae4a642d78aaf0ac63cb2021c29b096e182c1a58feb07d22a72013c02b00160b6c01a829b096e00bc9959497004e3b8c94c89d6806b00740178035158a00d416f82db04d20b5c8d08a87156d00d616f8305003a00d416d826905a234ec5438aa2806b00bc019c01d1d7100be02f802b803a2a6a00bc2cf04c634ec0678036800f0af4003400f8a26153c26f8588800f15b400e800f054e001c03e802b001e430c15380071532015c547802f04d22a241b083e5249a2a2c25e8016805f003c15383e91511001e0078007005e0082003c00f00ae001c2b290c3054e00cc57c804515a500ce1538565000e015c01580350086040c02282a70066011c13440338236130c0194047a3361262021c057001e077c02182ed154500d608d800f00ae001c2b282a70ad62bc401a947e808b046c01ac103006900ae00e80770056003c02b80070aca0a9c54b802102061aac01ac36108be036c7d186851ed100ae007801d15e9003e16d800f04be15b49d2400f80ae003c199802b0b5200d403b800f0ad651fc2b292b702924f5402d40358fd61cac39690a70e8e4dd2015c02b001e015c003856521860a9c95b804500ee00d40238d35043623d2023c2a72186001c015804500ee0fa401ac1df006a32ac081845b1f221a147b04045a7b201142b2800f256e001c86182a700ee3d843429065182a030a022c0772186467c963402b854e430c856400f80ae18fc2fa90c3054e00ac0228b67001e2e045a5804716ee46347438b5a808f0f8c5a88e8729062d6a007c02b21860a9c0228b670b9e015c31f85f50aca3a541b0800f08ae11445bb918d16b5003e83291eb01ae003c83840458ad6) (ReplayFast.packedGroup 6 0xaf400393d5001e0dcc0459201016100c600a80c900ae00c400284b11c6613dc1b98177017e01d2018c4b109f20aec01882a3274100c606482bb006a12c4018941d0bea17ec30180ad03fe00cc0318095013e3ad2019c129023a3a7404f8e9e806307fc06482bb006a467c00e80311c6600cc3a9811d0dcd00ce0268dcb00ae12c4196807f0a6644642b781e90b3e0c4c1518e2924e500c602b8005803a0012015c48f22450036251800c80530e540064027880a0032012c4af0019008e322800c803f0074320809706ad00562b68011803a000a005d42f0625000e00181f8800b0834001c093001602040018569003a029402c40038022001400e806508fa00540d98002802b001425882a30bf6037c0c74011803e00160138631004a2fac0028023002a09d400880331d31001600a82750009009616d8010804700ec00a8275002200e400e82cf00463ae4012803101223b7a011c0150c2e004413a803d036e01141678027004600dc01982d505b6007455e8a1301220f9c5614023802a185c31b801104ea009c0158039000a008c0198faa8047001428685950eba429c01e81c903820074011800d00522af4019c2bb0091008e9f4826e802b005401582770046024a013c02b002a0a0c2ca86430066010c00891210ebe0b7416d86fd013a03fc4888027001900560198611005615a4008801d22421d74853803f158600547a6403f859e0b6c2b48a0b216a2822019c039006500ae008800b140900460e7801d00723ae400e80111a75009e8ff805880230044020802b004e0a0c00e8ee313ae019c741925322060c1c170823906262ae2008c041005600740138ee30072004425e910313ae0a0c0154011803a3b8c00889d70d5a00ee2348058802312d42ca850d007600fc0e0855f04620042020c027003a02a2015c01d001621fa013c00b0ad20202012c2a113ad00568c3822924a5002e00a8093048645140054015804a005400e93a4802b009c16780148037127c00640158036024c012802b0ebe1cfc00a8a0f141251a411292528037009c049800b00360b3c0238040804f024c005801d002a00944ee89c3004e275c00e801b0131011e1f48058804f00ac3af873f041251a2012c0930016005401382db004a011c00e801b065e275a023c2db0675009616d833b01260074005802b0eca19e42e9875f05b6009c39f801b277a275a007c00700b2193c3238057237e01fc016800e803312d415e848909f9005e32191411c5d003e02f863d002e13e425484b30c9e3de4240847b0012007434480f9001e159c2ae8ec500f2105a007c689178a00941b7800f0ac20062012c0f9001a00940ae8ec500ba008682f905b09223ee200cc0f91d8a211c421805d00de112a00bc05500bd0026004805900a202d403584d309aa002424093fd282e15b42b580b3002e002424081f70c7a014400c806b09e6016423d801d008e0214016804b10e20084a2481bb07ca01f2023c02d01f1005e004863d09020dcc028801900d6134c02c847b089a4cfc312801d0c8215ac2b281eb0106005c04291b31e064e5c18a83a7010e02dc70784ff26a228fc4e4804713c9005e42b885110a621641d0801681070024240806b09e611ec00e802d26210146004847b003215ac1a84019801211ec3fb806b09e6134c26a8481267e189400e86410146073c0418019005e48541c98321015605d405791cd018e143402840ab8e4603c428680868033020c1e580191e6e3c0c2cb90cc8043008416d931080d715ac004847b017601ac556835080d7007432086251eb202e405582bd00b201ac18a40bb803a3de449240ab87ba02aa05cc6250cd6007417a89c48013002405d80b3017102ee0ff90c2817339fc02c406b83fa01aa05bc47b174102d602f80b38aca039a058c0590026372402f40098ad60022057c1750256031ca48820480133bec00484fc80030004a3c40ad8002045a055c00102ad027600087e2812f00049ce408780024b6a039c001259501a600081ac80c30004328405180021812024c03d009207dc0c74049807a07dc01e808700b20124775853723dd012601e81b7003e018404e875f0d961d743668049000a01a416e80731dca2e840648311027a0b84080805080e7000400f92cb127d01a6318801f09050186043803d00c204bc29b809700a5018600f86310906000418282dd0092001401c803d036e021c02c84e7259619fc31982cf0a221d740648705027a04048e485370f16021c01e8537036e00e433f8511000a046c048805903361aec8aa869d1f7201cc7548379012e1a243cf89a11f82269c2d289a2809300f429a8086800b007c00e863100b201240028ba88093007c01e81b7003a012469d803900c2184430b90ac80c30b3c0228036809300e4048801d1dc601a4132801d01223b8c0308049015a275a024c001010e1654321801d01223b8c02c83e500924b2c128406980d2190c04380ff003a0244054cee3013301641f4826880d3024400e80611dc600e414f4061810e04bc3188061003e00f40348099091a016429b809702cd0266000812f010e1654321801d25962492034c1f70079007e0e78087007a14dc043801f007a01640fa81f70131007e09780691a92016400e801f025e02a405589d7004211d475c80ada55e3a0c11c8802815702a402c8069059e)) (q (ReplayFast.packedGroup 4 0x6c01391e2801f0c540f381f1039630a403881be80174a44002c01100070004003800309090006000804f120d000600880070c7a12e423f93d500020dcc19581fd00da1cf400592bf22e10006008802f000e003c31e85650c760014027805300020dba017c011000e18f4002847f052e01ea016c02d1dfa027c780402d812a023484740058022003c25c800708fe17ec21793d50009003e00884b9000e11fc0078daf0c7a4f5402d818e801f00442b280070c7618f432384b9084a05ec20d804f08fe4f5403d805b005a003c0be802f0b7900b600880070c8e12e4299863b0836023a007c00f27ad00961b780528043008404a81d68033075c04690671f761244831401780ee131471c400f80d20802004c02500c1001639e818e80070074001805700120af400e8005096a48140168311031e01ec390400580ae159415e801d000a03e40078f5d013e02547af80ef1d19003e02b801d01f20af40028565256e3d7c04693d91d1900160078031000a0af42b28009002a007442388410c32409c18a831100f2112c11c82e1238100160078004802b1204003400f896a13e400a80c9096a05dc0a380310306022400b800f00320c4200bc089240a0a8c18a8d1d07ae01ec0f987c922c6005a007c0c9096a05dc8d280c900e60044044801d1c66) (q (ReplayFast.packedGroup 3 0x1c0b08001060a0d44029916b1c1e002404a8f291fae3b0c35240099d7e3ac484280f31d09001e00880a70116480400985650049000e008800301120c440078181097605e4004831503ce001a004c4bb004600241e1800c800f004400384bb0622003c7398139030205e42b280a106e20bdc00a800b011200641df83c3005a018400b8de31022150452a40198022001c25d8311001e39cc09c81810aca02841b880890031003e008800f0ad6159418a80e10002205431280e7003e07f4029400f8022022418a82c72282038425d8629039607c40f381fd1452063c6d7800f003600ac90783c70786008200dc09b0052) (ReplayFast.packedGroup 1 0xe89c500220af400e8907062a07c418a81fd002215ac00880050112046c0018565062a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32389 : (runProg 6 (evenMask 217) (s32389,get4 s32389 0) p32389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h40 h64 h80 h84 h86 h93 h100 h104 h107 h116 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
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
  have good : Claims4 f s32389 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4562,Z7535,(R u1 Z5 1)⟩,⟨(R u84 Z1017 84),(R (R Z5227 u86 86) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2117 121),(R Z5574 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z6340 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R Z4804 u107 107),Z7781,(R (R Z271 u5 5) u8 8)⟩,⟨Z1372,(R Z5310 u86 86),Z1372,Z1372⟩,⟨Z2287,(R Z5670 u100 100),Z2287,Z2287⟩,⟨Z3351,Z6718,Z3351,Z3351⟩⟩,⟨⟨Z493,Z4897,Z493,Z493⟩,⟨(R Z1604 u87 87),Z5395,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u57 Z2509 57),Z5773,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,Z6866,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z745 71),Z5002,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u40 Z1829 40),Z5498,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2748,Z5851,Z2748,Z2748⟩,⟨Z4006,(R Z7228 u28 28),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4668,Z7601,(R u65 Z30 65)⟩,⟨(R u30 Z1087 30),(R Z5244 u86 86),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2173,(R Z5592 u100 100),Z2173,Z2173⟩,⟨(R u57 Z3033 57),Z6434,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4826 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1424,(R Z5330 u93 93),Z1424,Z1424⟩,⟨Z2344,(R Z5687 u100 100),Z2344,Z2344⟩,⟨Z3422,Z6760,Z3422,Z3422⟩⟩,⟨⟨Z550,(R Z4936 u86 86),Z550,Z550⟩,⟨(R u65 Z1692 65),(R Z5428 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2570,(R Z5791 u107 107),Z2570,Z2570⟩,⟨Z3757,(R Z6961 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z821 1),(R Z5025 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1909,(R Z5517 u93 93),Z1909,Z1909⟩,⟨Z2825,Z5978,Z2825,Z2825⟩,⟨(R Z4192 u86 86),Z7272,(R Z4192 u86 86),(R Z4192 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4746,Z7686,(R u65 Z62 65)⟩,⟨(R u84 Z1225 84),(R Z5260 u86 86),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2208,(R Z5619 u107 107),Z2208,Z2208⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6502,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4847 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1440 84),Z5348,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2404,(R Z5707 u100 100),Z2404,Z2404⟩,⟨Z3475,Z6797,Z3475,Z3475⟩⟩,⟨⟨(R Z595 u80 80),(R Z4957 u107 107),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1736,(R Z5448 u100 100),Z1736,Z1736⟩,⟨Z2632,(R Z5810 u107 107),Z2632,Z2632⟩,⟨Z3805,Z7046,Z3805,Z3805⟩⟩,⟨⟨(R u84 Z894 84),(R Z5193 u86 86),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1959,(R (R Z5533 u93 93) u107 107),Z1959,Z1959⟩,⟨Z2865,Z6068,Z2865,Z2865⟩,⟨Z4302,(R Z7361 u28 28),Z4302,Z4302⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4783 u86 86),(R Z7747 u28 28),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u30 Z1305 30),(R Z5285 u86 86),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2252,(R Z5653 u100 100),Z2252,Z2252⟩,⟨Z3255,Z6572,Z3255,Z3255⟩⟩,⟨⟨Z477,(R Z4873 u107 107),Z477,Z477⟩,⟨Z1553,Z5376,Z1553,Z1553⟩,⟨Z2451,Z5743,Z2451,Z2451⟩,⟨Z3644,Z6838,Z3644,Z3644⟩⟩,⟨⟨Z652,(R Z4977 u93 93),Z652,Z652⟩,⟨Z1773,(R Z5475 u107 107),Z1773,Z1773⟩,⟨(R u116 Z2697 116),Z5831,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3860,(R Z7133 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5209 u86 86),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z2024 u104 104),(R (R Z5554 u93 93) u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2945 57),Z6224,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4470 u100 100),(R (R Z7452 u28 28) u80 80),(R Z4470 u100 100),(R Z4470 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4610 u107 107),(R Z7568 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u23 Z1038 23),(R (R Z5231 u86 86) u93 93),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R Z2131 u107 107),(R Z5578 u93 93),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6400,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z295,Z4810,Z7793,Z295⟩,⟨Z1384,(R Z5315 u100 100),Z1384,Z1384⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z5674 u100 100) u107 107),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3357,Z6735,Z3357,Z3357⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z4922 u86 86),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1614,Z5407,Z1614,Z1614⟩,⟨(R u57 Z2525 57),Z5779,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3719,Z6884,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z751 71),Z5011,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z5505,Z1871,Z1871⟩,⟨Z2766,Z5861,Z2766,Z2766⟩,⟨Z4028,(R Z7248 u28 28),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4710,Z7639,(R u65 Z34 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5248 u86 86) u100 100),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2183,(R Z5596 u100 100),Z2183,Z2183⟩,⟨(R u121 Z3048 121),Z6448,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4833,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1428 84),(R Z5334 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2377 126),(R Z5691 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R Z6769 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z557,Z4941,Z557,Z557⟩,⟨(R u65 Z1700 65),Z5433,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5795 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3763,(R Z6993 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),Z5036,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1920,(R (R Z5521 u93 93) u100 100),Z1920,Z1920⟩,⟨Z2830,Z5988,Z2830,Z2830⟩,⟨(R Z4216 u86 86),Z7287,(R Z4216 u86 86),(R Z4216 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4768 u86 86),Z7701,(R u65 Z66 65)⟩,⟨Z1235,(R (R Z5268 u86 86) u107 107),Z1235,Z1235⟩,⟨Z2213,Z5626,Z2213,Z2213⟩,⟨(R u126 Z3198 126),Z6524,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z440,Z4856,Z440,Z440⟩,⟨Z1461,(R Z5353 u100 100),Z1461,Z1461⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z5717 u107 107),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3505,Z6809,Z3505,Z3505⟩⟩,⟨⟨Z609,Z4963,Z609,Z609⟩,⟨Z1755,(R Z5452 u100 100),Z1755,Z1755⟩,⟨(R u116 Z2640 116),(R Z5815 u107 107),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3828,(R (R Z7072 u28 28) u80 80),Z3828,Z3828⟩⟩,⟨⟨(R u84 Z906 84),(R Z5197 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1971 u104 104),(R Z5539 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2875 u87 87),Z6120,(R Z2875 u87 87),(R Z2875 u87 87)⟩,⟨Z4350,(R Z7404 u80 80),Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4788,(R Z7753 u28 28),(R u84 Z179 84)⟩,⟨Z1328,(R Z5296 u86 86),Z1328,Z1328⟩,⟨Z2256,(R Z5657 u100 100),Z2256,Z2256⟩,⟨(R Z3259 u128 128),Z6588,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z481,Z4877,Z481,Z481⟩,⟨Z1560,Z5380,Z1560,Z1560⟩,⟨(R u40 Z2459 40),Z5752,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3661,(R Z6842 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z657,Z4988,Z657,Z657⟩,⟨(R (R Z1790 u3 3) u39 39),Z5484,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5835,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3864,Z7154,Z3864,Z3864⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5213 u86 86) u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u40 Z2047 40),(R Z5559 u93 93),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u121 Z2949 121),Z6248,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4490 u100 100),(R Z7470 u80 80),(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4636,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5235 u86 86) u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5584 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),(R Z6410 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4814 u93 93) u100 100),Z7814,(R u71 Z318 71)⟩,⟨Z1389,Z5321,Z1389,Z1389⟩,⟨Z2310,(R (R Z5678 u100 100) u107 107),Z2310,Z2310⟩,⟨Z3375,Z6741,Z3375,Z3375⟩⟩,⟨⟨Z540,(R Z4926 u86 86),Z540,Z540⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5418 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z5783,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,Z6894,Z3733,Z3733⟩⟩,⟨⟨Z777,Z5016,Z777,Z777⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5509 u93 93) u100 100),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2771,Z5868,Z2771,Z2771⟩,⟨Z4040,(R Z7253 u28 28),Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4732,(R Z7649 u28 28),(R u1 Z38 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5252 u86 86) u100 100),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2188,(R Z5608 u107 107),Z2188,Z2188⟩,⟨Z3071,Z6460,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R Z4838 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1432,(R Z5338 u93 93),Z1432,Z1432⟩,⟨(R u126 Z2386 126),(R Z5698 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R (R Z6783 u28 28) u80 80),Z3443,Z3443⟩⟩,⟨⟨Z574,Z4947,Z574,Z574⟩,⟨Z1706,Z5439,Z1706,Z1706⟩,⟨Z2593,(R Z5799 u107 107),Z2593,Z2593⟩,⟨Z3780,(R Z6998 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),Z5041,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R (R Z5525 u93 93) u100 100),Z1924,Z1924⟩,⟨(R u23 Z2838 23),Z5998,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨(R Z4236 u86 86),(R Z7322 u28 28),(R Z4236 u86 86),(R Z4236 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4774 u86 86),(R Z7735 u28 28),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R Z5275 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,Z5635,Z2244,Z2244⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6538 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z459,Z4862,Z459,Z459⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5361 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2431,(R Z5724 u107 107),Z2431,Z2431⟩,⟨Z3575,Z6815,Z3575,Z3575⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z4967 u93 93) u100 100),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R Z1759 u100 100),Z5463,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2646 116),Z5819,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3833,(R Z7085 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u23 Z928 23),(R Z5201 u86 86),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z1975,(R Z5545 u93 93),Z1975,Z1975⟩,⟨(R u40 Z2888 40),Z6160,(R u40 Z2888 40),(R u40 Z2888 40)⟩,⟨(R Z4380 u93 93),(R Z7427 u80 80),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4793,(R Z7765 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1339 u94 94),(R Z5300 u86 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2260,(R Z5662 u100 100),Z2260,Z2260⟩,⟨Z3317,Z6630,Z3317,Z3317⟩⟩,⟨⟨Z485,Z4886,Z485,Z485⟩,⟨(R u23 Z1571 23),(R Z5384 u107 107),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5758 u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3689,Z6848,Z3689,Z3689⟩⟩,⟨⟨Z683,(R (R Z4993 u100 100) u107 107),Z683,Z683⟩,⟨(R (R Z1816 u100 100) u107 107),Z5488,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2719,Z5841,Z2719,Z2719⟩,⟨Z3880,(R (R Z7192 u28 28) u80 80),Z3880,Z3880⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5218 u86 86),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R Z5566 u93 93),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R u121 Z2954 121),Z6268,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4506 u100 100),Z7508,(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4654,(R Z7593 u28 28),(R u65 Z26 65)⟩,⟨Z1079,(R Z5240 u86 86),Z1079,Z1079⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5588 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6420,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4822 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,Z5326,Z1393,Z1393⟩,⟨Z2332,(R Z5683 u100 100),Z2332,Z2332⟩,⟨Z3413,Z6753,Z3413,Z3413⟩⟩,⟨⟨(R Z545 u107 107),(R Z4932 u86 86),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1663 1),(R (R Z5422 u93 93) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z5787,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3739,Z6925,Z3739,Z3739⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z5020,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1902,(R Z5513 u93 93),Z1902,Z1902⟩,⟨(R u126 Z2809 126),Z5960,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4056 u86 86),Z7259,(R Z4056 u86 86),(R Z4056 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4739 u100 100),Z7656,(R u1 Z42 1)⟩,⟨Z1182,(R (R Z5256 u86 86) u100 100),Z1182,Z1182⟩,⟨Z2200,Z5613,Z2200,Z2200⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6492,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4842 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1436,(R Z5343 u107 107),Z1436,Z1436⟩,⟨(R u126 Z2393 126),(R Z5703 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,(R Z6789 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z587,Z4951,Z587,Z587⟩,⟨Z1726,(R Z5444 u100 100),Z1726,Z1726⟩,⟨Z2605,(R Z5805 u107 107),Z2605,Z2605⟩,⟨Z3787,Z7031,Z3787,Z3787⟩⟩,⟨⟨Z873,Z5050,Z873,Z873⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5529 u93 93) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2856,Z6020,Z2856,Z2856⟩,⟨(R Z4252 u86 86),(R Z7354 u28 28),(R Z4252 u86 86),(R Z4252 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4779 u86 86),(R Z7741 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5281 u86 86) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,Z5646,Z2248,Z2248⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6554 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z470,Z4866,Z470,Z470⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5365,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2443,Z5731,Z2443,Z2443⟩,⟨Z3633,(R Z6829 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z647,(R Z4973 u93 93),Z647,Z647⟩,⟨Z1763,Z5471,Z1763,Z1763⟩,⟨Z2665,Z5825,Z2665,Z2665⟩,⟨Z3840,Z7121,Z3840,Z3840⟩⟩,⟨⟨(R u84 Z947 84),(R Z5205 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2019 71),(R Z5550 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2917 116),Z6188,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R Z4416 u93 93),(R (R Z7446 u28 28) u80 80),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨Z267,Z4798,Z7772,Z267⟩,⟨Z1358,(R Z5306 u86 86),Z1358,Z1358⟩,⟨Z2267,(R Z5666 u100 100),Z2267,Z2267⟩,⟨Z3335,Z6698,Z3335,Z3335⟩⟩,⟨⟨Z489,Z4891,Z489,Z489⟩,⟨Z1598,(R Z5389 u107 107),Z1598,Z1598⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z5768,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3696,Z6856,Z3696,Z3696⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4998 u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u61 61),Z5846,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3884,(R Z7199 u80 80),Z3884,Z3884⟩⟩,⟨⟨(R u84 Z1013 84),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2095 57),(R Z5570 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),(R Z6300 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4526,(R Z7527 u28 28),Z4526,Z4526⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4578,Z7538,(R u1 Z6 1)⟩,⟨Z1023,(R (R Z5228 u86 86) u93 93),Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z5575 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6360,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,Z4806,Z7783,Z288⟩,⟨Z1373,(R Z5312 u86 86),Z1373,Z1373⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5671 u100 100),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3352,Z6720,Z3352,Z3352⟩⟩,⟨⟨Z503,Z4901,Z503,Z503⟩,⟨(R (R Z1605 u87 87) u93 93),Z5396,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u57 Z2512 57),Z5776,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,Z6868,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z746 71),(R Z5003 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1831 40),Z5500,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2757,Z5852,Z2757,Z2757⟩,⟨(R Z4014 u107 107),Z7229,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4670,Z7608,(R u65 Z31 65)⟩,⟨Z1088,(R Z5245 u86 86),Z1088,Z1088⟩,⟨Z2175,(R Z5593 u100 100),Z2175,Z2175⟩,⟨(R u57 Z3034 57),Z6436,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4828,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u84 Z1425 84),(R (R Z5331 u93 93) u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2345,(R Z5688 u100 100),Z2345,Z2345⟩,⟨Z3424,Z6761,Z3424,Z3424⟩⟩,⟨⟨Z551,(R Z4938 u93 93),Z551,Z551⟩,⟨(R u65 Z1694 65),(R Z5429 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5792 u107 107),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3759,(R Z6972 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z823 1),(R Z5026 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1911,(R Z5518 u93 93),Z1911,Z1911⟩,⟨Z2826,Z5980,Z2826,Z2826⟩,⟨(R Z4196 u86 86),Z7274,(R Z4196 u86 86),(R Z4196 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4747,(R Z7688 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1226 84),(R Z5264 u86 86),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2209,(R Z5620 u107 107),Z2209,Z2209⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6506,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4848 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1443,Z5349,Z1443,Z1443⟩,⟨Z2407,Z5713,Z2407,Z2407⟩,⟨Z3489,Z6798,Z3489,Z3489⟩⟩,⟨⟨(R Z597 u80 80),Z4959,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1743,(R Z5449 u100 100),Z1743,Z1743⟩,⟨(R Z2634 u52 52),(R Z5812 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3806,Z7049,Z3806,Z3806⟩⟩,⟨⟨Z899,(R (R Z5194 u86 86) u93 93),Z899,Z899⟩,⟨Z1960,(R Z5535 u93 93),Z1960,Z1960⟩,⟨Z2868,Z6092,Z2868,Z2868⟩,⟨Z4318,Z7380,Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4785 u93 93),(R Z7748 u28 28),(R (R Z163 u3 3) u8 8)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5292 u86 86),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2253,(R (R Z5654 u100 100) u107 107),Z2253,Z2253⟩,⟨Z3256,Z6574,Z3256,Z3256⟩⟩,⟨⟨Z478,(R Z4874 u107 107),Z478,Z478⟩,⟨Z1554,Z5377,Z1554,Z1554⟩,⟨(R Z2452 u107 107),Z5748,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3645,(R Z6839 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z653,(R Z4978 u93 93),Z653,Z653⟩,⟨Z1779,(R Z5476 u107 107),Z1779,Z1779⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5832,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3861,Z7138,Z3861,Z3861⟩⟩,⟨⟨(R u84 Z1001 84),(R (R Z5210 u86 86) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u40 Z2041 40),(R (R Z5555 u93 93) u107 107),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z2946 57),(R Z6236 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4474 u100 100),(R Z7453 u80 80),(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4616 u107 107),Z7572,(R u65 Z19 65)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R Z5232 u86 86) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2136,(R Z5580 u93 93),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6404,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z296 u86 86),Z4811,Z7795,(R Z296 u86 86)⟩,⟨Z1385,Z5316,Z1385,Z1385⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z5675 u100 100) u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3359,Z6737,Z3359,Z3359⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4923 u86 86) u93 93),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1637,Z5409,Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z5780,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,Z6888,Z3722,Z3722⟩⟩,⟨⟨(R Z754 u80 80),(R Z5012 u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1879,Z5506,Z1879,Z1879⟩,⟨Z2767,Z5862,Z2767,Z2767⟩,⟨Z4030,(R Z7249 u28 28),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z35,Z4716,(R Z7645 u28 28),Z35⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2185,(R Z5597 u100 100),Z2185,Z2185⟩,⟨(R u121 Z3055 121),Z6452,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4834,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u84 Z1429 84),(R Z5335 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2380 126),(R Z5692 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z6779 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z561,(R Z4943 u107 107),Z561,Z561⟩,⟨(R u65 Z1701 65),(R Z5434 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5796 u107 107),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3775,(R Z6994 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,(R (R Z5522 u93 93) u100 100),Z1921,Z1921⟩,⟨(R u23 Z2832 23),(R Z5990 u28 28),(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨(R (R Z4220 u86 86) u107 107),Z7291,(R (R Z4220 u86 86) u107 107),(R (R Z4220 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4770 u86 86) u93 93),Z7705,(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),(R Z5270 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z5631,Z2214,Z2214⟩,⟨(R u126 Z3204 126),Z6530,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z452,(R Z4859 u107 107),Z452,Z452⟩,⟨(R Z1473 u61 61),(R (R Z5354 u100 100) u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5718 u107 107),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3564,Z6810,Z3564,Z3564⟩⟩,⟨⟨Z618,Z4964,Z618,Z618⟩,⟨Z1756,(R Z5453 u100 100),Z1756,Z1756⟩,⟨(R u116 Z2642 116),(R Z5816 u107 107),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3829,(R Z7074 u80 80),Z3829,Z3829⟩⟩,⟨⟨Z910,(R Z5198 u86 86),Z910,Z910⟩,⟨(R Z1972 u104 104),(R Z5541 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2876 u87 87),Z6124,(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨Z4358,(R (R Z7413 u28 28) u80 80),Z4358,Z4358⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4789,(R Z7755 u28 28),(R u84 Z184 84)⟩,⟨(R Z1336 u94 94),(R Z5297 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2257,(R Z5658 u100 100),Z2257,Z2257⟩,⟨(R Z3260 u128 128),Z6592,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z482,Z4878,Z482,Z482⟩,⟨(R u23 Z1564 23),Z5381,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2461,(R Z5754 u107 107),Z2461,Z2461⟩,⟨Z3663,(R Z6844 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z663,Z4990,Z663,Z663⟩,⟨(R (R Z1813 u100 100) u107 107),Z5485,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5836,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3866,Z7155,Z3866,Z3866⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5214 u86 86),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),(R Z5562 u93 93),(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R u121 Z2951 121),Z6252,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4494 u100 100),(R Z7471 u80 80),(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4644,(R Z7589 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z1075 u87 87) u93 93),(R Z5236 u86 86),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5585 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z6412 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4816 u93 93),Z7827,(R u71 Z319 71)⟩,⟨Z1390,Z5322,Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5679 u100 100) u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,Z6744,Z3376,Z3376⟩⟩,⟨⟨(R Z541 u107 107),(R Z4927 u86 86),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5419 u93 93) u100 100),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z5784,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3735,(R Z6907 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z5017,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1898,(R Z5510 u93 93),Z1898,Z1898⟩,⟨(R u126 Z2800 126),Z5869,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4042,(R Z7254 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4734 u86 86),(R Z7651 u28 28),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5253 u86 86) u100 100),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2194,Z5610,Z2194,Z2194⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6468,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4839 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1433,(R Z5339 u93 93),Z1433,Z1433⟩,⟨(R u126 Z2388 126),(R Z5699 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z6785 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z575,Z4948,Z575,Z575⟩,⟨Z1712,Z5440,Z1712,Z1712⟩,⟨(R u116 Z2598 116),(R Z5800 u107 107),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3782,(R Z7000 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z856 65),Z5044,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1925 40),(R (R Z5526 u93 93) u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u23 Z2840 23),Z6004,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨(R Z4240 u86 86),Z7325,(R Z4240 u86 86),(R Z4240 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4775 u86 86) u107 107),(R Z7737 u28 28),(R u65 Z71 65)⟩,⟨(R u121 Z1265 121),(R Z5276 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z5638,Z2245,Z2245⟩,⟨Z3211,(R Z6542 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z461,Z4863,Z461,Z461⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5362 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2435,Z5725,Z2435,Z2435⟩,⟨Z3579,Z6817,Z3579,Z3579⟩⟩,⟨⟨Z629,(R Z4969 u93 93),Z629,Z629⟩,⟨(R Z1760 u100 100),Z5466,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2647 116),Z5820,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3835,Z7088,Z3835,Z3835⟩⟩,⟨⟨(R u23 Z935 23),(R Z5202 u86 86),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R Z1976 u104 104),(R Z5547 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6172,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4396 u93 93),(R Z7437 u80 80),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4794,(R Z7767 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1340 u94 94),(R Z5301 u86 86),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2261,(R (R Z5663 u100 100) u107 107),Z2261,Z2261⟩,⟨Z3319,Z6632,Z3319,Z3319⟩⟩,⟨⟨Z486,Z4887,Z486,Z486⟩,⟨Z1585,(R Z5385 u107 107),Z1585,Z1585⟩,⟨Z2481,(R Z5759 u107 107),Z2481,Z2481⟩,⟨Z3690,Z6849,Z3690,Z3690⟩⟩,⟨⟨Z696,(R Z4995 u100 100),Z696,Z696⟩,⟨(R Z1817 u107 107),Z5491,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2731,Z5842,Z2731,Z2731⟩,⟨Z3881,(R Z7194 u80 80),Z3881,Z3881⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5219 u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2083,(R Z5567 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z6272,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4510 u100 100),Z7518,(R Z4510 u100 100),(R Z4510 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4658,(R Z7594 u28 28),(R u65 Z27 65)⟩,⟨(R u30 Z1081 30),(R Z5241 u86 86),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2164,(R (R Z5589 u100 100) u107 107),Z2164,Z2164⟩,⟨(R u57 Z3030 57),Z6422,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4823 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1421,(R Z5327 u93 93),Z1421,Z1421⟩,⟨Z2334,(R Z5684 u100 100),Z2334,Z2334⟩,⟨Z3415,(R Z6754 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z546,(R Z4933 u86 86),Z546,Z546⟩,⟨(R u1 Z1666 1),(R Z5425 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z5788,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3750,(R (R Z6936 u28 28) u80 80),Z3750,Z3750⟩⟩,⟨⟨(R Z784 u8 8),(R Z5022 u107 107),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨Z1903,(R Z5514 u93 93),Z1903,Z1903⟩,⟨(R u126 Z2812 126),Z5964,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4068 u93 93),Z7264,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4741,Z7657,(R u1 Z43 1)⟩,⟨(R u23 Z1184 23),(R (R Z5257 u86 86) u100 100),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z2202,Z5614,Z2202,Z2202⟩,⟨(R u116 Z3105 116),(R Z6494 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4843 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1437 84),Z5344,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2394 126),(R Z5704 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3470,Z6793,Z3470,Z3470⟩⟩,⟨⟨Z588,(R Z4952 u93 93),Z588,Z588⟩,⟨Z1729,(R (R Z5445 u100 100) u107 107),Z1729,Z1729⟩,⟨Z2611,(R Z5806 u107 107),Z2611,Z2611⟩,⟨Z3789,Z7037,Z3789,Z3789⟩⟩,⟨⟨Z882,Z5054,Z882,Z882⟩,⟨Z1955,(R (R Z5530 u93 93) u100 100),Z1955,Z1955⟩,⟨Z2859,Z6052,Z2859,Z2859⟩,⟨(R Z4260 u93 93),(R Z7355 u28 28),(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4780 u86 86),(R Z7742 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5282 u86 86) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,Z5649,Z2249,Z2249⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6556 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z472,Z4867,Z472,Z472⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5372,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2448 u107 107),Z5736,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3635,Z6831,Z3635,Z3635⟩⟩,⟨⟨(R Z649 u93 93),(R Z4974 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1764 u100 100),Z5472,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2693 116),Z5827,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3854,(R Z7128 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u84 Z952 84),(R Z5206 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2021 71),(R (R Z5551 u93 93) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6192,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4422 u100 100),(R (R Z7447 u28 28) u80 80),(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4799 u93 93),Z7773,(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1363 u28 28),(R Z5307 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,(R Z5667 u100 100),Z2280,Z2280⟩,⟨Z3337,Z6708,Z3337,Z3337⟩⟩,⟨⟨Z490,Z4893,Z490,Z490⟩,⟨(R (R Z1600 u87 87) u93 93),Z5390,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5770,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3707,Z6859,Z3707,Z3707⟩⟩,⟨⟨(R Z703 u94 94),(R Z4999 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u40 Z1823 40),Z5495,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5848,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3885,(R Z7205 u28 28),Z3885,Z3885⟩⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5224 u86 86) u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u57 Z2097 57),(R Z5571 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2959 121),(R Z6304 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4528,(R Z7528 u28 28),Z4528,Z4528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4594 u107 107),Z7539,(R u1 Z7 1)⟩,⟨(R u23 Z1027 23),(R (R Z5229 u86 86) u93 93),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u121 Z2126 121),(R Z5576 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),(R Z6364 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z291,Z4807,Z7784,Z291⟩,⟨Z1378,(R Z5313 u93 93),Z1378,Z1378⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z5672 u100 100) u107 107),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3353,(R Z6721 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4903,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1606,Z5401,Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z5777,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,Z6878,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z748 71),Z5009,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,Z5502,Z1833,Z1833⟩,⟨Z2758,Z5854,Z2758,Z2758⟩,⟨Z4022,Z7232,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4672,Z7614,(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5246 u86 86),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2177,(R Z5594 u100 100),Z2177,Z2177⟩,⟨(R u121 Z3045 121),Z6440,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4829 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1426,(R Z5332 u93 93),Z1426,Z1426⟩,⟨Z2346,(R Z5689 u100 100),Z2346,Z2346⟩,⟨Z3425,(R Z6764 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z553,Z4939,Z553,Z553⟩,⟨(R u65 Z1695 65),(R Z5431 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5793 u107 107),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3760,Z6978,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z843 65),(R Z5027 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,(R Z5519 u93 93),Z1914,Z1914⟩,⟨Z2827,Z5984,Z2827,Z2827⟩,⟨(R (R Z4200 u86 86) u93 93),Z7275,(R (R Z4200 u86 86) u93 93),(R (R Z4200 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4748,(R Z7693 u28 28),(R u65 Z64 65)⟩,⟨Z1228,(R Z5265 u86 86),Z1228,Z1228⟩,⟨Z2210,(R Z5621 u107 107),Z2210,Z2210⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6508,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4849,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1450 30),Z5351,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2413,Z5714,Z2413,Z2413⟩,⟨Z3495,Z6807,Z3495,Z3495⟩⟩,⟨⟨(R Z598 u80 80),Z4960,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1744,(R Z5450 u100 100),Z1744,Z1744⟩,⟨(R Z2635 u52 52),(R Z5813 u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3823,(R Z7058 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u84 Z904 84),(R Z5195 u86 86),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1968,(R Z5537 u93 93),Z1968,Z1968⟩,⟨(R Z2873 u87 87),Z6104,(R Z2873 u87 87),(R Z2873 u87 87)⟩,⟨(R Z4322 u100 100),Z7392,(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4786,(R Z7750 u28 28),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1317,(R Z5294 u86 86),Z1317,Z1317⟩,⟨Z2254,(R Z5655 u100 100),Z2254,Z2254⟩,⟨Z3257,Z6576,Z3257,Z3257⟩⟩,⟨⟨Z479,(R Z4875 u107 107),Z479,Z479⟩,⟨(R u23 Z1555 23),Z5378,(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R Z2453 u107 107),Z5750,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3647,(R Z6840 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z654,(R Z4979 u100 100),Z654,Z654⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5479 u107 107),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5833,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3862,Z7145,Z3862,Z3862⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5211 u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u40 Z2042 40),(R (R Z5557 u93 93) u107 107),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z2947 57),Z6240,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4478 u100 100) u107 107),(R Z7461 u80 80),(R (R Z4478 u100 100) u107 107),(R (R Z4478 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4622,(R Z7578 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R Z5233 u86 86) u93 93),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2145,(R Z5581 u93 93),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6406,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z297 u86 86),Z4812,Z7799,(R Z297 u86 86)⟩,⟨Z1386,Z5317,Z1386,Z1386⟩,⟨(R Z2294 u100 100),(R (R Z5676 u100 100) u107 107),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3372,(R Z6738 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z522,(R Z4924 u86 86),Z522,Z522⟩,⟨(R (R Z1653 u80 80) u94 94),Z5411,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2538 121),Z5781,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3729,Z6890,Z3729,Z3729⟩⟩,⟨⟨Z771,Z5014,Z771,Z771⟩,⟨(R (R Z1893 u5 5) u39 39),Z5507,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2769,Z5864,Z2769,Z2769⟩,⟨Z4032,(R Z7250 u28 28),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4722,(R Z7646 u28 28),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5250 u86 86) u100 100),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2186,Z5601,Z2186,Z2186⟩,⟨(R u121 Z3057 121),(R Z6454 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z387,Z4836,Z387,Z387⟩,⟨Z1430,(R Z5336 u93 93),Z1430,Z1430⟩,⟨(R u126 Z2382 126),(R Z5695 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,(R Z6780 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z564,Z4945,Z564,Z564⟩,⟨(R u65 Z1703 65),Z5437,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2587 116),(R Z5797 u107 107),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3776,(R Z6995 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),Z5039,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1922,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1922,Z1922⟩,⟨(R u23 Z2834 23),(R Z5992 u28 28),(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨(R Z4224 u86 86),(R (R Z7297 u28 28) u80 80),(R Z4224 u86 86),(R Z4224 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4771 u86 86),Z7708,(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),(R Z5271 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z5632,Z2242,Z2242⟩,⟨(R u126 Z3205 126),Z6532,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z453,Z4860,Z453,Z453⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5355 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2429,(R Z5722 u107 107),Z2429,Z2429⟩,⟨Z3572,Z6811,Z3572,Z3572⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4965,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1757,(R Z5455 u107 107),Z1757,Z1757⟩,⟨(R u116 Z2644 116),Z5817,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3830,(R Z7075 u80 80),Z3830,Z3830⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5199 u86 86) u107 107),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1973 u104 104),(R (R Z5542 u93 93) u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2877 u87 87),Z6136,(R Z2877 u87 87),(R Z2877 u87 87)⟩,⟨Z4364,(R Z7416 u80 80),Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4790 u107 107),(R Z7756 u28 28),(R Z189 u100 100)⟩,⟨(R Z1337 u94 94),(R Z5298 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2258,(R Z5659 u100 100),Z2258,Z2258⟩,⟨(R Z3261 u128 128),Z6600,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z483,Z4882,Z483,Z483⟩,⟨Z1566,(R Z5382 u107 107),Z1566,Z1566⟩,⟨(R u40 Z2463 40),(R Z5755 u107 107),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3665,(R Z6845 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u30 Z664 30),(R Z4991 u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1814 u100 100),Z5486,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5837,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3868,Z7157,Z3868,Z3868⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5216 u86 86),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R Z5564 u93 93),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R u121 Z2952 121),(R Z6256 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4498 u100 100),(R Z7491 u28 28),(R Z4498 u100 100),(R Z4498 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4648,(R Z7590 u28 28),(R u65 Z24 65)⟩,⟨Z1077,(R Z5237 u86 86),Z1077,Z1077⟩,⟨(R Z2160 u58 58),(R Z5586 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3021 57),Z6416,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4819 u93 93),Z7831,(R u71 Z320 71)⟩,⟨Z1391,Z5323,Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5680 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,Z6751,Z3380,Z3380⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4928 u86 86) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5420 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z5785,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z6909,Z3737,Z3737⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5018,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1899,(R Z5511 u93 93),Z1899,Z1899⟩,⟨(R u126 Z2803 126),Z5871,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z4046,(R Z7256 u28 28),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4737 u93 93),Z7652,(R u1 Z40 1)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5254 u86 86) u100 100),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2196,Z5611,Z2196,Z2196⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6472,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4840 u100 100) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1434 84),(R Z5340 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2390 126),(R Z5701 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R Z6786 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z576,Z4949,Z576,Z576⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨(R u116 Z2599 116),(R Z5801 u107 107),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3784,Z7008,Z3784,Z3784⟩⟩,⟨⟨Z859,Z5045,Z859,Z859⟩,⟨(R u40 Z1928 40),(R (R Z5527 u93 93) u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2852,Z6014,Z2852,Z2852⟩,⟨(R Z4242 u86 86),Z7346,(R Z4242 u86 86),(R Z4242 u86 86)⟩⟩⟩,⟨⟨⟨Z87,(R Z4777 u86 86),(R Z7738 u28 28),Z87⟩,⟨(R u121 Z1270 121),(R (R Z5277 u86 86) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2246,Z5642,Z2246,Z2246⟩,⟨Z3231,(R Z6544 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z462,Z4864,Z462,Z462⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5363,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2437,Z5729,Z2437,Z2437⟩,⟨Z3591,(R Z6819 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z632,(R (R Z4970 u93 93) u107 107),Z632,Z632⟩,⟨(R Z1761 u100 100),Z5468,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2649 116),Z5821,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3837,(R Z7097 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5203 u86 86),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u71 Z2016 71),(R Z5548 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2905 116),(R Z6176 u80 80),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R Z4408 u93 93),(R (R Z7444 u28 28) u80 80),(R Z4408 u93 93),(R Z4408 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4795,Z7769,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R Z5303 u86 86),Z1341,Z1341⟩,⟨Z2262,(R Z5664 u100 100),Z2262,Z2262⟩,⟨Z3321,Z6638,Z3321,Z3321⟩⟩,⟨⟨Z487,Z4888,Z487,Z487⟩,⟨Z1586,(R Z5387 u107 107),Z1586,Z1586⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5760 u107 107),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3691,Z6852,Z3691,Z3691⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4996 u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u40 Z1819 40),Z5492,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2735,Z5844,Z2735,Z2735⟩,⟨Z3882,(R Z7195 u80 80),Z3882,Z3882⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5221 u86 86),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u57 Z2086 57),(R Z5568 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z6284,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4518 u107 107),(R Z7523 u28 28),(R Z4518 u107 107),(R Z4518 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4662,(R Z7596 u28 28),(R u65 Z28 65)⟩,⟨Z1082,(R Z5242 u86 86),Z1082,Z1082⟩,⟨Z2166,(R Z5590 u100 100),Z2166,Z2166⟩,⟨(R u57 Z3031 57),Z6424,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4824 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1422 84),(R (R Z5328 u93 93) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2336,(R Z5685 u100 100),Z2336,Z2336⟩,⟨Z3417,Z6756,Z3417,Z3417⟩⟩,⟨⟨Z547,(R Z4934 u86 86),Z547,Z547⟩,⟨(R u1 Z1672 1),(R Z5426 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R Z5789 u107 107),Z2556,Z2556⟩,⟨Z3753,(R Z6939 u80 80),Z3753,Z3753⟩⟩,⟨⟨Z811,(R Z5023 u107 107),Z811,Z811⟩,⟨Z1905,(R Z5515 u93 93),Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z5968,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4074 u100 100),Z7265,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4742 u107 107),Z7659,(R u1 Z44 1)⟩,⟨(R u23 Z1191 23),(R Z5258 u86 86),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2204,Z5616,Z2204,Z2204⟩,⟨(R u116 Z3117 116),(R Z6496 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4844 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1438 84),Z5345,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,(R Z5705 u100 100),Z2401,Z2401⟩,⟨Z3471,Z6795,Z3471,Z3471⟩⟩,⟨⟨(R Z593 u80 80),(R Z4954 u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1734,(R Z5446 u100 100),Z1734,Z1734⟩,⟨Z2613,(R Z5807 u107 107),Z2613,Z2613⟩,⟨Z3801,(R Z7038 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R Z887 u20 20),Z5055,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1956,(R (R Z5531 u93 93) u100 100),Z1956,Z1956⟩,⟨Z2862,Z6056,Z2862,Z2862⟩,⟨(R Z4266 u100 100),(R Z7358 u28 28),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4781 u86 86),(R Z7744 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1282 u93 93),(R (R Z5283 u86 86) u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2250,Z5650,Z2250,Z2250⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6560 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z473,(R Z4868 u107 107),Z473,Z473⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5373 u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2449 u107 107),Z5737,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3641,Z6832,Z3641,Z3641⟩⟩,⟨⟨(R Z650 u93 93),(R Z4975 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1765,(R Z5473 u107 107),Z1765,Z1765⟩,⟨(R u116 Z2694 116),Z5828,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3858,(R Z7129 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z969 u87 87),(R Z5207 u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),(R (R Z5552 u93 93) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6200,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4442,(R (R Z7449 u28 28) u80 80),Z4442,Z4442⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4800,Z7775,(R (R Z269 u5 5) u8 8)⟩,⟨(R Z1364 u28 28),(R Z5308 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2281,(R Z5668 u100 100),Z2281,Z2281⟩,⟨Z3339,Z6715,Z3339,Z3339⟩⟩,⟨⟨Z491,Z4894,Z491,Z491⟩,⟨(R (R Z1601 u87 87) u93 93),Z5392,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z5771,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3708,Z6860,Z3708,Z3708⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5000 u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u40 Z1825 40),Z5496,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5849,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z3984 u86 86),(R Z7217 u28 28),(R Z3984 u86 86),(R Z3984 u86 86)⟩⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5225 u86 86) u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u57 Z2099 57),(R Z5572 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2960 121),(R Z6316 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4542,(R Z7530 u28 28),Z4542,Z4542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4602 u107 107),Z7549,(R u1 Z16 1)⟩,⟨Z1032,(R (R Z5230 u86 86) u93 93),Z1032,Z1032⟩,⟨(R u121 Z2128 121),(R Z5577 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6368,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z294 u86 86),Z4808,Z7791,(R Z294 u86 86)⟩,⟨Z1379,Z5314,Z1379,Z1379⟩,⟨(R Z2291 u107 107),(R (R Z5673 u100 100) u107 107),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3355,Z6734,Z3355,Z3355⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4921 u86 86),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u30 Z1608 30),Z5402,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2522 57),Z5778,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3718,Z6880,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z749 71),Z5010,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1836 40),Z5504,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2761,Z5860,Z2761,Z2761⟩,⟨Z4026,(R Z7238 u28 28),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4682,Z7637,(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5247 u86 86) u100 100),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2180,(R Z5595 u100 100),Z2180,Z2180⟩,⟨(R u121 Z3046 121),Z6446,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4832,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R Z5333 u93 93),Z1427,Z1427⟩,⟨Z2347,(R Z5690 u100 100),Z2347,Z2347⟩,⟨Z3427,Z6766,Z3427,Z3427⟩⟩,⟨⟨Z555,(R Z4940 u100 100),Z555,Z555⟩,⟨(R u65 Z1698 65),Z5432,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5794 u107 107),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3762,Z6988,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),(R Z5028 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R Z5520 u93 93),Z1919,Z1919⟩,⟨(R u23 Z2829 23),Z5986,(R u23 Z2829 23),(R u23 Z2829 23)⟩,⟨(R (R Z4206 u86 86) u100 100),Z7279,(R (R Z4206 u86 86) u100 100),(R (R Z4206 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4750,(R Z7696 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z1232 u86 86) u87 87),(R Z5267 u86 86),(R (R Z1232 u86 86) u87 87),(R (R Z1232 u86 86) u87 87)⟩,⟨Z2212,(R Z5624 u107 107),Z2212,Z2212⟩,⟨(R u126 Z3197 126),Z6518,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4852,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1455 30),(R Z5352 u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2423 u15 15) u39 39),Z5715,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3503,(R Z6808 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z599,Z4961,Z599,Z599⟩,⟨Z1746,(R Z5451 u100 100),Z1746,Z1746⟩,⟨(R Z2637 u52 52),(R Z5814 u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3827,Z7061,Z3827,Z3827⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5196 u86 86) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1969,(R Z5538 u93 93),Z1969,Z1969⟩,⟨(R Z2874 u87 87),(R Z6112 u80 80),(R Z2874 u87 87),(R Z2874 u87 87)⟩,⟨Z4342,(R (R Z7401 u28 28) u80 80),Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4787 u100 100),(R Z7751 u28 28),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1322,(R Z5295 u86 86),Z1322,Z1322⟩,⟨Z2255,(R Z5656 u100 100),Z2255,Z2255⟩,⟨(R Z3258 u128 128),Z6580,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z480,Z4876,Z480,Z480⟩,⟨Z1557,Z5379,Z1557,Z1557⟩,⟨Z2454,Z5751,Z2454,Z2454⟩,⟨Z3651,(R Z6841 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u30 Z655 30),Z4986,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5480 u107 107),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u116 Z2703 116),Z5834,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3863,Z7152,Z3863,Z3863⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5212 u86 86),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u40 Z2044 40),(R (R Z5558 u93 93) u107 107),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6244,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4486 u100 100),(R Z7465 u80 80),(R Z4486 u100 100),(R Z4486 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4624,Z7582,(R u65 Z21 65)⟩,⟨(R (R (R Z1073 u86 86) u87 87) u93 93),(R (R Z5234 u86 86) u93 93),(R (R (R Z1073 u86 86) u87 87) u93 93),(R (R (R Z1073 u86 86) u87 87) u93 93)⟩,⟨Z2151,(R Z5583 u93 93),Z2151,Z2151⟩,⟨Z3018,Z6408,Z3018,Z3018⟩⟩,⟨⟨(R Z298 u86 86),(R Z4813 u93 93),Z7800,(R Z298 u86 86)⟩,⟨Z1388,(R Z5318 u107 107),Z1388,Z1388⟩,⟨Z2295,(R (R Z5677 u100 100) u107 107),Z2295,Z2295⟩,⟨Z3373,Z6740,Z3373,Z3373⟩⟩,⟨⟨Z525,(R (R Z4925 u86 86) u100 100),Z525,Z525⟩,⟨(R (R Z1654 u94 94) u128 128),Z5417,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z5782,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3732,(R Z6891 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z774,Z5015,Z774,Z774⟩,⟨(R (R Z1894 u5 5) u39 39),Z5508,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2770,Z5866,Z2770,Z2770⟩,⟨Z4038,(R Z7251 u28 28),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4724,(R Z7648 u28 28),(R u1 Z37 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5251 u86 86) u100 100),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2187,Z5605,Z2187,Z2187⟩,⟨(R u121 Z3059 121),(R Z6456 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4837,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1431 84),(R Z5337 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2384 126),(R Z5697 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R Z6782 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z570 u28 28),Z4946,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1704 65),Z5438,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2589 116),(R Z5798 u107 107),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3778,(R Z6997 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),Z5040,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,(R (R Z5524 u93 93) u100 100),Z1923,Z1923⟩,⟨Z2836,Z5996,Z2836,Z2836⟩,⟨(R Z4228 u86 86),(R Z7300 u80 80),(R Z4228 u86 86),(R Z4228 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4772 u86 86) u100 100),Z7714,(R u65 Z69 65)⟩,⟨(R u57 Z1244 57),(R Z5273 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2243,Z5634,Z2243,Z2243⟩,⟨(R u126 Z3207 126),(R Z6536 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z456,Z4861,Z456,Z456⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5356 u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2430,(R Z5723 u107 107),Z2430,Z2430⟩,⟨Z3574,Z6814,Z3574,Z3574⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z4966 u93 93),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1758,Z5462,Z1758,Z1758⟩,⟨(R u116 Z2645 116),Z5818,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3831,(R Z7078 u80 80),Z3831,Z3831⟩⟩,⟨⟨Z917,(R Z5200 u86 86),Z917,Z917⟩,⟨(R Z1974 u104 104),(R Z5544 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2878,Z6142,Z2878,Z2878⟩,⟨(R (R Z4374 u93 93) u100 100),(R Z7419 u80 80),(R (R Z4374 u93 93) u100 100),(R (R Z4374 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4792,(R Z7763 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1338,(R Z5299 u86 86),Z1338,Z1338⟩,⟨Z2259,(R Z5661 u100 100),Z2259,Z2259⟩,⟨Z3263,Z6602,Z3263,Z3263⟩⟩,⟨⟨Z484,Z4883,Z484,Z484⟩,⟨(R u23 Z1568 23),(R Z5383 u107 107),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u40 Z2472 40),(R Z5757 u107 107),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3672,(R Z6847 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u30 Z666 30),(R Z4992 u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5487,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5839,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3875,(R Z7178 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5217 u86 86),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),(R Z5565 u93 93),(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨(R u121 Z2953 121),Z6260,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4502 u100 100),(R Z7502 u28 28),(R Z4502 u100 100),(R Z4502 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4650,(R Z7591 u28 28),(R u65 Z25 65)⟩,⟨(R u30 Z1078 30),(R (R Z5238 u86 86) u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5587 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6418,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4820 u93 93),Z7850,(R u71 Z322 71)⟩,⟨Z1392,Z5324,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5682 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3412,Z6752,Z3412,Z3412⟩⟩,⟨⟨(R Z544 u107 107),(R Z4931 u86 86),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1659,(R Z5421 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z5786,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,(R Z6922 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z5019,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1900,(R (R Z5512 u93 93) u107 107),Z1900,Z1900⟩,⟨(R u126 Z2806 126),Z5872,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4048,Z7258,Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4738,Z7654,(R u1 Z41 1)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5255 u86 86) u100 100),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2198,Z5612,Z2198,Z2198⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6484,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4841 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1435 84),Z5342,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2391 126),(R Z5702 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3449,(R Z6787 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z581,Z4950,Z581,Z581⟩,⟨Z1724,(R Z5443 u100 100),Z1724,Z1724⟩,⟨(R u116 Z2602 116),(R Z5804 u107 107),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3786,Z7019,Z3786,Z3786⟩⟩,⟨⟨Z864,Z5048,Z864,Z864⟩,⟨(R u40 Z1937 40),(R (R Z5528 u93 93) u100 100),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2853,Z6016,Z2853,Z2853⟩,⟨(R Z4248 u86 86),(R Z7353 u28 28),(R Z4248 u86 86),(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4778 u86 86),(R Z7740 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1271 121),(R (R Z5279 u86 86) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,Z5643,Z2247,Z2247⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6548 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z469,Z4865,Z469,Z469⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5364 u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2441,Z5730,Z2441,Z2441⟩,⟨Z3613,Z6820,Z3613,Z3613⟩⟩,⟨⟨(R Z646 u93 93),(R Z4972 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1762 u100 100),Z5470,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2658,Z5822,Z2658,Z2658⟩,⟨Z3839,Z7100,Z3839,Z3839⟩⟩,⟨⟨(R u84 Z945 84),(R Z5204 u86 86),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2018 71),(R Z5549 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2911 116),Z6184,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R Z4412 u93 93),(R (R Z7445 u28 28) u80 80),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨Z247,Z4796,Z7770,Z247⟩,⟨Z1355,(R Z5304 u86 86),Z1355,Z1355⟩,⟨Z2264,(R Z5665 u100 100),Z2264,Z2264⟩,⟨Z3333,Z6672,Z3333,Z3333⟩⟩,⟨⟨Z488,Z4889,Z488,Z488⟩,⟨Z1589,(R Z5388 u107 107),Z1589,Z1589⟩,⟨(R (R Z2503 u80 80) u128 128),Z5765,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3692,Z6855,Z3692,Z3692⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4997 u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1820,Z5493,Z1820,Z1820⟩,⟨Z2738,Z5845,Z2738,Z2738⟩,⟨Z3883,(R Z7198 u80 80),Z3883,Z3883⟩⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5222 u86 86) u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u57 Z2089 57),(R Z5569 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z6292,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4524,(R Z7525 u28 28),Z4524,Z4524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4666,Z7597,(R u65 Z29 65)⟩,⟨(R u30 Z1084 30),(R Z5243 u86 86),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2171,(R Z5591 u100 100),Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z6428,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4825 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1423,(R Z5329 u93 93),Z1423,Z1423⟩,⟨Z2342,(R Z5686 u100 100),Z2342,Z2342⟩,⟨Z3420,Z6757,Z3420,Z3420⟩⟩,⟨⟨Z548,(R Z4935 u86 86),Z548,Z548⟩,⟨(R u65 Z1689 65),(R Z5427 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z5790 u107 107),Z2560,Z2560⟩,⟨Z3756,Z6955,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z814 1),(R Z5024 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1908,(R Z5516 u93 93),Z1908,Z1908⟩,⟨(R Z2821 u86 86),(R Z5972 u80 80),(R Z2821 u86 86),(R Z2821 u86 86)⟩,⟨Z4094,Z7268,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4745,Z7672,(R u1 Z45 1)⟩,⟨Z1197,(R (R Z5259 u86 86) u107 107),Z1197,Z1197⟩,⟨Z2207,(R Z5618 u107 107),Z2207,Z2207⟩,⟨(R Z3120 u128 128),Z6500,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4846 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1439,Z5347,Z1439,Z1439⟩,⟨Z2402,(R Z5706 u100 100),Z2402,Z2402⟩,⟨Z3472,(R Z6796 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z594 u80 80),Z4956,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1735,(R Z5447 u100 100),Z1735,Z1735⟩,⟨Z2626,(R Z5808 u107 107),Z2626,Z2626⟩,⟨Z3803,(R Z7043 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u84 Z892 84),Z5056,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1957,(R Z5532 u93 93),Z1957,Z1957⟩,⟨Z2863,(R Z6064 u28 28),Z2863,Z2863⟩,⟨Z4286,(R Z7359 u28 28),Z4286,Z4286⟩⟩⟩,⟨⟨⟨Z141,(R Z4782 u86 86),(R Z7745 u28 28),Z141⟩,⟨Z1288,(R (R Z5284 u86 86) u107 107),Z1288,Z1288⟩,⟨Z2251,Z5652,Z2251,Z2251⟩,⟨Z3254,(R Z6568 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z476,(R Z4869 u107 107),Z476,Z476⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5375,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2450 u107 107),Z5741,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3642,Z6835,Z3642,Z3642⟩⟩,⟨⟨(R Z651 u93 93),(R Z4976 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1767,(R Z5474 u107 107),Z1767,Z1767⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5829,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3859,(R Z7130 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z5208 u86 86) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2023 71),(R (R Z5553 u93 93) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6212,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4458,(R (R Z7450 u28 28) u80 80),Z4458,Z4458⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4801 u100 100),Z7778,(R (R Z270 u5 5) u8 8)⟩,⟨(R Z1365 u28 28),(R Z5309 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2284,(R Z5669 u100 100),Z2284,Z2284⟩,⟨Z3341,(R Z6716 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z492,Z4895,Z492,Z492⟩,⟨(R (R Z1603 u87 87) u93 93),Z5394,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2507,Z5772,Z2507,Z2507⟩,⟨Z3710,Z6865,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z742 71),(R Z5001 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,Z5497,Z1827,Z1827⟩,⟨Z2746,Z5850,Z2746,Z2746⟩,⟨(R Z4002 u100 100),Z7223,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5226 u86 86) u93 93) u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u121 Z2115 121),(R Z5573 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6328 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4548,Z7532,Z4548,Z4548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32389 ok32389)
