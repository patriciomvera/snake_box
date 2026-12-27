import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33566 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117653515730955) (lf 7453178242589612261398) (lf 155653)) (node (lf 125906229436579) (lf 7822194192156302082076) (lf 114362363281476) (lf 125906229436579)) (node (lf 113813212455107) (lf 8486466149786613104704) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 138003608223800) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 105562444922938) (lf 882790193923620890) (lf 1155211)) (node (lf 103915728511117) (lf 7527091331768779194412) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573325) (lf 14228111444) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264484920) (lf 84671522357256) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12013756563) (lf 15033491552) (lf 1044942872669356064) (lf 12013756563)) (node (lf 65424767508503) (lf 8043744285419708792884) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 137997836353544) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 6125012663782550487052) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 963870381587218456) (lf 8560081977201117233194) (lf 18143888236565)) (node (lf 106115691421873) (lf 8634112154473037873206) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 1130507970409906202) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 6125012668180596998164) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 810733704162213916) (lf 7010501420816051503126) (lf 1335435)) (node (lf 12282290339) (lf 7527091322972686172188) (lf 8560289163674697580624) (lf 12282290339)) (node (lf 44535388921925) (lf 9150639008433912496192) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 16846225512) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 12885426183) (lf 909811792090693658) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 7896125292435443646508) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 1053959969005453398) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 91268592222216) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136348821) (lf 128651921178730) (lf 7453250307880231714852) (lf 117110136348821)) (node (lf 35737953558581) (lf 1053941277307781172) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 137998104789004) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 7453223273088327909388) (lf 3260715) (lf 3260715))) (node (node (lf 8117414155484147122316) (lf 1035933474257109016) (lf 11811618864) (lf 8117414155484147122316)) (node (lf 46734412128323) (lf 1053947873035026490) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474179749) (lf 138001460477984) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 999880487445200916) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 954857688331354156) (lf 8191147084731138834454) (lf 9463472261)) (node (lf 127555161342116) (lf 864776898818342940) (lf 127555161342116) (lf 127555161342116)) (node (lf 121510062301325) (lf 1008916276150272072) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056419) (lf 7010393326728413020168) (lf 2056419) (lf 2056419))) (node (node (lf 1695879) (lf 954875280517398604) (lf 90163711868960) (lf 1695879)) (node (lf 1466419) (lf 136350985551916) (lf 1466419) (lf 1466419)) (node (lf 186922681532436) (lf 128657491050586) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178761) (lf 104462731952136) (lf 3178761) (lf 3178761))) (node (node (lf 117657878806662) (lf 981870486713761816) (lf 104464611000356) (lf 117657878806662)) (node (lf 1414164371814629418) (lf 7527136373262611120182) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 1130496974890811412) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359031) (lf 882782497342423052) (lf 3359031) (lf 3359031))) (node (node (lf 35736342700049) (lf 14227767320) (lf 999903577189630008) (lf 35736342700049)) (node (lf 117111747289221) (lf 116556688949306) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1130500274633703462) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 7453277320681902964756) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 963869282075574283) (lf 107762206408726) (lf 1237127)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 126457528238156) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 8781316786604770230280) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 981902375839809622) (lf 104457765847072) (lf 14026940557)) (node (lf 1387139475112869908) (lf 7822284277342989189172) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1108007568553951382) (lf 136354743648356) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195157) (lf 5534689831825006821388) (lf 3195157) (lf 3195157))) (node (node (lf 50029725442067) (lf 11543085080) (lf 1071947978161717286) (lf 50029725442067)) (node (lf 69823216705567) (lf 918834387998048310) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510223393) (lf 1130500273559961622) (lf 6510223393) (lf 6510223393)) (node (lf 3277119) (lf 8191264172823892541452) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 1053967664244621336) (lf 1071967769371164728) (lf 11476983971)) (node (lf 15638012101) (lf 128651317035066) (lf 15638012101) (lf 15638012101)) (node (lf 1630363545429098570) (lf 1130531061228175402) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 85763786211339) (lf 8191237155624174780436) (lf 85763786211339) (lf 85763786211339))))) (node (node (node (node (lf 548883) (lf 123154362794008) (lf 82467130441750) (lf 548883)) (node (lf 12148056197) (lf 8412490002516081475612) (lf 8560289157077627813956) (lf 12148056197)) (node (lf 129206375243971) (lf 119859653066816) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076833871) (lf 1130514569895690302) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155085) (lf 123151745236999) (lf 90170288537626) (lf 1155085)) (node (lf 6936768500368374268044) (lf 864785690750566444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556881) (lf 9150566962934502342742) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056411) (lf 855758700152094728) (lf 2056411) (lf 2056411))) (node (node (lf 29139004497941) (lf 123154631475296) (lf 15570108448) (lf 29139004497941)) (node (lf 105015642841255) (lf 8265123228703135580212) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275482) (lf 1130500272620437512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178789) (lf 7231817308207136849932) (lf 3178789) (lf 3178789))) (node (node (lf 1279039888305635348) (lf 12214255640) (lf 999892582073303082) (lf 1279039888305635348)) (node (lf 12953567408) (lf 9150639002936354357302) (lf 12953567408) (lf 12953567408)) (node (lf 1876069) (lf 1103492969715548186) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 7231817312605183361044) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 918820090991050763) (lf 91269531746326) (lf 1597603)) (node (lf 8486322024707295297670) (lf 819740902544556060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104516) (lf 1116998269160849472) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811059) (lf 1103509465611436106) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 105562445430848) (lf 104463939911706) (lf 139275)) (node (lf 8781505959783715651750) (lf 9150539918246993887276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 8412724223781565628506) (lf 14295916691) (lf 14295916691)) (node (lf 991329) (lf 93467615510536) (lf 991329) (lf 991329))) (node (node (lf 954862087519248530) (lf 16644137080) (lf 7453277329477995986980) (lf 954862087519248530)) (node (lf 66524816023607) (lf 900819985864540214) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832804045) (lf 1130500272888872972) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 7231871351402665394188) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 918844280247222296) (lf 1044931877552980016) (lf 4228128799)) (node (lf 46734143692805) (lf 13422362682) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003056068993060733092) (lf 138003608223776) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457381) (lf 7231862348601457147924) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 1008900883859898412) (lf 909809593067438102) (lf 10000375941)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1026930674659786824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 7674476113383164837896) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 13690830859) (lf 1071946878649925664) (lf 1140957193)) (node (lf 3959840803) (lf 7379517383576880857140) (lf 3959840803) (lf 3959840803)) (node (lf 14832803989) (lf 125359358771296) (lf 14832803989) (lf 14832803989)) (node (lf 3293449) (lf 7453367386077380771848) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 10469212184) (lf 114360215797796) (lf 13745439023113)) (node (lf 12953559221) (lf 8412580088802280210486) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195727) (lf 1130507970007253012) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211577) (lf 999876089398886412) (lf 3211577) (lf 3211577))) (node (node (lf 87046200935750735069642768) (lf 1008923970718318616) (lf 909834881834975288) (lf 87046200935750735069642768)) (node (lf 7822338331541218279556) (lf 1008926169741606970) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738633) (lf 1130514568285077542) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506547) (lf 882786895388934164) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9739988966106397196292) (lf 98965375664180) (lf 114359276273686) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 1035913684658733084) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1117004866230616140) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 6272568599774962565128) (lf 7986798647) (lf 7986798647))) (node (node (lf 936845489248239752) (lf 1117010364661170262) (lf 114354578456608) (lf 936845489248239752)) (node (lf 99517816152213) (lf 105565196386356) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255881) (lf 1053968765098475622) (lf 15101255881) (lf 15101255881)) (node (lf 3277079) (lf 7010429357724455305228) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 900818886352863256) (lf 8560145025396877279270) (lf 85231410240267290920763402)) (node (lf 105565935550638) (lf 954863185017077814) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859683) (lf 16845553686) (lf 1859683) (lf 1859683)) (node (lf 3457347) (lf 675621310113693716) (lf 3457347) (lf 3457347))) (node (node (lf 15235113123) (lf 1053968763756265496) (lf 1071978764487606328) (lf 15235113123)) (node (lf 14027399305) (lf 7527172407557188288576) (lf 14027399305) (lf 14027399305)) (node (lf 131407546245323) (lf 16845766704) (lf 131407546245323) (lf 131407546245323)) (node (lf 98965106622488) (lf 7674755343157132083220) (lf 98965106622488) (lf 98965106622488))))) (node (node (node (node (lf 1138821) (lf 196619) (lf 909809593067241494) (lf 1138821)) (node (lf 125905692565637) (lf 6715425576528734748700) (lf 130855440597066) (lf 125905692565637)) (node (lf 129207314800843) (lf 1008911878103760960) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 1130534361105285182) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81000834017446539126980612) (lf 128652189450298) (lf 7453232287984164061210) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 94566456180780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 941365585509941392) (lf 9150593984532266614870) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007229) (lf 999873890375434248) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122309) (lf 1117018061242564708) (lf 999913472794427424) (lf 46732801122309)) (node (lf 135802505322647) (lf 1008905281033994292) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675210) (lf 16845438984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 765688905285763084) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186389) (lf 116553870163992) (lf 104465013653546) (lf 103914386186389)) (node (lf 11880144581317376901187) (lf 1116992771602710582) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1603338648727339044) (lf 1130531060154433562) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424599) (lf 8781343814799604269076) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 981870486713761803) (lf 6494019608349008805910) (lf 1409359877)) (node (lf 11879637129) (lf 981870486714007580) (lf 11879637129) (lf 11879637129)) (node (lf 121510062301387) (lf 9150539933640156676168) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056437) (lf 1130531064717836382) (lf 2056437) (lf 2056437))) (node (node (lf 9961593097067841011718) (lf 981894679258415176) (lf 111061009776666) (lf 9961593097067841011718)) (node (lf 167129056116752) (lf 119858310889516) (lf 167129056116752) (lf 167129056116752)) (node (lf 14698569923) (lf 1008926171754922074) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 855758700152291336) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 136348502573176) (lf 882795691481956388) (lf 1237015)) (node (lf 66524279119897) (lf 981884780365168694) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332690034775) (lf 1130517865075179532) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 765688906225369100) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 1053952271081603096) (lf 7453340386469849055280) (lf 6375596059)) (node (lf 117111747289283) (lf 1008918473160097850) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 1130500274499485732) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359083) (lf 7453232284685629177876) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 11543863340) (lf 1071939182068695062) (lf 13221666949)) (node (lf 10994736881380184383498) (lf 954848891365916700) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8707854107422429315212) (lf 136352864600136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007269) (lf 666607515399782408) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 981901276328181844) (lf 855777391849848864) (lf 2214731785)) (node (lf 12148170899) (lf 8412535051706494795828) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 128657893703776) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 114358336749576) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301641) (lf 819749693805658136) (lf 7453250308979743342630) (lf 31337759301641)) (node (lf 12685058205) (lf 9150449851752004452406) (lf 12685058205) (lf 12685058205)) (node (lf 123160269373654) (lf 1130517865612050452) (lf 123160269373654) (lf 123160269373654)) (node (lf 3359035) (lf 7453340366678639755276) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 1008926169741606936) (lf 13556596792) (lf 1335331)) (node (lf 8412670172896167501956) (lf 123153758814266) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16712016103) (lf 1130500274902138922) (lf 16712016103) (lf 16712016103)) (node (lf 3408249) (lf 999880487445397524) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9731907717) (lf 981884783653765174) (lf 7674755344256643710998) (lf 9731907717)) (node (lf 1351106279510409228) (lf 10470015004) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 82472499068936) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1026940571136852058) (lf 882809985133166624) (lf 1812127763)) (node (lf 1098977826827436180) (lf 109963242962996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950549) (lf 136355146301546) (lf 16711950549) (lf 16711950549)) (node (lf 3162395) (lf 6051207673089068548108) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 1053941275965161496) (lf 122056931524646) (lf 85232590957989897410068490)) (node (lf 12819284142) (lf 963870384271835190) (lf 12819284142) (lf 12819284142)) (node (lf 7181492323) (lf 1130525562327777302) (lf 7181492323) (lf 7181492323)) (node (lf 3293515) (lf 7231799298206673846292) (lf 3293515) (lf 3293515))) (node (node (lf 29140078338053) (lf 128651317035032) (lf 114361960628286) (lf 29140078338053)) (node (lf 1663051) (lf 8412616123096857378880) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 1130534360165761072) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 100064886702104) (lf 8781695095570539806740) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 1204359) (lf 9060728856) (lf 6125057705276382412822) (lf 1204359)) (node (lf 1324087979878400006) (lf 9150395794262824747036) (lf 130856782774366) (lf 1324087979878400006)) (node (lf 8634058124478226456714) (lf 8634112159970596012096) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1076488969238724782) (lf 16443375696) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112710479126669) (lf 9329164346) (lf 8781415875692177211418) (lf 112710479126669)) (node (lf 12819243183) (lf 7822320301741961707564) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 126458199326806) (lf 1728595) (lf 1728595)) (node (lf 1126034063100707004) (lf 7231862342004387381256) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117108525670547) (lf 1117019160754192486) (lf 7453232293481722200100) (lf 117108525670547)) (node (lf 1107989974220161174) (lf 8634112153373526245428) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 1130534357481406472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326247) (lf 9395503116) (lf 3326247) (lf 3326247))) (node (node (lf 846763051944411276) (lf 900825483422728216) (lf 7674755355251759988778) (lf 846763051944411276)) (node (lf 14161633475) (lf 963875879145439290) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 138000118136864) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440987) (lf 855765297221861396) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 1053928084040663068) (lf 8191120063133374562326) (lf 2483134469)) (node (lf 15637815461) (lf 7822284264148849655836) (lf 15637815461) (lf 15637815461)) (node (lf 130305886871693) (lf 963880279876485192) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056439) (lf 6051162634893771505672) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 13422362635) (lf 8191264180520473935898) (lf 1695889)) (node (lf 12953460911) (lf 125355869110316) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647172) (lf 1026940570264436826) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293443) (lf 936823494652919816) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279848181766) (lf 819740897712504856) (lf 999889283538419748) (lf 84023517546408279848181766)) (node (lf 11511308769138242404376) (lf 1053942375476838454) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 69825364451415) (lf 1130488178797658132) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 7674611223571009454092) (lf 3424565) (lf 3424565))) (node (node (lf 53328528793625) (lf 1026932871938015256) (lf 882809985133166648) (lf 53328528793625)) (node (lf 125907840344261) (lf 963886874261880890) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071984270166999206) (lf 16845668388) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3506539) (lf 7453250299084138692628) (lf 3506539) (lf 3506539)))) (node (node (node (lf 73735) (lf 864790093830291508) (lf 7674701301061115166742) (lf 73735)) (node (lf 8633859947400709554314) (lf 963856090620674076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 9150548943038434689100) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 7453151213295266594824) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 14228185172) (lf 96760781733920) (lf 5436088337)) (node (lf 1482805) (lf 954862082686664756) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 126459138850916) (lf 14967038163) (lf 14967038163)) (node (lf 3244303) (lf 7674755336560062316552) (lf 3244303) (lf 3244303))) (node (node (lf 31338296188937) (lf 1008900880973791256) (lf 11140530214) (lf 31338296188937)) (node (lf 35738356244535) (lf 7822338321638029361206) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 137998775877654) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 114358605185036) (lf 3506491) (lf 3506491))) (node (node (lf 11208532131) (lf 119855223881752) (lf 15972810808) (lf 11208532131)) (node (lf 57729259970569) (lf 15435874362) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016073) (lf 1103492970789290026) (lf 16712016073) (lf 16712016073)) (node (lf 3219847) (lf 8560145015501272629268) (lf 3219847) (lf 3219847)))) (node (node (node (lf 106507) (lf 1116992772206690358) (lf 747682203089240090) (lf 106507)) (node (lf 95119232770189) (lf 98967589650476) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 126458065109076) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1117028512710705334) (lf 8559964864919107715080) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161191059) (lf 119856096591962) (lf 1044939574134423584) (lf 14161191059)) (node (lf 34638441930791) (lf 8412670159695316156468) (lf 34638441930791) (lf 34638441930791)) (node (lf 136354475983060) (lf 1130480481410842632) (lf 136354475983060) (lf 136354475983060)) (node (lf 3440925) (lf 7453160222693544607756) (lf 3440925) (lf 3440925))) (node (node (lf 119857237680266) (lf 100059450884120) (lf 8560289140584953397286) (lf 119857237680266)) (node (lf 35738356162593) (lf 981884782781349942) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 1130494776270176282) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 8191029990041315360788) (lf 3211601) (lf 3211601))) (node (node (lf 11611185315) (lf 6641602571436743295004) (lf 7674755366246876266558) (lf 11611185315)) (node (lf 58829979607107) (lf 8265060184905422045248) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726117) (lf 2056248) (lf 15906726117) (lf 15906726117)) (node (lf 112155286503435) (lf 6493947550754970746902) (lf 112155286503435) (lf 112155286503435)))))) (node (node (node (node (node (lf 286725) (lf 117657073008664) (lf 7674539171474529533974) (lf 286725)) (node (lf 12148121765) (lf 7895981168451274506268) (lf 122058944790596) (lf 12148121765)) (node (lf 120410416455883) (lf 117660629778496) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 138004279394360) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269899) (lf 109960491499578) (lf 10335027226) (lf 1269899)) (node (lf 130304007577741) (lf 8633895976193365557292) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 8265123247394833252438) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130793) (lf 7453178234893030866952) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161240211) (lf 15033171979) (lf 13556596768) (lf 14161240211)) (node (lf 34638307581975) (lf 8265105214304626065460) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1130493675550572552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 1026920777309929496) (lf 11408965674) (lf 18143888236557)) (node (lf 106115624304816) (lf 126456051843126) (lf 106115624304816) (lf 106115624304816)) (node (lf 15772442819) (lf 1130511268944838682) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 6272586620770541846548) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 85765799510027) (lf 7453223278585886048278) (lf 1597579)) (node (lf 12282355879) (lf 7822239228152575868956) (lf 8781695136252470034526) (lf 12282355879)) (node (lf 44535388921869) (lf 1053947874377547840) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 16846274670) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 12885426187) (lf 936833390257569818) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 8265060173910305767468) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 136353804124246) (lf 14430150867) (lf 14430150867)) (node (lf 1040505) (lf 7453232278088559411208) (lf 1040505) (lf 1040505))) (node (node (lf 117110136283269) (lf 128652189614186) (lf 7674611236765148987428) (lf 117110136283269)) (node (lf 31339772813337) (lf 136351522422836) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305045) (lf 1130493675819008012) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 7674584201973245181964) (lf 3309867) (lf 3309867))) (node (node (lf 990895282651824268) (lf 1053947873035026456) (lf 909823886718599216) (lf 990895282651824268)) (node (lf 46734412161093) (lf 12885426234) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 2056224) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375461) (lf 1044916484389994516) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 963864884028997643) (lf 855766396733685782) (lf 10000343173)) (node (lf 127554490237064) (lf 109961632350236) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306155323533) (lf 8486529204579442917448) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056403) (lf 7231754255613330292744) (lf 2056403) (lf 2056403))) (node (node (lf 1695919) (lf 963882476215304203) (lf 855774093314916384) (lf 1695919)) (node (lf 3691421747) (lf 11543756844) (lf 3691421747) (lf 3691421747)) (node (lf 14295916741) (lf 136354072559706) (lf 14295916741) (lf 14295916741)) (node (lf 3211529) (lf 7453340364479616499720) (lf 3211529) (lf 3211529))) (node (node (lf 963870385950048390) (lf 1026906483658555416) (lf 107763145932836) (lf 963870385950048390)) (node (lf 1414164371814629402) (lf 7822284278442500816950) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424664121374) (lf 1103478675661520916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408183) (lf 9395699724) (lf 3408183) (lf 3408183))) (node (node (lf 53328528744465) (lf 1117009263874179096) (lf 1044939574134423608) (lf 53328528744465)) (node (lf 125907840311429) (lf 981902372551442490) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 137999849816102) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359091) (lf 8191147083631627206676) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 12080021515) (lf 7453367393773962166294) (lf 1368199)) (node (lf 26941055131685) (lf 125354795368476) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 128656551526476) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 5682272789415183171592) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 1008923973335646294) (lf 107756703383584) (lf 11879456905)) (node (lf 1387137825643986964) (lf 7896071253637961613364) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255893) (lf 15301853284) (lf 15101255893) (lf 15101255893)) (node (lf 3293461) (lf 6051198665889813790732) (lf 3293461) (lf 3293461))) (node (node (lf 50031738724379) (lf 94566456066072) (lf 104464745218086) (lf 50031738724379)) (node (lf 11732417495893935570974) (lf 8043735279319965663286) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101321425) (lf 134700241190934) (lf 15101321425) (lf 15101321425)) (node (lf 3309887) (lf 8191291194421656813580) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 15301640216) (lf 999913472794427448) (lf 12013854883)) (node (lf 13490495625) (lf 16643981370) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545429098538) (lf 1130534359763107882) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 85771235328024) (lf 111060607123476) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 548899) (lf 123154631229464) (lf 855766396733489174) (lf 548899)) (node (lf 15369412773) (lf 8486276978811053899804) (lf 114362765934666) (lf 15369412773)) (node (lf 129207314784459) (lf 981890280339488832) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324303) (lf 1130517868430622782) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42334217805837) (lf 123154631229498) (lf 7453223280784909303834) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 981879282807029804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085524113) (lf 981902374967394390) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056429) (lf 9127067656) (lf 2056429) (lf 2056429))) (node (node (lf 46731190542357) (lf 15301927012) (lf 15972810784) (lf 46731190542357)) (node (lf 105015642841239) (lf 119858847760436) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 134699301666824) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 84671790792716) (lf 3227941) (lf 3227941))) (node (node (lf 1279038238836817932) (lf 1116992771199516696) (lf 1044928579018096682) (lf 1279038238836817932)) (node (lf 12953551024) (lf 1053942376819408950) (lf 12953551024) (lf 12953551024)) (node (lf 57731139264581) (lf 1130514567479771162) (lf 57731139264581) (lf 57731139264581)) (node (lf 3539285) (lf 84672327663636) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 954848888546885643) (lf 7453232285785140805654) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 864776894657544220) (lf 11879637157) (lf 11879637157)) (node (lf 1495239061920104460) (lf 112163608428616) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 918844284475113544) (lf 7453340374375221149722) (lf 253969)) (node (lf 1450033) (lf 117659287601196) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 8486511200076538052698) (lf 14698602707) (lf 14698602707)) (node (lf 991297) (lf 7453250292487068925960) (lf 991297) (lf 991297))) (node (node (lf 954862087049461892) (lf 1106046) (lf 7674638258362913259556) (lf 954862087049461892)) (node (lf 66524279136281) (lf 918834384642457654) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832803997) (lf 1130507969470382092) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 7453232280287582666764) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 954873077803057176) (lf 1071953475719856176) (lf 6375612447)) (node (lf 55531042086981) (lf 109959619084346) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 138004682096672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506533) (lf 7453223277486374420500) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 1035922481624170540) (lf 936831191234314262) (lf 11074117765)) (node (lf 58827831877675) (lf 8412670146501176623132) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 8634112164368642523208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 8190984947447971807240) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 13691347020) (lf 91263223513120) (lf 2214731789)) (node (lf 3959840787) (lf 7822239241346715402292) (lf 3959840787) (lf 3959840787)) (node (lf 14295802005) (lf 9150612004428334268512) (lf 14295802005) (lf 14295802005)) (node (lf 3326217) (lf 7674728314962298044424) (lf 3326217) (lf 3326217))) (node (node (lf 31337759301653) (lf 1116978477548142616) (lf 8191291207615796346916) (lf 31337759301653)) (node (lf 12953559213) (lf 8486367065097252634678) (lf 12953559213) (lf 12953559213)) (node (lf 123710025162959) (lf 16845537300) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227961) (lf 1044912086343680012) (lf 3227961) (lf 3227961))) (node (node (lf 87046201075363972919820312) (lf 14362001432) (lf 936856480001851448) (lf 87046201075363972919820312)) (node (lf 8412634141899923931268) (lf 14630469690) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 1130517866820010022) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539315) (lf 9932570644) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740205138888510980100) (lf 100064886734902) (lf 122055857782806) (lf 9740205138888510980100)) (node (lf 11068262641749675245580) (lf 128653330300956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 8043744303011894837332) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 675614714654539784) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 117656804900950) (lf 122052099375136) (lf 1204243)) (node (lf 103915996881045) (lf 864790092957876276) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950551) (lf 136354877866086) (lf 16711950551) (lf 16711950551)) (node (lf 3293463) (lf 81373255860236) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 963869282075574296) (lf 107763280150566) (lf 85232590831888008332066826)) (node (lf 12886466742) (lf 8412679167994082541622) (lf 12886466742) (lf 12886466742)) (node (lf 6913040483) (lf 1103492969447112726) (lf 6913040483) (lf 6913040483)) (node (lf 3408201) (lf 6272568606372032331796) (lf 3408201) (lf 3408201))) (node (node (lf 8338730055520019054755) (lf 15435874328) (lf 1071984262045827128) (lf 8338730055520019054755)) (node (lf 128107132035209) (lf 7822320312737077985344) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411962027) (lf 1130514568956166192) (lf 131407411962027) (lf 131407411962027)) (node (lf 98959536357387) (lf 8560199058696801173524) (lf 98959536357387) (lf 98959536357387))))) (node (node (node (node (lf 1204357) (lf 1138712) (lf 936831191234117654) (lf 1204357)) (node (lf 125906229436549) (lf 7084360458003596869660) (lf 122059750096976) (lf 125906229436549)) (node (lf 129207314768067) (lf 8634103152771341254720) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 16443277380) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81000834017453136398098442) (lf 475147) (lf 8191102050933888303130) (lf 81000834017453136398098442)) (node (lf 8707709976289488437388) (lf 8633941012189639344172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322190992) (lf 8486529212276024311894) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941725) (lf 1044909887320227848) (lf 1941725) (lf 1941725))) (node (node (lf 83417800140907063963435012) (lf 1053968765970890854) (lf 1071984262045827104) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 8634103146174271488052) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 1130514566271811592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 76969572302860) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 475160) (lf 111062083518506) (lf 103914386186381)) (node (lf 13624713411) (lf 900825483422728250) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 1130534358689366042) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 738671705165398036) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 981870490002604060) (lf 765694403783507990) (lf 2483101701)) (node (lf 15637815463) (lf 1053928081825677340) (lf 15637815463) (lf 15637815463)) (node (lf 130306155323595) (lf 8043744296414825070664) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007267) (lf 1130534363252768862) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 1008916276754251848) (lf 114359544709146) (lf 1187979)) (node (lf 167130062790672) (lf 981879285223211052) (lf 167130062790672) (lf 167130062790672)) (node (lf 14698569875) (lf 8486529214475047567450) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 882780298319167496) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 136348771008632) (lf 11006312484) (lf 47832447000599)) (node (lf 66524816023577) (lf 1008906378532044854) (lf 66524816023577) (lf 66524816023577)) (node (lf 69825498701915) (lf 1130525561656688652) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326257) (lf 7010528436916257636364) (lf 3326257) (lf 3326257))) (node (node (lf 4228112407) (lf 13422362648) (lf 7674728336952530599984) (lf 4228112407)) (node (lf 125907840311491) (lf 13690830906) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012188368994) (lf 134701180715044) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3391851) (lf 6494019607249497178132) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 1116987274916986924) (lf 7231979443291280621590) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 8412679153700431380508) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854109071898083468) (lf 13422805064) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007253) (lf 7010429355525432049672) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 1008922874092453972) (lf 909820588183601184) (lf 3288473609)) (node (lf 12282388643) (lf 8633895980591412068404) (lf 12282388643) (lf 12282388643)) (node (lf 1540295950055694418) (lf 136354475212896) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3293453) (lf 122054918258696) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 954857684640038936) (lf 8191120071929467584550) (lf 18143619751945)) (node (lf 12684992669) (lf 864791192469504054) (lf 12684992669) (lf 12684992669)) (node (lf 123160269373646) (lf 1130525562193559572) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391803) (lf 7674728317161321299980) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 1026940568519524376) (lf 13959299128) (lf 2617548835)) (node (lf 1646665) (lf 15301640250) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 138000118251562) (lf 15638257865) (lf 15638257865)) (node (lf 3449251) (lf 1044916484390191124) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490004101) (lf 1035927979182309430) (lf 8191291199919214952470) (lf 13490004101)) (node (lf 97318390292645) (lf 1116978477951549468) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 125358553464916) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 7453160220494521352200) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1053962168901124186) (lf 12751192096) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 112162266251316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711852233) (lf 15704506474) (lf 16711852233) (lf 16711852233)) (node (lf 3195163) (lf 6272568601973985820684) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 12080021528) (lf 7674755353052736733222) (lf 120407060603027)) (node (lf 1581121) (lf 8265123229802647207990) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 1130534358420930582) (lf 6913024067) (lf 6913024067)) (node (lf 3457357) (lf 82473304375316) (lf 3457357) (lf 3457357))) (node (node (lf 55528894341157) (lf 16643981336) (lf 122058542137406) (lf 55528894341157)) (node (lf 50032947060803) (lf 109964048269376) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444023324234301610) (lf 138001460478008) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 105557411430411) (lf 693636808134836246) (lf 105557411430411) (lf 105557411430411))))) (node (node (node (node (lf 1335431) (lf 9329164312) (lf 6272631657866327261206) (lf 1335431)) (node (lf 1324114368157466630) (lf 810733703289798684) (lf 130857453863016) (lf 1324114368157466630)) (node (lf 8634058123378647646346) (lf 126456722931776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407344681134) (lf 16846028880) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 112710479093893) (lf 963875882702389312) (lf 7453277323980437848090) (lf 112710479093893)) (node (lf 16040468655) (lf 109962706092076) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 9150621006130030886998) (lf 5839167571) (lf 5839167571)) (node (lf 8523735135) (lf 90169080578056) (lf 8523735135) (lf 8523735135))) (node (node (lf 117110136283283) (lf 126452897923174) (lf 8191102056431446442020) (lf 117110136283283)) (node (lf 1107986125593821334) (lf 126455917625396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 1130484879725854732) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 909804095509102604) (lf 3162411) (lf 3162411))) (node (node (lf 990878240020267148) (lf 954868679756480536) (lf 8191291210914331230250) (lf 990878240020267148)) (node (lf 15235375299) (lf 981890277923356730) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 138000520839200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 882786895388737556) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 792716001547780118) (lf 4630618117)) (node (lf 15637717129) (lf 8043645193033766928412) (lf 15637717129) (lf 15637717129)) (node (lf 121510062301381) (lf 8265123239698251857992) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 6124949611188743929864) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 13422911560) (lf 8560199061995336056858) (lf 1433739)) (node (lf 12953460909) (lf 126455380754476) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647124) (lf 8634112174264247173210) (lf 186922681647124) (lf 186922681647124)) (node (lf 3318163) (lf 999873890375630856) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 85765799510040) (lf 1044925280483213348) (lf 84023517546408279781031942)) (node (lf 11511308769138242387992) (lf 12214288438) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 69825364451407) (lf 137998641659924) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473717) (lf 8560054939110678544396) (lf 3473717) (lf 3473717))) (node (node (lf 35736342732825) (lf 13690830872) (lf 12751192120) (lf 35736342732825)) (node (lf 125908377215173) (lf 981901273039798330) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108013067185963174) (lf 1130514568150859812) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3539307) (lf 8191120062033862934548) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 954862082686615563) (lf 8191210135125922136086) (lf 188423)) (node (lf 1053937981860438154) (lf 8265123215508996046876) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449747535) (lf 125358016593996) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 7674512142180183867400) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 14227767307) (lf 855780690384781344) (lf 5436219409)) (node (lf 31339638579237) (lf 1053941275965210676) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134423) (lf 1035953267077333092) (lf 14430134423) (lf 14430134423)) (node (lf 3260687) (lf 8191264170624869285896) (lf 3260687) (lf 3260687))) (node (node (lf 10330428900450345598996) (lf 1026915279751708696) (lf 909818389160460326) (lf 10330428900450345598996)) (node (lf 69823350956091) (lf 8486421108292781178934) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338129) (lf 1130493676490096662) (lf 6510338129) (lf 6510338129)) (node (lf 3522875) (lf 127552744914956) (lf 3522875) (lf 3522875))) (node (node (lf 11476967587) (lf 15033171992) (lf 936859778536783928) (lf 11476967587)) (node (lf 57729796874249) (lf 126452293746746) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425608) (lf 1130514568553513002) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3416479) (lf 107762072190996) (lf 3416479) (lf 3416479)))) (node (node (node (lf 221195) (lf 1116992772475125814) (lf 765696601867157530) (lf 221195)) (node (lf 103915460059277) (lf 9150395803058917769260) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 1035944470984310868) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 693629111553441800) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 1026943869671735392) (lf 1071961172301299744) (lf 10403111059)) (node (lf 34638441930775) (lf 116560312827956) (lf 34638441930775) (lf 34638441930775)) (node (lf 136353804878024) (lf 1130484879457419272) (lf 136353804878024) (lf 136353804878024)) (node (lf 3490077) (lf 7674521151578461880332) (lf 3490077) (lf 3490077))) (node (node (lf 981870491076804746) (lf 864791188308672536) (lf 792726996664057898) (lf 981870491076804746)) (node (lf 4362592305) (lf 123157516910646) (lf 4362592305) (lf 4362592305)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 8559964871516177481748) (lf 3244369) (lf 3244369))) (node (node (lf 12148056227) (lf 6715389547731715719196) (lf 8781587032269226901566) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 918839885556187200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 134703730999352) (lf 15906726093) (lf 15906726093)) (node (lf 116557292929048) (lf 693636809745448982) (lf 116557292929048) (lf 116557292929048)))))) (node (node (node (node (node (lf 548869) (lf 119852807421963) (lf 8191048005539336503318) (lf 548869)) (node (lf 11611185285) (lf 8043555121041219354652) (lf 127556503011396) (lf 11611185285)) (node (lf 129206509478091) (lf 963875881829974080) (lf 129206509478091) (lf 129206509478091)) (node (lf 1067481769849749676) (lf 138004682096696) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1400971) (lf 116553870163979) (lf 909811792090497050) (lf 1400971)) (node (lf 103915460010125) (lf 100067101294636) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 8486484176279750525014) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905708437736) (lf 747672307484590088) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 7748434236364146507923) (lf 15033524320) (lf 13959299104) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 117659824472116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033349713947) (lf 1130494775062216712) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 693631312187310092) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 1035927976698888216) (lf 909820588183715882) (lf 15944730714125)) (node (lf 12953567420) (lf 1035927978309894198) (lf 12953567420) (lf 12953567420)) (node (lf 15772442787) (lf 16442933274) (lf 15772442787) (lf 15772442787)) (node (lf 3424597) (lf 693635710233821204) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 864776894657298439) (lf 8191093041535610290198) (lf 1335443)) (node (lf 15503581351) (lf 8412535038512355262492) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 136352327729216) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1130517869235929162) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 12886040640) (lf 999883785980280858) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 112161729380396) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 14362329174) (lf 14698586323) (lf 14698586323)) (node (lf 1040481) (lf 6494019600652427411464) (lf 1040481) (lf 1040481))) (node (node (lf 810733704834072708) (lf 16644104312) (lf 8560054952304818077732) (lf 810733704834072708)) (node (lf 66524279136309) (lf 12080627764) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 8560027917512914272268) (lf 3375405) (lf 3375405))) (node (node (lf 2214846491) (lf 12885426200) (lf 936845484885475376) (lf 2214846491)) (node (lf 55530505183301) (lf 1116998268757737530) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 138002265882656) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391845) (lf 6493992585651732906004) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 963864887586111532) (lf 882787994900561942) (lf 11074084997)) (node (lf 127555161342088) (lf 900805695837372444) (lf 127555161342088) (lf 127555161342088)) (node (lf 121509793800333) (lf 125357748158536) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056371) (lf 76974940848136) (lf 2056371) (lf 2056371))) (node (node (lf 927837190414745734) (lf 963882479772155980) (lf 909817289648668704) (lf 927837190414745734)) (node (lf 3959857203) (lf 1116987274044571692) (lf 3959857203) (lf 3959857203)) (node (lf 14295916693) (lf 14630764634) (lf 14295916693) (lf 14295916693)) (node (lf 3227913) (lf 7674701293364533772296) (lf 3227913) (lf 3227913))) (node (node (lf 117659959222406) (lf 1035913683047514136) (lf 7674728330355460833316) (lf 117659959222406)) (node (lf 1414164371814563866) (lf 7896071254737473241142) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658228184424395685918) (lf 1130500273425743892) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424567) (lf 909804095509299212) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293657) (lf 116556688949272) (lf 1071961172301299768) (lf 53330676293657)) (node (lf 125908377182341) (lf 1117010363385823290) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 1130507971215212582) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424627) (lf 8781442893991406600212) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122313) (lf 1116991672695062580) (lf 7674728322658879438870) (lf 1122313)) (node (lf 26941055131661) (lf 1026906485403975708) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 136353133035596) (lf 14966989007) (lf 14966989007)) (node (lf 8523800631) (lf 675614713043927048) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940553) (lf 1008923973604081750) (lf 458784) (lf 14026940553)) (node (lf 1387139475112755220) (lf 8043645206227906461748) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430150857) (lf 1117018060370149476) (lf 14430150857) (lf 14430150857)) (node (lf 3162391) (lf 6272559594774731063308) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 819754091852234776) (lf 7453340380972290916390) (lf 50031738740763)) (node (lf 11732696719620923899934) (lf 116560447045686) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15101305041) (lf 137998776074262) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 8560289126291302236172) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 1117018059967332376) (lf 1044949469739221048) (lf 15235080355)) (node (lf 128106595131529) (lf 1032250) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630361895557480490) (lf 138000520904752) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94560952975371) (lf 114359142055956) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082328) (lf 882787994900365334) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 94568469331996) (lf 122059347443786) (lf 15369281669)) (node (lf 120410416439491) (lf 123158187999296) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438291535) (lf 1130525565012131902) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 80999653353768227677749252) (lf 125353654517818) (lf 8191093043734633545754) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1053936877918699564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322191048) (lf 8486511197877514797142) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056413) (lf 909801896485847048) (lf 2056413) (lf 2056413))) (node (node (lf 46732801155093) (lf 15301640203) (lf 936859778536783904) (lf 46732801155093)) (node (lf 105015642742935) (lf 981883683269722164) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 137997836550152) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260709) (lf 7453178237092054122508) (lf 3260709) (lf 3260709))) (node (node (lf 1279039888305586188) (lf 100064014286872) (lf 1071950177184972842) (lf 1279039888305586188)) (node (lf 1597507) (lf 136351656640566) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1130517866014703642) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 7453178241490100633620) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 8191102048734865047574) (lf 1089541)) (node (lf 11208532105) (lf 918820090991296540) (lf 11208532105) (lf 11208532105)) (node (lf 1495237412451287052) (lf 9150503904843137646664) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1666396739890462770) (lf 1130525566220091472) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647185) (lf 954873081494143048) (lf 107762474844186) (lf 647185)) (node (lf 1369129474381414416) (lf 9150548925446248644652) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14430134467) (lf 123159932829786) (lf 14430134467) (lf 14430134467)) (node (lf 794689) (lf 8781415865796572561416) (lf 794689) (lf 794689))) (node (node (lf 7822230220957683957892) (lf 1032203) (lf 8560081973902582349860) (lf 7822230220957683957892)) (node (lf 35737953542169) (lf 954863182198292534) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832738461) (lf 16845471756) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 7674593209172499939340) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 981894675969933336) (lf 7231979457584931782704) (lf 2080595991)) (node (lf 112713432342723) (lf 954875276826345530) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041038983332) (lf 1130494776941264932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539301) (lf 747678905762365460) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 1053936880133685292) (lf 999881586957025302) (lf 13221601413)) (node (lf 10994520700901422022666) (lf 116558702215196) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707800064226900869260) (lf 126457259802696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056518695862450) (lf 5534689829625983565832) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 1117004867103031372) (lf 11140382752) (lf 3288473613)) (node (lf 12282405043) (lf 7896026217641687826484) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 1026943868799320160) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 8560172030501967134728) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 85770362912792) (lf 765703199876530214) (lf 18143619768329)) (node (lf 12953559197) (lf 8633941017687197483062) (lf 12953559197) (lf 12953559197)) (node (lf 122610245099727) (lf 1130514567077117972) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277113) (lf 1071933684510556172) (lf 3277113) (lf 3277113))) (node (node (lf 87046201075363972919820304) (lf 1117010363385823256) (lf 999906875724562488) (lf 87046201075363972919820304)) (node (lf 8412670170696942895236) (lf 119855223881786) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 1130525563401519142) (lf 15638257893) (lf 15638257893)) (node (lf 3252619) (lf 909808493555810324) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143286557491204) (lf 864791188308672523) (lf 127553416003606) (lf 9740205143286557491204)) (node (lf 1351106279510458404) (lf 1053928083168247836) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 117661971955796) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 7010438362724686807048) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 117657073336406) (lf 127550328602656) (lf 1543675923)) (node (lf 1098981675319574692) (lf 7527172400960118521908) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711868617) (lf 15436071014) (lf 16711868617) (lf 16711868617)) (node (lf 3408153) (lf 7453151215494289850380) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897477251082) (lf 1026919677798285336) (lf 111061815083046) (lf 85232590957989897477251082)) (node (lf 12886466734) (lf 117659958689846) (lf 12886466734) (lf 12886466734)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 675621311724306452) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 1117019159478976536) (lf 107764890763326) (lf 1351717)) (node (lf 15638012041) (lf 7896107289032050409536) (lf 15638012041) (lf 15638012041)) (node (lf 129207851638955) (lf 1130517867491098672) (lf 129207851638955) (lf 129207851638955)) (node (lf 98965375057944) (lf 8781559987581718446100) (lf 98965375057944) (lf 98965375057944))))) (node (node (node (node (lf 1335429) (lf 136348502523928) (lf 999881586956828694) (lf 1335429)) (node (lf 8412526040113556504708) (lf 8412526031313100505116) (lf 127557308317776) (lf 8412526040113556504708)) (node (lf 8043708269824413548682) (lf 125357211287616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407344877774) (lf 16845930564) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 112709673787525) (lf 1138746) (lf 93468823470106) (lf 112709673787525)) (node (lf 11879702699) (lf 105564659515436) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 125358687682646) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941693) (lf 6272631650169745866760) (lf 1941693) (lf 1941693))) (node (node (lf 83418980732527781374738436) (lf 15435874315) (lf 747687701855387684) (lf 83418980732527781374738436)) (node (lf 855784546461073558) (lf 125356405981236) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029609626) (lf 1130517864806744072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 855760899175350284) (lf 3260711) (lf 3260711))) (node (node (lf 103914386137229) (lf 136347495383064) (lf 114360618450986) (lf 103914386137229)) (node (lf 14161584323) (lf 918839882200645690) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 137999715434528) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359067) (lf 765693303332274196) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 1008892087766876188) (lf 7010528442413815775254) (lf 4630585349)) (node (lf 15637733513) (lf 10469457948) (lf 15637733513) (lf 15637733513)) (node (lf 114912724082829) (lf 8265105225299742343240) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 5534653800828964536328) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 1008916277022687304) (lf 127553684439066) (lf 1187975)) (node (lf 1369129474381414416) (lf 8634085127377715462188) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8043744303020015894674) (lf 8634103167064992415834) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3219847) (lf 9127264264) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 774704900767711256) (lf 909817289648832548) (lf 84022336846697872777953286)) (node (lf 11511056563710617616408) (lf 1026920777309962294) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 69825498701911) (lf 1130534357749841932) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375413) (lf 7231889365801174908940) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 109959619084312) (lf 111062486171696) (lf 6375596055)) (node (lf 125908377182403) (lf 1117004865827602490) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365787996386) (lf 137999715598372) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3441003) (lf 765693304271880212) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7231862348606289805445) (lf 94567329153068) (lf 104463671476246) (lf 7231862348606289805445)) (node (lf 129204361715875) (lf 117658213859356) (lf 129204361715875) (lf 129204361715875)) (node (lf 1695823) (lf 116561923440716) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 7231790284410349322248) (lf 2007221) (lf 2007221))) (node (node (lf 5435957257) (lf 1026937272601968724) (lf 936842186350477344) (lf 5435957257)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 15033417824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162383) (lf 127552476479496) (lf 3162383) (lf 3162383))) (node (node (lf 31338296188949) (lf 963864884028997656) (lf 7453277330577507614758) (lf 31338296188949)) (node (lf 864795044384964764) (lf 109963377180726) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123160269340878) (lf 1130534358286712852) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440955) (lf 8560172032700990390284) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 14630469656) (lf 14898937912) (lf 2885984291)) (node (lf 57729796874309) (lf 125352782102586) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016101) (lf 1130507971483648042) (lf 16712016101) (lf 16712016101)) (node (lf 3539321) (lf 1071938082557067284) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13490069641) (lf 12214919222) (lf 8781695096670051434518) (lf 13490069641)) (node (lf 97318390292621) (lf 7527082324569524437036) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 9150611997831264501844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 7674521149379438624776) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 14630871130) (lf 909831583300042784) (lf 10403094675)) (node (lf 1098981675319459988) (lf 9150503893848021368884) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711950537) (lf 1117021358905032810) (lf 16711950537) (lf 16711950537)) (node (lf 3277083) (lf 6493929530858903093260) (lf 3277083) (lf 3277083))) (node (node (lf 85772310036618) (lf 1116991671687872536) (lf 8191264187117543702566) (lf 85772310036618)) (node (lf 35738356228145) (lf 8486484158687564480566) (lf 35738356228145) (lf 35738356228145)) (node (lf 15504023779) (lf 137999044313114) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 7453160227091591118868) (lf 3490125) (lf 3490125))) (node (node (lf 10773132750418740527108) (lf 1032216) (lf 127556100358206) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 900825487046672448) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224435015574619766954) (lf 138001863180344) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 105562444922904) (lf 6051225692985136201750) (lf 105562444922904) (lf 105562444922904))))) (node (node (node (node (lf 1597575) (lf 774704900767711243) (lf 6493992586751244533782) (lf 1597575)) (node (lf 1324114369164140550) (lf 819740897981153308) (lf 8560289160376162697290) (lf 1324114369164140550)) (node (lf 8634058124478159274122) (lf 1035933475868033088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407076245678) (lf 16443490398) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552966797) (lf 1035933476740448320) (lf 882790193923817498) (lf 112711552966797)) (node (lf 11745452199) (lf 900814491930394668) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1035945570495938646) (lf 6107603027) (lf 6107603027)) (node (lf 8523735103) (lf 8191093033839028895752) (lf 8523735103) (lf 8523735103))) (node (node (lf 99516339626117) (lf 15704342539) (lf 765702100364902436) (lf 99516339626117)) (node (lf 1107989974220062870) (lf 128654940913716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853205) (lf 1130485979237498892) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 999876089398689804) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651873428) (lf 963875879145439256) (lf 8560289142783976652842) (lf 990895282651873428)) (node (lf 1017928978064244931) (lf 1026926274868150330) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307766132933) (lf 16442130464) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277151) (lf 9932374036) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 1116978478823964700) (lf 7010555464011580047382) (lf 2483200005)) (node (lf 15637815433) (lf 8633941003393546321948) (lf 15637815433) (lf 15637815433)) (node (lf 130306155323589) (lf 981894678385999944) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 6272523563778688778248) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 1117002667811340360) (lf 8781559990880253329434) (lf 1695883)) (node (lf 12953460881) (lf 128654404042796) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 126458467762266) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3416479) (lf 1044909887320424456) (lf 3416479) (lf 3416479))) (node (node (lf 118209782145171) (lf 864776894657298456) (lf 1071946878650089508) (lf 118209782145171)) (node (lf 34638576050203) (lf 1116992771199549494) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418639) (lf 1130493676355878932) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506485) (lf 792710503989641228) (lf 3506485) (lf 3506485))) (node (node (lf 53328528777241) (lf 981901273039798296) (lf 909831583300042808) (lf 53328528777241)) (node (lf 125907571875973) (lf 14227767354) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365787996326) (lf 1130525563267301412) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3285391) (lf 792714902036152340) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 954862086377865268) (lf 8560145016600784257046) (lf 319495)) (node (lf 1053936882281627786) (lf 119857237147676) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989323) (lf 9150611993433217990732) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 8191020976244990836744) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 14228217940) (lf 909823886718533664) (lf 9731940489)) (node (lf 31339638464533) (lf 12080070708) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038103) (lf 128658162139236) (lf 14967038103) (lf 14967038103)) (node (lf 3293455) (lf 8781559980984648679432) (lf 3293455) (lf 3293455))) (node (node (lf 10330428900450345582600) (lf 1035922479140667416) (lf 999890383050047526) (lf 10330428900450345582600)) (node (lf 69823350956087) (lf 8633995060882726027318) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 1130494776001740822) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211583) (lf 130851279847436) (lf 3211583) (lf 3211583))) (node (node (lf 12013838499) (lf 123153758814232) (lf 999910174259494968) (lf 12013838499)) (node (lf 12101532530700077006856) (lf 15704342586) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1925227) (lf 1130517867088445482) (lf 1925227) (lf 1925227)) (node (lf 3383707) (lf 7453367392674450538516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 100064887291958) (lf 84666153697306) (lf 352267)) (node (lf 97318390243469) (lf 819749694074175532) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632368042000) (lf 128657088397396) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147497) (lf 6272586614173472079880) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 13153894432) (lf 12013723795)) (node (lf 31339772698647) (lf 9150539922645040398388) (lf 31339772698647) (lf 31339772698647)) (node (lf 136354475983048) (lf 1130485978969063432) (lf 136354475983048) (lf 136354475983048)) (node (lf 3522845) (lf 8191029985643268849676) (lf 3522845) (lf 3522845))) (node (node (lf 119857170497674) (lf 900819985864507416) (lf 7010555475006696325162) (lf 119857170497674)) (node (lf 35737953509409) (lf 125356540198966) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772475619) (lf 1130500273828397082) (lf 15772475619) (lf 15772475619)) (node (lf 3293521) (lf 8781325800401094754324) (lf 3293521) (lf 3293521))) (node (node (lf 15369281699) (lf 774704901707366428) (lf 8781695118660283990078) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 116561118134336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 138002265882680) (lf 15906726061) (lf 15906726061)) (node (lf 116553869885451) (lf 7010456384819777716246) (lf 116553869885451) (lf 116553869885451)))))) (node (node (node (node (node (lf 286739) (lf 119856096296984) (lf 8781343815899115896854) (lf 286739)) (node (lf 15369347237) (lf 8264916049926136627228) (lf 8560199085085080240196) (lf 15369347237)) (node (lf 120410282221763) (lf 8265123235300205346880) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 16845881406) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1663115) (lf 119856096297018) (lf 738675005042491418) (lf 1663115)) (node (lf 130303739076749) (lf 819749698637578284) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724066449) (lf 119861129461846) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056427) (lf 74770549047304) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 14898937888) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 963869284760207412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558297154224275530) (lf 1130496974085505032) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293473) (lf 7010456379322219577356) (lf 3293473) (lf 3293473))) (node (node (lf 18143888187405) (lf 1053942375476805656) (lf 936842186350592042) (lf 18143888187405)) (node (lf 106115624304816) (lf 128655075131446) (lf 106115624304816) (lf 106115624304816)) (node (lf 8634112179769926238370) (lf 16845586458) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473749) (lf 7010456383720266088468) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 900805696709787676) (lf 747680005273993238) (lf 1597587)) (node (lf 15503646887) (lf 100066027552796) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 12885934144) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 1130525565817438282) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 1116998270033264704) (lf 1044919782925074458) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1117010363788755030) (lf 14295916739) (lf 14295916739)) (node (lf 1040449) (lf 7010528434717234380808) (lf 1040449) (lf 1040449))) (node (node (lf 954848892909928580) (lf 16643981323) (lf 792723698129174564) (lf 954848892909928580)) (node (lf 35737953558553) (lf 864791188308705334) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 1130496974353940492) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 747674507715854348) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 105561572507672) (lf 999895880608186416) (lf 2214846487)) (node (lf 55531042054213) (lf 105561572507706) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 138002668584992) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424613) (lf 738671706507608084) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 981879286095626284) (lf 10066788374) (lf 13221568645)) (node (lf 127555161325704) (lf 112160655638556) (lf 127555161325704) (lf 127555161325704)) (node (lf 130305886822541) (lf 9150611991234194735176) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 7453115184498247565320) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 1008918476045942860) (lf 999889283538255904) (lf 1187857)) (node (lf 3959873587) (lf 7084369478396991160372) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 1117012562812010586) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 107761266884616) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768341) (lf 1053928081825431576) (lf 111061680865316) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 8043645207327418089526) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 137998641856532) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178809) (lf 936825693676175372) (lf 3178809) (lf 3178809))) (node (node (lf 87045020344130017658339344) (lf 981902372551442456) (lf 13153894456) (lf 87045020344130017658339344)) (node (lf 8412670172896167502018) (lf 117656200593466) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755017) (lf 16845684774) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473779) (lf 855765297222058004) (lf 3473779) (lf 3473779)))) (node (node (node (lf 40133852209157) (lf 1116991672963498036) (lf 111060741341206) (lf 40133852209157)) (node (lf 24741897609229) (lf 126454307012636) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 13691240524) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 6124994647185017716744) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 14362402902) (lf 111055640920096) (lf 14027202705)) (node (lf 103915996995749) (lf 8633941016587685855284) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711868629) (lf 128658296356966) (lf 16711868629) (lf 16711868629)) (node (lf 3227927) (lf 666609714423037964) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 98959939239960) (lf 8191210143922015158310) (lf 50031738707987)) (node (lf 106115691372719) (lf 9150539923744552026166) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709958095056) (lf 1130507970141470742) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 5682272796012252938260) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 125352782102552) (lf 1044957166320730168) (lf 12013887651)) (node (lf 15638077641) (lf 136347898544186) (lf 15638077641) (lf 15638077641)) (node (lf 131407546245347) (lf 1130507971886301232) (lf 131407546245347) (lf 131407546245347)) (node (lf 94567328481304) (lf 122055723565076) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 1106053) (lf 1105944) (lf 10066591766) (lf 1106053)) (node (lf 125906229502117) (lf 774704906270769180) (lf 127556905664586) (lf 125906229502117)) (node (lf 129206509461699) (lf 9150593972437638709312) (lf 129206509461699) (lf 129206509461699)) (node (lf 1648378493627318350) (lf 1130531062570352702) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 81000833945388945089052676) (lf 126453166161978) (lf 91269800181786) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 11543199788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8265082710607389065360) (lf 123159664394326) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056381) (lf 936823494652723208) (lf 2056381) (lf 2056381))) (node (node (lf 46732801187861) (lf 15301959780) (lf 999910174259494944) (lf 46732801187861)) (node (lf 135802505322663) (lf 123157382692916) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410684874907) (lf 1130507969201946632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 738667307118886924) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 105557411708952) (lf 7231979454286396899370) (lf 86322065875085)) (node (lf 5033730115) (lf 12214845494) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 1130525562596212762) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408215) (lf 8191048004439824875540) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 963856091493089308) (lf 8560036930209727168534) (lf 872488965)) (node (lf 15637733541) (lf 954848888547131420) (lf 15637733541) (lf 15637733541)) (node (lf 114912724082885) (lf 116561655005256) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023669) (lf 1130534362313244752) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 963880280748900424) (lf 8560172040397571784730) (lf 647199)) (node (lf 167130062790700) (lf 963864886713696300) (lf 167130062790700) (lf 167130062790700)) (node (lf 14430134419) (lf 9150593986731289870426) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 96766150443016) (lf 3162371) (lf 3162371))) (node (node (lf 954862087519248516) (lf 1138814) (lf 855774093315080228) (lf 954862087519248516)) (node (lf 66524816023605) (lf 963870381587251254) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826911) (lf 1130514566540247052) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 8191102043237306908684) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 1026930672914726936) (lf 104465416306736) (lf 4228112411)) (node (lf 125907571876035) (lf 981896874993221690) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1130496975964553252) (lf 1892455) (lf 1892455)) (node (lf 3359079) (lf 7231871355800711905300) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 11543085067) (lf 1044917583901818902) (lf 11074183301)) (node (lf 10994736873683535806474) (lf 9150539909450900865052) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898132620) (lf 128656283091016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040053) (lf 666607513789169672) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 963886877818667092) (lf 909818389160312864) (lf 5435957261)) (node (lf 12148170915) (lf 8043600170231632674868) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 126458870415456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 111059801817096) (lf 3195149) (lf 3195149))) (node (node (lf 31338296188951) (lf 810742494416699416) (lf 93469628776486) (lf 31338296188951)) (node (lf 12685058221) (lf 105565330604086) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708973774) (lf 1103496267847827476) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309881) (lf 7231979437793722482700) (lf 3309881) (lf 3309881))) (node (node (lf 87046201075363972919787536) (lf 117656200593432) (lf 1071964470836232248) (lf 87046201075363972919787536)) (node (lf 8412670172895966150788) (lf 15033172026) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 1130534359494672422) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375481) (lf 936830091722686484) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205143287027277830) (lf 864791193341919286) (lf 130851950936086) (lf 9740205143287027277830)) (node (lf 1351104630041640972) (lf 136349911810076) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1071978771065200842) (lf 119860995244116) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16712130775) (lf 7231799291609604079624) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 1008926172627337306) (lf 130849266139168) (lf 1812111379)) (node (lf 1098981675319574676) (lf 7822320306140008218676) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101239497) (lf 1117019159881777254) (lf 15101239497) (lf 15101239497)) (node (lf 3490073) (lf 5682272791614206427148) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957988797898440714) (lf 1035926877187244056) (lf 114360350015526) (lf 85232590957988797898440714)) (node (lf 105565935550638) (lf 9150548930943806783542) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778806339) (lf 1130517865746268182) (lf 6778806339) (lf 6778806339)) (node (lf 3195211) (lf 7010438369321756573716) (lf 3195211) (lf 3195211))) (node (node (lf 55528894275619) (lf 15704342552) (lf 111063425695806) (lf 55528894275619)) (node (lf 1044949476249731208) (lf 8043681241621995257920) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234498250) (lf 1130525564072607792) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 100059182202891) (lf 8191291198819703324692) (lf 100059182202891) (lf 100059182202891))))) (node (node (node (node (lf 1597573) (lf 136348770959384) (lf 1044917583901622294) (lf 1597573)) (node (lf 1368103) (lf 98966515908636) (lf 127558247841886) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1026926276613275712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344877742) (lf 16845979722) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293082253) (lf 136348770959418) (lf 7453250302382673575962) (lf 95118293082253)) (node (lf 11879702695) (lf 864785694911365164) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 1026938371241181270) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1810621) (lf 6493992579054663139336) (lf 1810621) (lf 1810621))) (node (node (lf 99516339626131) (lf 15436177510) (lf 7010510435711887654948) (lf 99516339626131)) (node (lf 1107989974220161190) (lf 1026919679543509044) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224362949183415074970) (lf 1130525561388253192) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 882782497342226444) (lf 3309863) (lf 3309863))) (node (node (lf 121506572181645) (lf 8456192024) (lf 130853293113386) (lf 121506572181645)) (node (lf 15235326147) (lf 954868679756480570) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 137999849668640) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391835) (lf 81367618813972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 1026906486276390940) (lf 7453250300183650320406) (lf 1409392645)) (node (lf 11879620745) (lf 85770363158556) (lf 11879620745) (lf 11879620745)) (node (lf 112713566560397) (lf 117661166649416) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 5682227753418909384712) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 13422878792) (lf 7674755346455666966554) (lf 1433745)) (node (lf 11879702701) (lf 123156845821996) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 125358956118106) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 909801896486043656) (lf 3252619) (lf 3252619))) (node (node (lf 84023517438318590189256710) (lf 810733698323546136) (lf 936838887815708708) (lf 84023517438318590189256710)) (node (lf 11511308765289750364184) (lf 1035927976698921014) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 52232909938767) (lf 1130485979774369812) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391797) (lf 7453250294686092181516) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 954875276826345496) (lf 8191291214212866113584) (lf 6375858207)) (node (lf 117111747322053) (lf 112158642372666) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394278) (lf 1130507971080994852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 7231889370199221420052) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 819754097556504628) (lf 7453340372176197894166) (lf 1105927)) (node (lf 783720904639398026) (lf 9150548916650155622428) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 9150539935839179931724) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 81372987424776) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1053958870366240852) (lf 1071950177184858144) (lf 3288604689)) (node (lf 819754100241744018) (lf 819754096684089396) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1540295949585891350) (lf 1117015861346893920) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3211535) (lf 130851011411976) (lf 3211535) (lf 3211535))) (node (node (lf 31337759285257) (lf 981879282806915096) (lf 8191147093527231856678) (lf 31337759285257)) (node (lf 1564735) (lf 900819989488533558) (lf 1564735) (lf 1564735)) (node (lf 122610177982670) (lf 1130488178931875862) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473723) (lf 111060070252556) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 1117012562409111576) (lf 15570108472) (lf 2886000675)) (node (lf 44535120437257) (lf 1053968763756265530) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 16845717546) (lf 15638241481) (lf 15638241481)) (node (lf 3187075) (lf 7453340371076686266388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900799099506311300) (lf 12214951990) (lf 738675003700281370) (lf 900799099506311300)) (node (lf 103915460059301) (lf 7822230229749414133804) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396576851988690042896) (lf 1026937271729553492) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577650871) (lf 8191029983444245594120) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 1117012563684425818) (lf 936853181466918944) (lf 12013707411)) (node (lf 1499191) (lf 918833288486420532) (lf 1499191) (lf 1499191)) (node (lf 123159665344712) (lf 16644030584) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293467) (lf 7231799293808627335180) (lf 3293467) (lf 3293467))) (node (node (lf 981870491076804746) (lf 98964502642712) (lf 8191291208715307974694) (lf 981870491076804746)) (node (lf 35738356228129) (lf 119858981978166) (lf 35738356228129) (lf 35738356228129)) (node (lf 15772459235) (lf 1130493676758532122) (lf 15772459235) (lf 15772459235)) (node (lf 3178833) (lf 7674521155976508391444) (lf 3178833) (lf 3178833))) (node (node (lf 10773348923200854310916) (lf 136347898544152) (lf 130854635290686) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 7822338327135587500096) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444022773874507946) (lf 2007096) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 109960491499544) (lf 6272586621870053474326) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 1204363) (lf 774704907143184412) (lf 738672806019235862) (lf 1204363)) (node (lf 10847144912192639614982) (lf 7084369465202851627036) (lf 8781650089261079969866) (lf 10847144912192639614982)) (node (lf 1679437) (lf 128655746220096) (lf 1679437) (lf 1679437)) (node (lf 1076488969238724782) (lf 16846143582) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6346382602072256233604) (lf 1053947873035026443) (lf 10335223834) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 7822338316140471222316) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 128657222615126) (lf 6107619411) (lf 6107619411)) (node (lf 8523604031) (lf 747672308692598792) (lf 8523604031) (lf 8523604031))) (node (node (lf 117108525670533) (lf 15704612970) (lf 7010528450110397169700) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 9150639001836842729524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 1130488178260787212) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 738667308461096972) (lf 3244331) (lf 3244331))) (node (node (lf 990895282651873420) (lf 1026926274868150296) (lf 855780690384846896) (lf 990895282651873420)) (node (lf 1613893) (lf 1035933474257109050) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 16844783648) (lf 130307766132901) (lf 130307766132901)) (node (lf 3318163) (lf 909808493555613716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 85771236130844) (lf 7453277321781414592534) (lf 4630814725)) (node (lf 96768164659336) (lf 105563585773596) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724033677) (lf 123158724870216) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 6493884492663606050824) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 109960223506504) (lf 8191291202118238208026) (lf 1433735)) (node (lf 864788446912544912) (lf 1053936879261270060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531270608053633044) (lf 1035947769519194202) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3514795) (lf 1071931485487300616) (lf 3514795) (lf 3514795))) (node (node (lf 100065692762246) (lf 954848888546885656) (lf 7231979450987862016036) (lf 100065692762246)) (node (lf 32439015923739) (lf 7379562420672666271798) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364418591) (lf 1130494775867523092) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522869) (lf 8560081960708442816524) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 1026937269984591896) (lf 936853181466918968) (lf 53330676293661)) (node (lf 125908377247941) (lf 1117009263874179130) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 1130496976098770982) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342703) (lf 7231916391796985692180) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122439) (lf 963869285364187188) (lf 8781505945485701529622) (lf 1122439)) (node (lf 1053937981793255562) (lf 981870489130188828) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 1026932873683042380) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 8559955857719852957704) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 1117009265149542484) (lf 1071953475719790624) (lf 11879456909)) (node (lf 1387139475112869924) (lf 7379562419573154644020) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16577650839) (lf 1053967665586847844) (lf 16577650839) (lf 16577650839)) (node (lf 3178773) (lf 8191291192222633558024) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1053936877918584856) (lf 1044926379994841126) (lf 1269787)) (node (lf 69823216705591) (lf 112162400469046) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338081) (lf 1130496975025029142) (lf 6510338081) (lf 6510338081)) (node (lf 3244351) (lf 7674755338759085572108) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 1035953265466703896) (lf 1044946171204288568) (lf 15235063971)) (node (lf 114912455598217) (lf 1117021358502264890) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 1130525563669954602) (lf 61030076604459) (lf 61030076604459)) (node (lf 85770966892568) (lf 7674728321559367811092) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 614411) (lf 105557411708935) (lf 855768595756744730) (lf 614411)) (node (lf 130304007577765) (lf 7084369473998944649260) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858317001) (lf 136353669906516) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121032761) (lf 693629113164054536) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161207443) (lf 1053965467436007520) (lf 936856480001851424) (lf 14161207443)) (node (lf 65424767508519) (lf 954862085505450036) (lf 65424767508519) (lf 65424767508519)) (node (lf 136354475966664) (lf 1130488177992351752) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178785) (lf 6051225687487578062860) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 954863182198259736) (lf 7453277332776530870314) (lf 1286173)) (node (lf 4362477601) (lf 1026920779055136822) (lf 4362477601) (lf 4362477601)) (node (lf 15504007363) (lf 137999044509722) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 6051225691885624573972) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 7527046286976412385308) (lf 111063828348996) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 954868682575216704) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 138002668585016) (lf 15906676941) (lf 15906676941)) (node (lf 116557561364504) (lf 84672461881366) (lf 116557561364504) (lf 116557561364504)))))))
set_option maxRecDepth 524288 in
private def p33566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b496787a2a693012c04f533fa5ea0184020935ca66b01f402e81d72682494e127871119cf1f6438e4bd9a4a61c4a5ebc05d2681025e98786410c7216fc9af80970d0e4cec6734097a67e4d7c03e930f269a18e432085bf2566388c6f480971af2075c9a0870f0e221ac435a872b0e3a093c2ef8d8b258e363406d934e812f4d7c99a933f00fa2f5c987934d0c7219042df8e231bd24d849b1936501024acc344868726b2339c65e8bd919da025c9ab809d0c164c4420c80c326914d9603e86891c4a32ec6e480db03ae4c0465e816517b14d869af933f17ae4c3c9a686390c8216fc9598e231bd20384963936326b24d5c9b053638d0e177c67353619b92344c9a080d324b54cd698786390c8216fc99a8e22a67f4cfc9afd30f26be375c13cc687010a0a7c12d827925e94d7e5eb80610d0e375c042829f04b6097c97a801526bb037403b535b8102010404f53598d1232f45ec816314cd4d5e030807726a71a3c346934b8082010c0d04bd797ae4bd49658dd717ae4cfe97a930f0c7219042df8de91a5a099455d4bd7a61e18e432085bf256637a4711933f04f24c4c9a98bd726224d2a5ebcbd7258f118c9634bd799762f5c9aac0d701a6340265dc45f1c2d2f5e9a686890d0e371c6c38e172682177c3898bd719761adc0b29350a6a74c3c13c8dd6a6a31b64058427981021a1c14f825b04f208fa99fd30f269a18e432085bf2566388c6f486890d0e4cfc9a8891519ce32f45ec8ced0c164d2414f8dd6a6934acc1b6837106e60bdc159872b0d621b5438780b1043a4d229a8c3e926974d3431c86410b7e4d2a9a7c68719ce2f6412582b0a69b01746e3534b80fa1a243438e1b08b6339c65e8bd904960ac439586b10daa1c3c0589341269305946bc533fa67e37a29a3c4690aad4d1610d934383a2097a9a0c1d704354cfe06d80d707d2369a99ec0d91b354b1e04086890d0e4b1a99cd30f26714cee1258bd8a6731a3c322863906360e2c1b55337804a097a959c08325654cd63438abb157a181c561533381e21cc2998c05b01a6054405886d50db21ac435b86c10dce4cbe034800102694cb62ef8dfca657023415693298d9e4c9e3ec872ca64b021c23180c4a6471a1c59d8a8504962e1a398c73101614c863e686e6a63f1a1c6138c1f0c0e306a98ec0d706fa4ac298dcda306fa37e298ccda906fa380298bc6e724a71f3436c47318db6494c09a46bb8d761cc298ad3151b1e06d46ab5315835a06c46b8531380f601f46bd531181b6034c68a530f85464a6a986c05b05ba052c19a81350e8e4c2e3eb86e4a613016c01980d1029a4aae03480b125561b02983c68703c2097a92cd25905594c1614c82bb06d94c0e22a80c4a603017405892b10db20dcc35b836b0e260bdc10c52ff829e381297ec1ad02694bee3eb870ea5371a3c94d52f98fb21bca97ac68f0d161a1c1478293010a0a7c97a52f785264bd60ed825ea5e71f6436b52f18dfe0722960c0b125821b7294ec68f25394bbe02e837d0432071c38787d70dfd4bb61b680c525d70dcc22a92e9838e4b9e05892ab0dfd4b9634492e3810605e2953d2a70306020469a52e18d1e0dac96fc37105320e2a952c6450c720184031831b25494b7635886c100d14b6e079813ea5b3086496bc6e90f7a1c5296ac13500d24b4e37287d70d814b463ec86e0a59f1f743e152cd8d1e0e2a965c6872577021495d52c981b238ba963c43508314b1616e803d03e94b0e37581d72583086495fc6bb0e2d1ece3ed87b2a57b1c5c05886bb0db94ace34492b2a5770a7c12d52b981064aca95bc1d704314ad626e8556a56703ec0be52b1855a4abe05892ad8e564aae3eb86d4a55308e41c552a782fe06040c18d551a6a012404f52a5817e0dc2951c0b706e14a8631c86310baa1a1294fd29915814a7605b80e325370e2c1b652998d462b0a94bc20b24bd4a563449289810605f20f2d2890ea1078e0f181e50c994a4e04c8452a523058c0c447378fb61cda946c65525194a3e33384d2a51b0b34177528b83ba00aa3a0c7dd0e814a263ee8734a50f127425d528582660c1a3e2c7c50c591e1637c86ef8fa61e1235ec1330a121e5c35e878f09a91afe35f86ee8f370d0c3acc79b0f421d623cac7dd0f294a0e26992818f021e363ee878ca4ff0b8493ec73d0d7e1e2425d527ba4e2193293cc2e124ef1be439cc7d30e7149d624f8508a4e713ac2ab5271804a009c2c3526f8cd604cc26a522f8c8218cc917526d869a1a62935c29f04ad49a614e8258a4cf14a42ff83bf0891125e2fd851f08161122246c48d0172125a932c49b0971498e0098027079109de0ed827704ad498617480f70249497e32a834905d949760798124a4b70ac492cc70f24af1f5c395525586961a62929c7bd0dd1077e05e80c1005507760ee81df0c9949461f48076a49f11b4062524d81f212d2925c525089d492622b8478a48f017c922c3e300ed490e0798126a4831494229523f88ca125291ec68717c148ee14d861ca473344c2818d16a46f021c1c9923687bf017c07283df00ed48de2178463082948d61098201005548ce29683530d3148c63218635245f0d34916c52d0d3148ae0f082568f4b1f6c3d2448b8a4a1a62241c483091603120bbc10302ed48a625384a90055489e1638359068148960f0829d0451141e298849f0a0d) (ReplayFast.packedGroup 6 0xbf46f947719c12117c70846e181061a1c3b84305a5660bdc9708d6700b6020c13086310c721a1c6e2830515ce36dc11681d9045e08ac687825d0d0a379c9cf81511baa034c13280691a561b0c9ce87d91a921b8407693a106420c946104ae7a52a1914347863103da0bb417b92e10106098431c8687004a03d412e8d491baa0b741318ae71bce0ca41198ad38d0a2c7a490c2f725c24e8a1b0c2f705964b846c042cb84c21a1c58982cb05ee0d7c491892106c235ec12e802503c235e4181813f1aad0d86343892304c24acc1b0877184ba1b3e012929486c3357c1a2c2fb1ba50b2e589835704c21a3c34486450c721a1c1a2835b0596020c9598319169a0e0c15c817d04b603d46af8dd30d9e3502165c2610d0e35ec1b0808505950d16589835704c21a1c4918345256635ec1b082cb83a20972164c2cb06ae2c4c1a382c9058e0b141b092b301061a3c31886890c8a18e4343831915a60bbc07a817c86c3098434486871af6021412e825b002a00a40ed81e1016e030c14a82a1083a35dc6bc8d7d1b26362c134805d043201fc22f8d1f0e2e028c3cf841f0dba1dc41fe838f1b0610fc6c680db01620d846794b1386ae4e6c67a93a506b62c4c13086310c8a18e43438d7f16324e9c1158239062e1a145c48331130d4e9e34786870706307a58cc68f0c62191431c868716320e0c5738b4d04160c5c6098227045e30643428d912647170c6104b198c8a18e4115831726452c4e34786310c8a190431c868b0d0e35dc1318d7d05da4e9c18b822704661a146c885a727522c4c58c85c3163d4ea6347868703e60e1460953a78d1e1a1c1c28b4ca74b0d5c3438b8b274a35dc1318d7d0d1e18c432286410c721a2c343831705da08cc590cb210b4e07cc66f53a586ae1a3c32286390d0e0c5c6bf822b1afa0e0c1ba8c2299eb4e6c343835f06b2308c67a83570d1e0e0c6bf822b05f235e267ac6310c8a190434586871aee497c59081f319be169c2ea8d7f064a33d29cdc3570d0e4e6c1af835918464e8e3478384a7370d5c4b8d2b304c2191431c831926450d1632286390d0e0c645c542cb86860d1416582c7058a09849cd93a3272e33fc4b893a51a3e099c1328d77046e35f24b8d3990d1e18c4322868706da0e2c11b82ed12e14e96040804101ba028c20f805f273201f403b83d3274a355c1b880c5061a115423f8d791b1a017495b87170f3e1b743be8d750373036405881b908e94e966ba814f1afd4e8e6c08d0f2566359c9d18d2b273a35246d081472566359c6d081a7273a352402d81350dca1ba43eb87bd0dbe1c549d092b7007a37141168db6a747099c1328db7046e379a9cdd39b1b0236849598d6701a205349cf805900d21b0436187d70fb21c3c37092b71b8a4e84695826704ca36dc1158de6a743020c344939d1a92044c0bf8178a73b020c344939ca73f020c344802f006234ac6a4939d81ea063c0bd539ba7324e5c1b692cd80b20dcc6bf92cd1aea03440ac83350e9e1d343cf87bd0d921c5403492b7006635e41158d76a7330a9c14c8096a72f4ddc34786310c8a1a1c1778b1ca6f74acc32286390d0e0aac04b82a706e24dec18d5395858e0d7c1a15393829a052469d53918d0e0a9c9c7c4670c354e366bd85df1b1548e691c8cfea7171a1c9c4c46d0c354dfe0789328a6fb0aac04b82a706e24b2c9be82ab012e0a9c322863905ee0c6c1b6837326fe036c9c2938788ce386a9c2c6870c354e0e23380c4a6ff4acc156872f0f9a1c4c9a693130d0e4dfc10e93818b5e185a9bfd34d0d0e35e430d845508da4ac40d88dcca6fb0aac987537b844e185a9bcc0dd26b54dde07a92949a374ddc9bc8d1b0302347a9bcc187030634e29bbcd3b1aea06146904d3d9a7a051c6ad53759b4a069c6b64d239a46355c0d28d58a6e736640d281a71af64acc6af5371826a03c40768d38a6df093c979c0b125e61c729acc7d70e351ade9ac86b71a4d4db6042829f0d0e096c12f826103a24c029b5c37305654da6344868708324abc20f802f011d4d9e02e92b71bad4d960588bd9256d4d8e3e68712a6c3357c6a08d0726bb052409a535984d209946d7533f8e064ce63e686c48d6b017435a532980b602c498b813aa64f036c05853118fba1d42710c5b11c414abe3448687010e106469684351c35348e0d381ad1ae92ace38e932705611b3e0a589868d6f098c6914097812e4ce235ac03100d109e6322863906360dc204bd30f0d0e025c042829f04b6097c13c81f904820fb499f4097a61e025c6e346b1a6520242304c7d90d9d0abe95782b0812f4acc04b86b51b0e375c98981d700ba37a470b86b1055e388c6f486890c12181c98892c725ea34b45598a91019a1ada988cde90d12386c6628be501b61ade0b293008d63388c2d88e211bd2098c1328db91a5a08ec9638e1b2622116c358860704962f92358c1d700ba1a243438cc117ba4d740b286b101621cac36c82b30d6e0dcc389836b269f0bdc95b46b5a566361c9878dc71c46375c2ef845f25664c4c04b8de90d0e01740eb85b10d6a4d3c9ac935d0d621cac159935f8d4e33ca9aec6d50e3602c40b28252a6b31a243438cc0a69f098495980c701ae036c06980cd1a5a386c680935b26ae0fac71046b583ae01742ef82af849e1c6c38e86b10d6a1cac38892b705ee0dac1b982aea59f)) (q (ReplayFast.packedGroup 6 0x3722980c2a70c354a6e030868d0d121a2c3439301010e11ac20c93c3083a37541c982a708a6031406f929aa60301ec3438ddb1c123894042829f0fb6096c1b680d504be372413081d126020aec6f553c78a060cf49e2cdd71c2e4f0e04286870542097c014868908d610729e0c5af25794efe23393bd8d0e0a8430d53bb9bbe349c6ee8503258e376a9dcce231b4632ec22d8183255d002e19e868700154ede6b885031ad94ed61b982bea76702c436a87d70d8201aa9d8cd99030235029d7c059029a04da9d6c179271a364a52fc6890d42140c52f400b8bbe1a745f04009867a0024005817107f2094a5c5c14d171532ee65d8e22a7571b5405853a986f20cf454453a781620abc36a87d70e564cbc6ea82631b6d4e960eb92bca55b4ab415952bda57a086a9d0c45701614e7e0eb833d04c209325bcc68916f20d641ae8bcca7371a245a38c0b06be2e6a9c9c05927254e5e19e836280df01640375393806601a29bdc14d01a24b529b8c5af0c3d4b7602c92dca6871ab40e44345868a3752997c37905654c8e70482fb1bf94b5602c93210f3e1c5c10c800700064b52990c0590d921bac997446188c2388a10ecbd904392de63448b7906b62cc2983c7bd0ec14b9e6cc8d391b294b7696e86d4a59b1174058529d9bce0c0c6b0525785320dc2929c79f0e4548f60798e109a73076c69c4e1180c213740a04763835e01ec3b1427581021a1c13a825a9b230a6c30d476386c605a43b1879f0ded360e36b80b09acf03bc0768d79256635726a4c0850fb534e6343808504e6097269bd33f038d33d63518ce2984703c409a4c21893e14c42844c1985320db2609c07d04992f7e4af80b095a74a5407a81a28fb71a1c56947538fb61d4a5c5c05901a2069c0e3813517134c843814b218f7a1c8258fd29501ea4acc9c98d3702a6356258cc4d10aa2363a573c7230f3e1b4a56dc08101be09f49a44ad383c20a7412f4a838f3e1ae24f8c0130082068c0bd4971a5ce07324afc7bd0db51e5e3ed8796913f1b7405847839b024acc6b347519aca4acc6bf47458fb61e0a165c2c505c10b26162834282f30b243a881791c0e4acc34782cb113e191431c83188597191431c831906e61a1c16541798ea21a1c6c0817912be0dcc165c745059648f24afc7511b0205e4164868f113f0e0c44f471b8e36495c156489f8d0e227a0bcc1790ea2191431c8223062d085e92992b682f31d44164817912be085c6bc495f9b02257c3478687260e25c411389f1151a2afc1ad8383152527c66be8d810d1e18c431c868b0d0e0a2c11782071afe0e0c3428d9106ea304c9918c1892e335f46c0868f0d0e35fc1c18375113f1d145d0421785921d4434782170706227a4afc68f0d161a1c0428081051e213244fc89f1ae9248602e8687256e08649a18d7a913f1d446bc805d059235f46c081790d0e06a41bc80d71742227c61182ad25620d7c39784550f9a1c4c10e93850c1a364a3a8c921059305e434382c905762af2164c17905920d869cc836c85930b2434383611b021d441ad8cf28ea30b241b08d810ea20aec3a282b70c8a18e44af8227062d257e3438617263e364a3a8c68715791d16343874506b20d7c61147458d0e2e2c1ad8b4c86c34acc04182c90d12191431c868706320d8415d8abf15060d7c0be8d671be603d46a4814b12bd0d863438c1f0c8a18e418c82c90d0e0d841ad835917150d86322863906321a1c6b38b871be61a3c31886450c721a1c17e832106523714115823305da2b4a164c68f0c62191431c8687247a2a3415d82b717420db416492b306322ce41ae8d671be60bf41908dc515b608ac17642c99b020b246bf41798d0e05e45ee43018f9a1c4c95b42cb86ba2ce2164d23d0d1e18c432286390d0e0d7459c8317045608cc176868515b60cbc5ef426b8b5e18520bcc6450c721a1c16487510fba1c9439a82cb27324a9418092b325c20c6c113836101061a240bc817f27320db49bd937725661a3c34686310c821a2c343822b046608c415e81a30b4e02249cb826b03e63372135c2c51ab609ac16f82e31b2a340c02d81a700fa052c06892ec86030b2c95283010d1e18c432286390d0e35fc3a28b8b13e22b9c6ba897102b2055418d8cff1a724a7411b804301e60bb403b8141162713940954ae78d0e35fc3478d7d1aea0e2c1be8c2293e31a1c3a289f092e31a3c31886450c821a2c3438921045608cc6bb82ed16411d1613082cb259635ec6bf9313254a4e64180868f0c6219143a281ed04c6099c1768d7d1a3e020406f8d7512e2355c691805b15ce1e7c38b92b71af208c467f930326112b9e6bf8d751aae053c02d8d2301be020432286390dd61c1c9b88049013e05fc35281cb03920dcc068836b19fe08c418d4971a59635ec1b8836d061a0dcc6bc805d256e1c3c3eb874712e205640aa8cff1a724d6c02080f302564d5c272814092e31a8c19c474584c20b2c9658d7b1afe4e6418082c90ea21f7439a8d770e8a0dc41b6830d1af2017495b87170f3e1b2449082371aea33fc0ac80d1259a01a4162803105c524869cc929a8e8b4e6432286390d0e0dc418d822704560d8630b8096860b0b1416f42cb86020b2c6c082610dc225c46ea430185960b243aa87d30e8a0bdc163836125664b846b38ae71be60c04490830495cf0bdc97092b31ace) (ReplayFast.packedGroup 6 0xfec2ef8005012100260048e06a73f116470f400980124cce0498bd126650026703809300b200249bfc09326671a2470f8e231c2b1a846624009835e115406180bd00f61a1c2358e171b8e02c436a86d70fae1f6436686f30e3a1dbc69583fb000a0024048cdd704ea096c6968261012134ae05c80bd00f6107c21084231c2a34b413a804d1bae4e7c051437b9a5609d46ea4161818205040d780c3017a01ec343802501d603cc12f817102d60cf49d8409381260dec0b080c701a2034c06480d51b42366c69082990102369c232933282c34dfc344809302c24f5e2a985631c354f4e0b187e2a79b1a249e2537fa7a64dfc98793cca6ff0dec0b080930d12155c9e993911c46116c268807b052e4f341b882f7061a4f1c9bf8d68a7a7024c0b093d3279a025c9eac6890aae191431c829906e2137418d53d382c24f349e8c68726014f361bd8e06a78f057c0d28d231b424f061868370a74b0a649d253b98d121a1c9b3c08708394cce95280c482c30dec049846d1c0e025c061837b1c0e0dc417b845500f601646d18df9034a05640b0830d266635a20b0c09306f6381c6d181a501860dc417b846908aa01ec02c8dc702c22f660588bd926cd0dee1bd937181a2368a957c4651c3527f6031829701890dee1bd833d26e24f0404386890d0e024c234841d072638542a985590832107c124815f0d1e1a3434593b917a237a49e392af011209941478da3033e060c4fe53c7806a01641eb806b0d8a1f343bd847ca77311a40af868f0d1a388c22d92af01124ee40cf8a34a7831a24049937108d2154c2ac80870d0e10741c98419083e0dec0d7807b00b202c436a87d70d9a1ddc70a80352782371c9e18de9278e4abc1328090a78f0f5c23a53c3810e1a24343841d0726007420c868b052e34c406280df24814f069b88689012611a42ab84d107e70fcc26e8d68a6e3385c1bd9371067a0fdc22a93c117a232ea9e0c3570d1e1a1c6f48da3070e4eee1bc8ba0a6e30dec9b8800b1c2d4dc604986b11c464dc49c8c68727214dc604986b106f601ec0d786871b8e075c7118db98c2a1f6e02c93c087e706bc03d83f28d6311b4711437b835e024c03d86890d0e0dec04384690832107420f802907261f6c6eb93c304be097414a82611c4637a470a845b006a4abc3588db88fb71a2423480870d0e107400e802900b2375c3ed825f052a02c49e38dc686f7024c9b88cbb277606bc6eb8161035e01ec6e3805901620dec05f93c7810a1b643e687130daa1f5c39580590d0e37a46dc826104ba00940e8821905ee0c0c09f8d689b730ab469cc3791b450dee042868704b6098436a87d70e5637a41bd82ac82c3021403d805901621a1c14a8d3904ea096c12f826103a2385c36b87d90d661b543eb86cd00f601646dc8d2d006605829e2c5630aa54dc6343846d26e24e46152861aa6e34e449b853bf86064b529c8ce171bae115c9df8e1aa6e311b40d7934580f6016434380b10db21f343898dd726520a849b8532980b21a1c6e38dd7010a0a849a24d9188da2f463438d9087e703c418193288127024c70f4275852a09d20b3c1a51b510596129800702d105865e8808d07e60584006409382ca024c0b393911c0e0a649e64167a78e059c06880d301aa4f149d2cd311b4d059e0b293a502ce4f3604b8e0682cf0594230807b03624e9402c80b10daa1f5c37f93c70d1a34c470d93d1279a368c2b38166a79b01ec0d880590162058c9e653d18a66381c1b683731b46073c0ac8df8a79b1b543eb86ff279a15746d153cf85ee0dc2698c0870d121a1c69853cd9c0e0db41b981cd1b454e960b2809327230cf471186a117c94da61c980df08a534c623180e727221072049c0931bae34c414f8e069a63375c0b293c71a621a24343808704be00a420d841f083a118c12d826108c206c403d805901621b543eb86cd0eee2f446968437274a14cc23c8e1a81274f1c04386890d0e024c061841d0052375c14a825d26d2034c06a93c5a78a4b1c6f6536982ca1a1c34493c7010e10741c9841908c206c471186a1274a11c45f2807b00b202c436a87d70d9a021c0b19368a74b1a343458453013a4e945384093a78e34c404953bb9a92375a698c0870d0e031c06980c901aa4eec12f801b018a118c6f682751a61024e0b286870d124f1c0438461036201ec71186a11bae096c12f80290836024c9d2c16317c92f4601780908127107c130805901621b543eb86cd012634b404e8a708a7703446d2426b846616d20b3c55d17a1059670f826b02ce0a84152829b0186140c0d8816500f64e949638dd7278a016429d8dc6a78b034c0648d28a74b0a84152829b018601646ed8deb1b92034c29dc1d70d0e18542d792bd0a762f92135c167054a030c34393c504d6386c0d8807b00b2035422c93a51b8d4f2613293a882cf059c9e3c5031c2d4f1628193c482cb059470f5391803a03120b2d3c702ca0a9c703416582ca059e235938482cb4f1c281816502ce058c9db8e09054e0dc41b682f706e62e2c6d2416582ca387a94dce2d00f6115c94d93651bbd4a6e716845700f61a1c042825b26da0aec6f74165a78e381c9c893c71c0e0a9c281816500f61a1c94d93cb1c4a11649e4529ba78e140c0b2929b1bae11649e18e24a79711ac30d53c980b2382471282a701aa0dc417b830d26ca))) (q (q (ReplayFast.packedGroup 6 0x1423593b9004e4a546c3413b800a05e409d82b11a9234c495993bd1c2e04ec1588d491a621a24041817d01ea05c420c92b300b201fc3748cbb01611ba600281791a921f6c02c86d50fae1b0437485df266e3502374c6d50fae1b0402c93371aa90ac69cd92b313fa05c49cd8689010605f407a841925664d8409d81712736020c95984190d1205f401280eb01ea1ba45ec82b108ba117c22b93871c5d0ac6370807f0d12020c0be80f501d61064959805901621b643e686e71a9601fc02c80b10daa1f5c39582610561352e02c8d611a8a4d746e04bd98d12020c0be80f501d64acc70a92c28fb74e7c6b946e98d0e030c12f8bd884d70be46bf413b84d64e449cd92b313fa05c4135939b01064acc20c868902fa03d49c282a101d601646a5855709a204ec6df8d5d1a7e372403e8149026e1ba43de86db262e02c209dc26b0d0e185413586891a96155c26881712736020c959841902fa03d49c282a101d601642d79369268201f40eb87170fb61e7c37593171ada0c0c09d53178c8a18e418f8171000a05e434783f71aa70e1c5bc4d4b9b8e05c4135939b01064acc20c868902fa03d49c282a126d2354c6a593169aa71a1c30a4d4b83ae01f402c85af0fb64d0422e87171ae2354c3cf830302924c8269ccd691a72352a9b4cd411a72357a9b0cdc9262f35b46a68d398606052496a49fd836606a46ac441981a2034c6cd426b800a016434480bd08aa119c236937101264e6c959817d01ea385c6b48d4b00fe00c40a492aa82e3381c69c868d0d121a2c3438171262e352414b8d9304d634c42388087083210749b489fca62f05c400286890d0e4c5c043841d1b0e009c0be53179a7205c400281790d124e6c04192b302fa364c07580f5052a4b0c9ee92b31bb6357c0d98e14a58701646b98de31b9e06cc18192c3262d3856344808302fa03d407592b3000a05e402c807f08be177c6df8d411abe052418181350dd21ef436d80b101a236626c9c68f0d1a1a2470a4d31800a4eb2398cd5f17163662135c00502f236346c98d31271905c60028171018602f40bc86890d0e4f946c3817d004a097c6eb85df1c2e34c470d41718186030405e8d390d12190431c817127364acc0be802504d505c6002817101261cc20b8c0c3017a00140bc86b108d24f740b8473181aa115406180bd00b21a24343939b256605f401280eb01ea097c6eb8dc71ad2352c03e830302921cc25ecc455000a05e402c8bd900fa02c436c87cd0dce4c5c2ef8dc91ada4d746a6531780b235cc6aa935d1b9d2f6622a80c3017a01640328bd91b7e357c03f830301624c5c9b0539b800a361a135c26b27354ef60d98d731ada4e7e2ef8d5ea6bb0c0c9ae539b8c8a18e418c82289a7334e47034e1581064b940be801901ea38540624d398d0e0a6c6dc93711a72186a9b8c0d101aa369a69cc00508da024c22a80bd1a7201f402c80b10daa1f5c360800500b21a246c392b302fa35a407a8d4b266f00c40a480689c2b037c0d14db988ce2f4269ccbd1053602f40b8c0050d121a1c6c381711bad2f6600286890d0e362c6ed8171a66e05f2049c1b3036e35c49598d8e800b4dc40028093012e024c0b8845527a10ffe1bc8b9a8127381c5ec83ff000a024c3478689067a0e1c69c8b9a96f32de49cd43ff82e236e470a83fea70f1a249e28e32a68b11549de532984c20ab270acdb9270e4ef46eb4db982e2115422d8e2327a2116c711868708aa186c1508dd701261a249ec8e0682e300140b880971b724f6c7034db982e2024c6dc4df98d1238526dcc6410c72388c2df8cc097b300146f44171800a01ec0af8171054e0dc417b8de917b24e44186846d1bf24c549988d6897b300146f493d1054e0dc417b807b00b211b46e38e1f03624db45ec417181261a240b88d4927ae4e420b8d3df265201ec34381711b8a4ef46dc8dd482e301ec02c80b10dae1f64379932901261a1c30a9345067a05c400387db1b8d4d169a2932980f6016434380c308da4b9c05886d90f9a1c4c9c08dc700b24d049944db983ae36e2660c6890d0e33146608607197900160028297278e11549cf938507ff11841ff8e1ea73f11543448457273e154c9e18e16a55f4abc6eb93e51c0e387c5e6c689067a1a845e653e5a70e388a9f1c46d08ce38b29eec5df1c2d4f1e002829700f601649ee835706e24f1c17b830d01621b643e686e71ad2308c0a8814d1b3d4f865c481ce97871a245e68bc90a6a2f0a9efc1af1c0d4f76703800527b7352404986891bae4f6619e8bcaa7af11b47038dd70ede387a973c1af03623832002c00525ce11549d88bd127ab0a6470d8d3119754ec622a93d5273d4cce02c9332a6ff000c03452e7a5ce06946d152e7800a371c14c837105ee01ec02c80b10daa1b643eb87cd0d821c4c9738df926670564034800304314b9e14c837105ee016410c92b703a64b9a10ec21d0161059e0d88166800b001470343ff8d1211549eb400587fe0014957868927ad0ffe1ff93329a570f4c24a4a5f8306297a1ffc3ff26fd1dbe19e869f17990ffe002938687e71a1c9c04005800a381a004c7d90edd0016002845508b62f44711400580120014344855709a20fcc6e34091810e1062002c0091b8e01ec0d7805901621b5c3ec876f0e3a1b543eb86cd08d2030c05e80930d0e1ac470b8d2b07fe) (ReplayFast.packedGroup 6 0x1a3c3228639062e354a0b6c0930ea2017c3478689070e150406e804102da2ce623685530aae2cc6274807682db037402e81af00f6287419e81d7163e1b5c3ec86f30e3a0934130935b14be05fc0b6816901e24eda58fcb191bda369c71680d725992c6622b80b101b64cf252fc04101ba0204346868b26b6028c9ab8a2187c6112250ec68d0ace1a246e88d991bbe3774398c3790a06157460345418d1e024c1c3868d0d12191431c868b089e067c398846d0aae137418f85408e631a3c345828f0d1a1a242b38a1d067a1cc42818a31175e2f245cd8a8b011606fc6904a1d8d1a159c6e88d271b32377c6ee842306f215745fc4751835e01ec0028d051a2a341c684805d01b6115c05886db0f7a1d8419e81af000a1a24680853b06f211b42ab93970606137467e4275800a1a3c3468d192472345c6808bcd1a0e09d40cf8a5f19f11506347868d0d16113c0cf8751067a04c450e83031b96365c2a08d24943b35646b785411a391d466ee8d991b7e349c6af842303060c0c51047319a6636a471685418306108c516453b8d1a159c00286892472345c68a8d0108f315745e441318d121a1c59c8b3107ea2caa049cd871c0e1cc40498687010a0a5412f801b0c8a18e4098831f08f227f470b868b0d1a09d422786390c8216fc711853b0ea2357417d8dc28a7709d42a086890d0e14ec5ba45418d0e386c696842316ba181c5b0453b97020fd45ad44799c2e024c3438085052a096c398841d0c7208f40988645063e150423c853a8a8318e432085bf1b8e1a242a08b751c42388a2a0c5031c6638842a049fd81ce1194062413181261a1c04282950262097a398cd871c0e1a1c0498085052a097c0988e171b2218e4322831f0d0e021414a825b1c3e140c29dc2bb16f104c6012801b0c8a18e429d40938262024c9ef93ac81271cc46c08d9101251cc66c892e688f3140c9db83031b9904c67038e171bae11e49d686450c7204c418f8730924328741ae8a2a8e630cf439887510edf002c6e74751860635a2398c6870ea22ce22a0c69d170911e66c381311bae191431c831f2626381c6c88bd11b720cf4321863909c24d3434685670a8211e470b45418d122cc45e18dcd060635c223cc4550a064edc6e68da927c603c418180d9166602c436b86d90fb21f3437986e702d206f409a41319bae04c49d684790a811ac615c80c48a83381c70b8689256a0cf43438e230bbe2f843508e1e88f3385c09893131bae11e42328e071c360cf49a6800b08aa02e403086450c72373c6d581d701b202c436b87d90de61c741268261254e05a4075853b862e04fa23cc46f08e2385c70f8503255d10760028d1085630c043af41319b720ac46c68d7501b204c45e842b197a236e46eb846d0262106420e82b11b5203649f1441d9c4a03646d244199c1603646d042b18a061a243b74279800a340406c8d1484d7190431c8687047a04e62dd861682634d3423684551b724c4c0588131274604e413c8d8104d635e213cc46d1c0e0bdc5bc813b0a0637340b0c2f91c0104ee6e482f91bf904e622a934d01621b643e68713017a0a6c09c89211af104e622a934d01621b643e6871308da191431c8317256e37146e48dcd0a062de2098c6db0f7a1e7436b87d90de611546ea8ddb1af637746ef8d990a0615742a084d102c1001609d813102720a8c1b6837106e60bdc186800504f2348c20c84691b2509e61588005827204ec9878279027604e41518371061a0bdc1b683731a92364c00286b1083109e609d813905460dc41868d4902624c540b88d3082734e6c09c813b04f2025a002c131000a05e49b985df26e909e609d92b3054e09e220cc689010605f407592e502fe4acc0988419171606d46d444199ab206ac6b841318276107498781310832107423c939a883304ec06880d5274a106220ec13102720ac609d82b1012d04e609d80050c8a18e414c837106364acc6c34131827600140bc868902623524151836d06e20dcc17b830d02724dc429d841d01064b940be841902fe03ac6dc87310ea3177c7114139827604c4151836d0d1e04e41c584798d12020c0be80eb25ca05fc09d937705460dc418682f706da0dcc6a4806300b2364c58f87310172115403e92ed016234ec01892dc827304ec09882a306e20c3417b8d49000a362c69893131afe355c0a881391afa11e4998413982760dc417b836d06e6001402c86891b7235d46c6845701621b5436c87d70f9a1bfc37381cf027215642ae8b18826304ec32286390262107495984190dd30c6c92b441d81a200146ba4131827604c49cc92b304f204ea098c131000a35f46c58d79083a11e622a845d08ae363c9e68d8c883b00146c5807f02760164058936d0db234c46bd87cd054e1c4c9a78370826304ec00280590c8a18e414c837105ee0c6c09892b30ea2362c6bc8d7500fe1074058845527624e149ea441d8daa1b643eb87cd0d821c4c999413b8276381a0b8c46d272104ee0b880050d1204ec3748d4917b227f43438689010e001402c86390c86388c6f48d871bae034c959817d00fa009c20e841b08aa118c234841f0162386c70f84e10daa37e435087d7194a1ddc298847897b311ac9c846e98d1204ec00286e913fb024c234855709ba27f2374c1710d1204ec04380051bd2361c6e380d3256605f407a8d388563)) (q (ReplayFast.packedGroup 6 0x9d46be822d27160e0c6bf8d770516363c1ba82630d3e2a5a13ac00b003600141188cfe82db098c6da400b80363524005816d1c12375413a8e230bbe35246ea8de7000a343c347868b0d0e08b46db828b04c62af213ac687054a4e3c6d0868f070e1a343448e0b272211b42b38e0d0a0615740b8ccb10d4e301a0b6c68f00160e1c00d8d4902e237ac6d28ddb06f205b2126c22d051505c600d800b0d1e0e1c0b882af07d21a3c00d800b070e05c412682af07fe0cf413a80e500c601da1ffc1af0d1e0e1c6a493131ba2378c6cc845f01ae0de411688a1274d0abe126801b00161a3c1c38171035e352403183ff067a08b415743df88ae117c71742af8d1e1a2c1458275262632ec1ef82af01ba0204346868b0146491422443ff9ba2378c6cc83790d3a309a126c01b0d0e0a949c7824c855f0abc1ff8d9b019a34821ffc0d7019634a21efc87f263637a2157c0b10daa1f5c36682af1b3636c469481830072099c04642af8d6e0aba13ac68d0d121a2c343804300824d4c0238d1b08a228c451983f51459093600d82a500161a3c1c381711a924c4c0318687272202f42368751143a2ce430b868d0ace35242308543035e089c1168b7908f20f7c28180db04c64c6495841719a92001468483ff02e21502005c01b000a14ec00d800504ea093400d823100151b5e9648daa801735240028d190016341a126c01b052e1a1c9c4824c8a87115c70d424d80360014126853b8462343a126c01b000a093413ac2311a25093600d824d046209d2126c01b1a9236e4118824c88f31a246d38e2d1bba37fc281833d06ee2e6a230c68d0ace375c70f8e1b1b460cf42ae888887bf1a246d78dbd1b2a0cf42818478849b0014683833d0a75006e00d8d868383011c1ef401b8036381a098c13106b62d820b0d2ad0161024e2ef8e3280371a3c0498387003606bc03d80050d1205846898dc91bd638ac6d2805d06f2035c12684611c4e070402080dd151611542a141c19bd6369406b807b0d1e1a3434486871a5e067c0e081830186290451e85530c1615644b84461800a344c02f8da51c5606bc03d868f0d1a1a2423086a10162302c5d386d502c61f5c52086ff26a6067c0e680dd0aba4944712424d9bd636941bc868f070e376c0b6c33d174505863478093070e006c0b08de902da093436b8da28e63036c15746d786f21b5c6e786410c7216fc98f46d781ae0de40d7807b0d12388c22f841d00820374545854380ba021434380c304b60984958424d8d1e1a34344819f0382030c2a985591b4606bc03d837901ae150c6928183104a09322a1c1af00f6017412681831a59093634486870ec105b6049801b049a05b46e3424d96ba36a20b6c24d00ba117c347838702da387a126cb5d1c65086e02e821a83830214347868b0d0e4bdc12d416d835e01ec34485030d42302c4ec81c50382150c058895f0f3905863478093070e006c0d7807b0c8218e4154816d02c2150402f824d010203740628465269a16fc398833d1c362dd436b87d90e3a28ac0eb876e9457094c2ef8dab06f22e8a398cde31b320de498f424d8126006c347838702da1a34345828f033e1cc459881610d1e024c1c38689049a11942a9855914550936049801b0d1e0e1c0b6868d033e1cc40eb805d035e01ec12687d90dae2c6470d424d867a01ec38e800b049a099469a47319b7e3664693805d06f2060c51d86a51481150600286871a32341c68085df067a4eea0b0c09302c215020b6cdd1001637c209cc6410c721a1c09c401b82da0a84343808504b6098404981af00f6006c6e48deb1b4a01741bc80d7268a4ac200dc09302da1a2c3478687010a0a8412d825f03b60a4c0e8801b04c206bc03d8005268a1cc423680c501ba2d6c68447318d1e0e1c0d7807b0d1a1a2459c8b5b01ba03142338567269a2c7c6e58d970e62373258fc07b035e2c7c36c87cd0e261a1c9c0821a96b700146828d0126aa01741bc92b09673001434686891a12366c6f780dd0a06031423385671bda15746038bc906b632c2598cd97279234920b6c0930d1e191431c816d1bd6376c19e8317070637f409d8375164d2a2e2a9855700be2cc20b6c16d08ce024c0d7807b000a1a3c3448687070e2a2c6828dbf1b82365c02f80e5067a0de406b887f17422e6c1fa83f70a062e540588dcd0daa154c3eb8559090a1bfc0e68181030634fc692804900ed2a2e0b684670d124f140b04a2b80ba06bc03d868f0d1a1a2c343828f033e28ec19e81d714562a2c59c8d2104ca0334546824d07ee4bca59ccb39067a2a2c346868b0d0e0de49d48ba10d6e0fd40228b9507be114259cc0051a024f2467c4a2b867a366c694818314560ddc6f24a3b835e01ec34486871ba2349c6cc8183019a0de43b0c1cd147a28ec38283f717bd058602e868f01260e1c0d7807b0d0e375c19e8b3916b6140c6d4837901ae2e841fb80b10db61ef43b08161272d2ce65ae8dee8ea31a3c346868b051e067c3a8833d16722a2c2818da9279234ca545c68917362a2c1bc82651a412ce63448d9b1a5237bc0c1850314611d463448dd11a4e36646ef818306f2140c51d43ff800a1a246838d091a0248e419e83fe8a832d746e6416d82da36fc19e80931b821d4402f868f0d120e1c2a08d9701ba01041bc8b9b0a062ce46e64b7588ae4c9a5aec50316b7) (q (ReplayFast.packedGroup 6 0x1bdc13c816886030d141809097206e0f7c86983f3829e46121efc1af01ba0dd437287d70dfe1cac86980d707bd0c061f9900107f20c0406b908487f342840a7908486030c0c0d981d700ba42141bc830107ef01f406e87030e3e071c127817f04c24d6a1f9c1d700fa0dee19e82530e3e1f34389837a87bf0de40e3817f26524d6a1bdc05d02624ada1bac1af00ba0c0c6114345a1220d1406b90ce868b40ac0789151067a0d140bf813122b60dd43b1434581ba4d6c15782610e3a1f6439682ad063f0dd48ad417d82fa47ba158c029004e0854933812c82fb05f48aa91511d464244815813104e90abe03e808104a609440ea82612692446213ac275035e034c02c833d18461b943eb86c100b201f4990879f0e464dfc129417d826205f4741900103664dec84242798306433a13ac14d219d05f68da805d00f605f419e81d704d7094c180871e82fb06bc81b8eab02fa461210fc21f04a509362a985550956145a10fcb210de905f6069815125a905b602e81af05624e5a0b3c1ad02730bf496a413786ea0ddc86e4131816240ac17d915a81630c0c17c90488127002c322863901264acc374409380160a641b8800b05320db4058841d001618e4347868d0c8204c40cf809302f204dc6c885bf1c46330409c868702c629aa09cc68717b904de0bc82990c8218e411b823d027216dc71181370a06330209bcdcd1bbe34cc6de8e3104ce16c499a413181c6002c31c864506364a9414c8081018a04c4982800a8263010404080a326b6297c23f93568127024c6c88e230bbe375a049c68d00160a641b6868b012635d46c78d7b275a347c6dc844f1b1a159c2ae84231762092c15d8aa28127368c005841d053218e417b8641012608f409c85b71982388a049c29902ce0db42818dcd012634cc02e8db901964a6a058c2bb2595006e3eb86f08017001434786450c721a2c005815f2566006c1c1831902f202c46898e091bd637f46b6932306ea2c9c09b8d491bb6092c1268130826f02c46d280b1003637ac6e4868f0706191431c800b25660c646b693231c1237f41ba8b53164e21b40d9805b02be05e406b81371bb61b84130931d0c164d147154137a56e092c92c413194fe29f41ad8a868163381c005801b026e01fc0af86450c724acc18c81790d1e0e0c5bc83f702623524116817d252a06cc0af86450c724acc18c81790d1e0e0c07580f5043e02c46cf8d951a760dd417d930c816306cc02d80d706f202c495882fb02da0d1210fc1b31b3637946d88d4505f614ea0bed2b31ad104c600586450c724acc18c801b0d1e0e0c09b821f047604c2058c0d706f24ac40588b270db2092c3e68d410dce0872098d2b302be05e4098826b00be020c347868d0c621a2432286410d164b940be802501ea068c17780dd013a08542d283b900ed087e34783872566191431c831f00fe057c0bc8b7907ee0fe49598275043e020c344817d01d603d413c8d971b2a34ec18181d3007a08640068a830e2d09e6344808302fa03d4972817f03664acc13a827901ae0de405892b10daa09843eb86e10dfe071c0a38d3d04c6350213cc2751b8235146d8929d03a64b6410e421fa56635646b08d5b0352035c1bc92b104c2098c3708d5e826f001468792b3000a34249aa8cfd1a0206cc1bc937719f603b40a38005256633f402d807f0d124b940bf81c70e061c143e687bd0dce1b6c09b80b109a2115422e85571a2d087607681470269006e00d82310839024e0498dde8373009c1e7401b80164acc13a815f02f2001400d87831a1e38246e28da1034e01fc11b823d1be636dc70782fd03a606e4124829506f6032c09c8e230ee216c495e41b980fe37146ea92b70bbe1c5c711879f1b721b7470584192741006e00580830d0e087c00d413184f22de200dc00b003608f40dc823701c604c400d80e304d604ee02f925082631a3c1c2800b02be4acc3228639063e05e4345813105224e7410e93751b4a37f46dd8d6d027635341bb80ed2619087603f87db07be08741f985df25fe36aa135c04301061a3c346868913e1087613a807f0fb60f7c0d9821d0bbe355436b80ed04d508760d98dbf1b32378c6ee8de1060603642d8821c84d709d403f87db07be02c436c87cd0dce04d41818dbf0bbe373a0dcc00b00360a6c13541318d1e0e14005815f2566191431c831f02f204c46d28ddb1bfa04ec1bb83fe8263190432281eb16f2017c959827502be05e4041868d0d1601fc1fb83f907ea0fcc23081b3055e04c42278449273a01042a081d7256e1c5c3cf86dd0d721df423c807707a60eb401580eb001a06e469d803d1b2906e60dc814f1bfd150615781b31b2e34fc6e18dad1ace14ee1bb930c88f31b7437580b1026a03b469d80d91aa111866ae8d591aca0ddc17c83ff964e092c53f43f38c8218c434585a70c721a1413a8dbf1b324dcc6af8ddd1ba636bc6f0830301b20ddc0e992bd16a2170c5a4427987ea09e409882af85f60c0c6e1413182622d0213ccd5d1ab235941bb82f9168109d602d805d1ab9006e0af81792566020c00286871a0a344c6808cfd03520c0c00d8d190bbe341c10fc2950d9e097a00dc07f00ba0014343829b1b72345413c845701621b643e687130036087c0e881d704be341a00dc29b07e5002e002868f0d16006c6a4800b1b0233fc6bd93ad054a) (ReplayFast.packedGroup 6 0x98c0ea837e872f0bdc1b74287850e1a621cac397072a1932143c04b050e111c0514541850e15023cfc04b050e028c2fd89ee8f3b01a496980f08f271d0439a475f807a0d8e0ea82dd049e07d41a2c70b0e3d0c7e066803904d21e2218ec24f062b1c7c157d3630de109ae0a680f082cb050433b8316826f059409b82f704d6059409b82f7055e464a158c74b0e050abe15790ab210a035c37892fb0e564cba157c1d70de21c4497d8ce70e56094c19e90f501ae46f41be82b284d746c484d826b22fd09d6129871f26c60862128c3150c7e0c7210bc3ed0481059609b82f7212245948a89155067a0594795826504a21c84983831f0de905968489165035e454419e9155026e0bdc04082171d46034c13a902b00c2433c1bc836302ca1d7c3ae8fb10e96339c02480f304a609440e8800703aa09840158763223205fc15780a701c20ac416c915b02b20cd210bd09122ca45448aa8345042e433a0b2c1a502c91e4606b92ee8563005c158478980f24caa3c1c04302751dfe0d39308843b069c10e4775834e4eba3b9c005247101ae02c806a80d30164034406d80b201b20b4c07b02d1086602e8218849f01f4127416b80f605aa046c07901190ff603f83fc826b016c09a43fb80fe0fea047c079011d094e03e825284a301f4128416f80f605ba3b8c7d30f891dbe3e987908edb1f4c3d3474b8f9a1d2a385c7cd0e151da63eb93aa8d5f1f5c35747678fae1db23adc7670eb51cfe3b3873e8e531d9c39446fd8ece1bf23b2c7a10f251d863d087888ea31e843ba46fb8f421bea1c8c7c107211d3e3e087b68e9b1f043b9472f8f821ea2359c7dd0d651cb63ee87b08e4f1f743d747238eca1efa38ec7650efd1c6e3cf874e8e2f1ef43ce47138f7a1d32382c7bd0e0900363ec800c8c5b1f2c316470f8f9218b237bc7c70c591ace3e1862c87231da41c8400d8d660032357c6af001905f6068805902f91bd619e81af06c51bce02c81a501a6054c018818102f91bc602e92b681e303c402d92fc833706940cd46eb810a49a2374c08524d51b9e027926084ef021413b4415810e1052053c081014d028e04080a28b4f19442d342f18caa0bc2179c65505e5105e04384168837021c20d45f18d0e17c2114c0630451097e042825e84af021412b4259810a096212dc08504b51b96042922a84bb021412e45138d12144a2fac6870be9145634485148a2f1a2428b45118d1214420a2c061028901de02f807681430204050409f8102027a052c0810149050e0308142828301840a045a58ca216922d6c6510b5916a632885a88b5719442d544cf8ca6133a2f9c6870be517de34385f68bdf1a1c2f742ef8caa0bba17ac65505e90bb632a82ec8d0b193c3424177810605da0bac08302e905ee041817a8a331a2428c409387e2024a36ec06324491b6e0028d168db3001468a46d7800a344a36ac0051a191b4e0028d088d9f001468346c5800a341235cc0051a051ade0028d008d6b001467d469f800a33e2318c00519fd182e0028d0e8a87110c34c4541850a1a6229dc2a7270504de09b91ee88f30ffc7eb437f8e36093a1bdc1a506fe0dea230c155237905f669b8068826f05f409b909b22aa45fc03d81af067a075c12987230f3e1bdc86e819b07fe3f020cdc07b01de06040b44137826e05f40cd909722a23aac0d790d306f20dec1ff8fb88833160c01543ff81e60fe21bdc0d302a6060469b86b4860317ec34c42ad8e7609e63e08726833704dc0be8061033609e47419085055a4b6c7c642ad81a6054c35a86c50f9a1cbc997427980c20ab496d8278855b075c077821f0302440a13cc07d03ae0cf4129871d0fb21cb472c8f9f01a64cba0cdc0611d46424486780d3035e0cf41bc816525b63ec20b2c153030205940e3413f8bfe1a6209bc13f213645548bf807b03ae0cf4129871d0fb21d740d791a305f204dc9cb413f82fa09e415690d306f246141c482f9027d06660cd8697033104fe030897b02aa04fc0798fb8855b01f40eb82ad06f63c348428265049e1c743ec872d06010dee0eb807d067a094c38f87cd0e2601741bd92b704ca0be47a243f387e6060c0c08eec87e73c6c0c28f9e855b075c02e80610102037402083f3210a06a406b837921420e2417c92b7169a1c3c38987d70f9a1cac1fb82ad02aa098403b8f8d26b6028c1f483e3032e17ec22443f383ae01f419e825307e6087c07583f980c204fa1f9c0dd02fe4d6c130837a87bf439c0c08fcc86f71c743ec872d0e3e1f34389805d256e0be4873830181ae0de4156421f80fa06bc19e821f02d109e68a8909100fa06bc19e90cf01ae085c795826503060944391879f0da61bdc1ef421786f2035c19e81af00c20374020915b042e09849ad817f02ca07340e3815500ee3ec41f480f322e638442ae917482cb01f438287010f7a1f6439086f302c9085e19e80d706f201f438d825082fb05f48f78217213645548bf903f00f606bc19e80f103ae0c0c129871f0e3a1c8c3e687d90f3e1b9c3ae86f706ea4e5c0b481bb21b9085e1808279042e425c81b8f37019a434c1bc818307e606bc1ba8b89038d085e03e81d7042e0dec80043df811a00040b442178606075c03e805d07be3c34132821687bf0c0c135c1d700fa017419e826a84f34544848902b1e5601f40d7833d01e2099412887230f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x451a157c0ef030a1abc0b5808f022a15cc25083a1072107d60eb82af20ae0cf4000825302fe1c7c99c939300d2408c01781f4855f059c5bc92d5060646f20facadb1df102be8b68137055e0c7474181f5015e038c14c81d70e320e5c37840af815e42140d590b901c6017c11b823d0576422c85d87c106fe42f42d8860e83eb038c850805f0532075c5ae875f143a115438480c50022007c0408f0d175e1c8c13380390f4e3e340fa817f05b204925aed08501c6017c14c81d700fa017411b82bb21161f040628b4d08aa05fc6c183f719ce3c34133824e8f83020478682670fcd1c6614c871119ce1c6218ec31d01c63b3a379d3cf0de10c763798e8d034a1f04739806105320c74723818317610c760d281d700fa01740408b4d018a0c745ae47c18f823ada38cc719049d1f0e57386988de71bcc5e487c30f4e08dc86281a500be0a645d890c48f87022414c81d702fe060c1f990e7008603cc11b87c3024a43141b982d90072099c50e870903e92f265e487a717a12f662bb85a497a308dc5e6d0230f8244d25e4c1830f991efe7ba86f71f991bce37987bf1e36069402f829917922ec65a6801f0532075c1fc82f70de21c4438a8ce717612f260bf83f3008603cc0938077178713940a047bf8f7e227e0d291028f7f017c14c8081018a115402081d700fa01741fb9351113e1d7c9b1925307021bc412782f704c2028c29683ff03391bce146808113e2017c14c86f30f7e2d348084bb18e0a093c0e3826127691efe04089f100be0a643df4b4d80fa01740628455169a1d7a3dfc07d00ba1f043df90e705ee03149758368969b0dcc97446f382fe1bcc8088d6b1ada06045a68f7493e306940d690108ebf075c03e805d26a24d8c4f8470d86d20bdc3df458d84c21d7a1fbc05f00fa163218ec26108aa4dba157d16d026e2e848558e83210a0abc786831d20022ec40eb817f030e3e3402180f3046e0494850908b05b20ddc17c803904ce07d419a87130e190c7618182af1e1a2ebc0eb826706390abe84281a903ae42841bb82f9055e0fda5d8c7a7175f08dc8454ba383ae4de413090a1049e0be418a4ba1a2da2e6e8f781d7067a094c38f93630de20be48e8458d81024de4130824f19ce4c0c6c141f783ae093c38f9363047a1bc417c913523be47242c6803f03ed2e2e15d9378971301840624b79835e06b482b4b75835e069487a4b5d82fe4de404f8e8d0092060472c416985f205b2003c56b0b25000e064802f00d1000600386c100d20004001821e800f0cf400d935902d2001c1294169867a06bc0b44b5ba6f2028c296819d07020afa1a2c29913f907de0ea824f068a07da5a6c04101c608dc9bc80a105020a0c4b88b39824e04bc07b82ec9663187430d857d0be91cae18582ed16251c8e01b872a8e33098415f460f97ae183c3918718964f03cc0a1453b80c214ea09bc13723691e460e4808f0c121c02395c26706c5044e01e82dd02251c1e1ca83cc826f04dc8c946ff805e060c0be46f785fa03c235dc46d14790c46188830b0c990e461c886f686ff0a9c927437b8aee17d209bd16d03ae04dc13280cd0f9504de8588f57220645b409b872b1d9e0dec0ac91d086f7069406b81d700fa0dec02486f323a20df41bf82610d76038438386ff20ce03cc708920c8e0f0df40eb907101e60fe43e182f702fe1e4235dc37d0092035c04f817f038e1c1c159c6bb05651f5e99f81c88de71f048e8437b86f60df43798fe28dff035c2ae86ff039d0dee1bd8fcc8f8703cc1fc812505ee0b643cfc7d70de11cae88180d722da03743cf87c3164247441be906701e60fe417b86f125f61cac1594b21829e47423cfcb2122da440c06e879e964303743e147a784ce1e9a58fc2c506812c6605b836c95cf03840cb844101412ace1b98a1d0d811bfe06386fe9467193c34c4a2d8ed24bc23adc75b0c591e7e020807700be02040eb879f07d609045198261013e028c22189ef146217d42c18a828f3f010403b805f145a09841319147013e065c051808115661e7c2244ab3875a0edc1dc8a8302562a2e01282149507045c0fd802a945b035c5164a5f8ac612523e1c04100ee0fa43e14a3381ae075c516c07d06fe0df48e847c3808201dc88180d7034a45b40eb805d00fa1f0c44f9253049e098451647c380be020488181370f7a1f0c0aa91d08f87440c020916d03ae297c130809f014614b40ce87c30d2a28ca52fc0d70f9528f6153861c8f7b11547f4845b0f7a3fb237fc0b70e0e1bfc35d936b143928ee26e81448277010409d4a3386a227bc518c5f50aee161410a4a2da6f221fc0514a2b84c2028a510c069005e3d5a50ec1d725f627c61cb821892e314a434c495f83ba0852450d33900d5222621f8fe890ff14b40ce8695144121b60128140904b110c05147dd8fba1f263e087c88fbb37f46fd86988fb7476c3e090708fb3030c1b847d78e2a1c4c19a47d3865e25ca146cf450f823be2144c28d0d2a0a223e6d0e70f8240423e5cab3049d1f266b68d6b0d311f1e01280fd05de08523e2c3b90bfe48bc2d245439ada35ac2a190708f87010410b80768f830bf43dfc6f125ae03c23dec2a701891d963b2870e8f6f4c2c07847b1a67201a23d7c1a5030200c40be47a981c210fc051478984ca01f43c4800306fd1e9e01c81d5011a2b9c12747a180fa) (ReplayFast.packedGroup 6 0x61c046421f8afa17ba0fac5270345075602080a0838f04c482b41c381f60fe20cdc30305fa46f20cbc54d095614420b3c0fb02e904ee3018450826f04040ba40b18956146c2a38510815f17e41bd40ad82ea4b8c08185108157098c0ea87ca800300048c940a980f601740d792c0800302a414680a9018e0004741908501960364786813b216d000605480ad0156031c8b68001026e02bc05881671d1a09d475b80cb0386053c7238e7301020184079853b068a0fe40a08edd1db60bdc26886f10e2a1c5c34d854482cf02a40638782816302c411b83e9018e01dc02082af0336032c23c40af815245b4000813705fe02bc0cb81671d19065e22c804901e6031c11b819700ee0c2c0e380d921ce07d487a416781b23b62057c459018e075c0588237008201dc0b38299043e093c50e870906c60364057887f14550d8e8ed8fe902aa443210fc29908b208dc0eb93791716098450e870924160364057416782ce087c8fc80d921e90bfe054800122060364838814f23b502a605482ff00010cfe2c2841885ff47440ac9102850314042ab41f7a5f61bc2054c0a91d9d072e295869881633a3472c81551d6d02a6000813701c602a4058878303ed02c60718783046e072c071813a815342c409b800101c645b4054804300ee08dc17f833f01620a04079830b87f20504185801b16250cfe09b800122da038c054808117360a6419f81a5036227c491e910e867f0cfc8818b2120cd0cfe02e807d01e62e241fc845505ee4d920fac1d703e90bfe07180a9008601dc11b8197050203cc5e181268503440c1408b211df21e9c8114281a2062c840c18ef884a7060c3d340b183ae47bc19e82530e3e4d8c37882f707fe02c20cbc0e3008601dc11b828126f2028459c82830a520edc22440a9846e038c0fb81970152066414c8081008201dc12782ff23a2055443f80a30b1a431217fc05f1f3e1ef40d2875e849f06641a682bb033a14b405141f7a10a3e340aa90a0832f08dc07180a90532065c0e5c3f303361e9c7d590c502aa44d20cdceed1e8a055478d419783ae01749bc8261049e1c7c38580af034a0fda057d0c51f3e4b1487340a983ee059c10f846121e9006e1a882ec800300040cb801b1d560344869401b832e000405480ab22da04dc869801b01b246640658f370502376406380410396376c3e1401ba1a6425c02e8fb9046e03bc0c0912103a600f48c280af0dbe006c97d86af033605ac25081d30432086c2b982c705f20bfc3ad8340832f00040cb828d81a2440a0fbc1d71fae07d47e641c783ae47e419e82530e3e4d8c37882f923b5065e000916d026e071c74181971e1a032c84241979b12362c0638041032e0a0484280d9216e2b9c1ef4197832e42ac11b908b1f1a00f406390a106c6098419f4197832e3c3406790b7046e0704845826703ed065e14680c7210a036485b8ba3032e0a046c48d8b00860f7e0e58698863b11941f48494851b3e3484282372116428417c837705ba1e7a0e3c00122da04dc5d081c707be0c74021829903ae031c14680f307f208dc17b830b0de21c44673824f04c20afc1c0925f024a183e09585438a56067a1efc1c71d9e0124063828107be03cc0a0823707f21cac03b43df8502031c02487cd01b21f6c57381cb0f920f7a140c281032a4de21efc04915ce072c1ef82990e1a41221efc3810fb9072e1418824838f0f7c18e829901560fcc157823708f2032c7a28f2105ba02bc36f86e325a2287438d870106e6071c0e544799e36439c39190c488b3116406580d91ebd116678d80cf22190a3614680cb0f990f7e76780c70532075c19f8261049e1c7c9b186f105ee0aec1b4433f80820a645ad431d9c8e032c746421f83ae0cf410f825301de1c847cf8fcd260e0ddc17c86f4855f3e7c0658eec82cf075c0b3833d04a61c7c9b186f105f20f7a13ac1d71d863adc0fac33d05f209d20b3cfd7030243d2089c2cd05d900060009192815f03bc0894001a2da04dc05781670001071e354833a82cf42c444f81c7053201f402e81f501ce059c157802f00623d7c77680f31c2228847b086c108b21da2157c0690d824bec3794167851a059c01786ff156601a20fac29900fa017451086c125f61da4378845505ee07d45c48287803e0fe20faca210d8e1c1414681670dfe060c9a141c78532020406f805d00fa07d4360876908aa2e240eb9359049e098436387052616059c0e3831d0f7d071e14c80df0092027c0bf93b5038d059e808816721cd07d69c9806900de00b401a803101be0a640fa8adb04fa08e40bf80a30a5a0abc0ca8005067e481c7148286867f02041ed833f00c22d34881433f8a861f6c0b3843f23910abe7f58fdd07b622220fac0df01020a645e690c500c203145a6845502fe1d7c15d809e800302bc000813722da07d48558f0d005e01a436092fb0de20be485041f5a15607d40d4908483eb42ac84280df03ae42841bb82f90de21c4438a92bf19ce1c14364824f038e01a4130817f005a027a000cb75026e45b405781f503ae01f402e80010c1e094c19e833f1ea200bc03486c10d864bec30492d10de22f5c17b866908f2006c157460f8e3e4ce451043a185360afa000c13722da02bc00091ee872317ec2fa431d8f5e00c40c080690d8e1c149a1400183ae0cf4000825302fe1c7c56d93392726)) (q (ReplayFast.packedGroup 6 0x7c0088085024e2e8c41a88c10ab6157c86a483f803e004442388e109ce049c65847c9909221dc14387c90a5a20fc48f88f510a2021c042824b118e40dc8c282fd22a1231e1fa88ca907f1f243498087010a17cc05e80bb010e021459847c9869a1e6c46a86850c9e308c040808303421a6441f852f11aa1a1414380bd0176008c04285d10c3a1f2432384e1118d235633788c791c2239429988ec907f308c3278699017a02cc04380810bb21754302849507c2132c225479b8f3620fc29788c7116b021c04185210a2922b64568efb08423bda456c423084a419241fc83f10ed1bfe0d286fe907f13444248287017a02ec1b88555107d212605d802104522124438c66d0d0920fe0428083116a202c1af833d103604cc81c479b89a221dc14380bd0176008404188ad0a9e1e6c336822906e2231c45a880b06be21c40b1883e9017470482d82fd22cd1e6e26880bd115a153c43b828701660044041868510921e6c279807711aa202c09988dd11f620d4298883291f7058c47781bd201d23767fd8ff302b2398a405c8070a62202a46ac083116a23549e9880691ab04cc826901502b239da469c163116b429480282fd21251e6e1438877115a1e6c342884909a202f42a788b5118f231c47785391211231e29888f4918302f40598494916b0a1c0408085116a231c460915304ca099c8ab82392235231e042903904ca099c82082392049230604282fd2312099413391a7047244e245acf491dfa0bf47974849817600842e882288f37134405e854f058e020c424881f1082211c0b1849d0a624294284900505f61e6a456c4d110ee021c041885d1a3622d428a85170a5e1264428868507c202f405980870102008c00880851a3e123c1e488c7105a234c46088ad011611cc79c8f5304960e9446a48c787c2347446e43e1810e020446383e707c2112a463c0bd0166021c04080230022231c05e80b3010e02042ff8b7891bb13445fc8834918f12541e6844a916b134468d885d10ee19ac16380810046004404286930a3e347c1e488dd116a212441a88d3118e0e8c045849b11f63cd412588fe91bb147c42e84d11a36347c46e8d1d9a3a232a68fc5d90d09347605e80b30046004424783c911760e8c23992009a3702f404380830c7a155428c4d1981762dd434b8d1786e20e1268ac5d909ed344e7828267210d3446351892e9793021c04280af0102008c00885fb1791343e7828eef05fa3c0247dc087010a02bc2fa88fb0ad20eac686c70f1a131d8425c48d78ec21c3a46ac8d7015e2352683c52d089d341630e85f69a073e5c7c281831dcd340640f87e7010621240de907c97931144227848507992c865d18b21067a2f2267fc72f0e7533f6103828899f70b0c08482e099f30b0c1704c13869a02040418c129043021c0428083104202bc41c824b1fee3e0c0a3907a9043208413080110042020c10a883703e63dfc83b81471fe9339e7c981831dc52f26040808317922c82660c1871fe532ee2b68590996320cc479824b174702145d18cb1030606147ca4cb1974602040428ee503023c42611c0bb010e0dc40054c138a4e067a5e6c56d0496178a42ec087010614745e647ff982621743f6810f0ffd2176085810910b9304e3f18821021a20b2605cf671dc2060c7b44c078cd64a125fcc80b17be23925f0c73d0ec21c7a5efc66b0266042c26a928109752f5e1708bd18e7e1e2a307c081003e0044041860f03312f36252851697932f0c1818f671fe6061c7774bc38102020c83c8f81030e3c025d8c74f0ead2ebe397858e9747020404280831e0641ec0c38f8291f30d7c454487191f20d7c4384b218102020c589cb2116263e640c28f1496432c8483f4ba18102020c83e8f05030e3e125cdc23707151abe32a86ae9717073c3d8c7b10e052de624a844e96eb021c04184ab0a2d2d7632f82c7064a0b845adc793060d2d3634b838a96433e1c0c38f06962706040c18ee895cf01340514ab383ce07a43264a2b81ce124a510c1b726a109ce14a8273143b076c12b4045808a01da4f8c6a319d9227e2e48c4c9113171c2e18c4490ff1a8c62948258fba33dc3538c248fbb1a8c3558c268fb715b42c947cd9f823f142ef8fb28f9317dc2fd84148f8741b483785b1205102ae2ef80aa8f83013c09547bf816e0dba368c7b10da11ef62fd85f081a7034c034478382024a223b4c26503ae304a3afc05300551d6e166835105dd1cae141872781be028a391c46d24751c862b585908e3f126c25d471b8e4e1e8a38cc4ab0a2504be07a8174825304bc00981288e2f0a8413b43d181c2124a1e3c3c7002e0f4238ac0e101451c3631d85a68e171cfc16f47098c9216aa37ac40b01611bce3a287a50b1e189c25c46e3894a133a36fc67709c11b3633b83188d930d2410582f48d5f0d2434c469b859a0bc22c6c34905dd15ce1df85aa8a8b0794165453b8dde1d52250c5770bdd11e628f840b0a2111862bd802a88b301ec03f82ff093a1e6437784ba8833047c26743f78af615e401543f3894a14421efc12105e50ede13c875686f7043c0c543638e5209ba1a2c5770b4d0c2e1628346838f01fc03e830a83370aec1c14131838e04c40cd9164861715b42f242ff893a142a157c6950d2e1122146c51f0a2d09d602680a0849f00dc02d80cb049e087498586cc849f) (ReplayFast.packedGroup 6 0x18402b91d3208e20340da91d111fe439403f845d01a24aaa473c8e7238d08663a284bc83a7074c10c4d298f161cfc17248e791ce017c36a83d31a5134d6351892a9a5334a47e54d318c7e1382697ce1907ae384a696c1f305ca349e67f859496430d4c15f4195816a003c0ca48fd803a003c32986510799206604986d68ff73b642128e488b5f34046938fcb00c216bc1eb87fb09e223f48348819220923f62b191d4901b030405a843309211fee1eb800507a6030405a806123a6158c2b2906b220e38740a688fd0ff61a641d384910bfe20322d7cd271f9647542b1800507a600740078b210b5e472a590c4cb164134a600e800f16430f341e485ff1641349e693890094bf0f4c06080b514bd349e2ac8d149a4b15d42d34b218032003c09581270caa2c82498c6a5126120660a685bd902a1a8c40c45b98b7a18ec2dc4d23805e4aaa690d045029a438a0cac195013d34768c1826523411b4601786d1011d346668c9083030a3c6268cc18703023c2a68ac3e71a29345e0f985949a2b1aa44924d0f91fe203a485c5af1d69236600e800f07a60f34031806111b2242c1d3906105fa45aa680c05f1d690f9e1f3880e923715ac2c748b389364a3a2d7c3d7238d0f9e00c800f07ce23ec2d7812b116523861eb8fda9167018402f891a8b5f030427385551a010f9e1f380610b5e22cc47083d71a1e055c0a88f7309964182687c061208e471c0a488e789963f2a470c5af09e622da459c5af09ce239c43a813309ce0304030805f0aaa39da2d7c5af1a1e22cc2ec801d001e17541e688b700c2017c46c887512160e9c75982fd1cdd22ce2d78d1507ce16bc2ea801d001e13b41e688b307ae471c00e800f11c2054403090609a1f343c03180611a2e409c0a690ca9a2f018c03081512051343e031805f00c23a7c733814f1d0916be34285af1a03018402f8cc1a3aa3b4c0a8906a9963180434c4c238cde1a125fcc10d098123ee33888fa8b5f0304337855487cf203c1f385ae923722fc48d8bf9181739440a78e4c97f3018402f8bc382aa2e8e0a38e6a9237018445f805f1cca393c0a58e8691fb0064007812706a204aa45fc8bf11e305640a681531ed922fe45f8f9702a23da245fc14902ae40222d7c0c1016a125447843e7901e0304276855507ce16bc43888be8b5f030405f80630b5e18748b888eba42e16c490c43e780c2017c1f391e320e6054476f48e391d61a9447148bf92361a9447e48b3917e1a944594ba18ce21a12598c73705c12c861a8922c95f3148434c4a15821a1dec484cbd1059523fe030805f208e3ad40a690e48e131804107870905d923ee0318061059a0c6a478c06100be23c48258eb9029a43a2478c06100be23c473a814f1d1d23c60ac8151202523be03188e58aea16ea470c5d5079922863338765251d1dee086871e8273054409c447588ea22843bd48dd8082037403b48d585464f02469c393082923461cd864c919f014426583ce918f147c2018196918b0f1402785aa8323064409748c18912159a45ac353033e07d407a92888e5b1cb439a458b8e6a1cfc35987d50b161a02458c8b1116a250c0868a4a916b042408789be916325b450a810b15f122be0308141003e0312413c08b104d128e25188778cee1932424c3a7108b15b42c746238c46189493f48418a4e159a41fc4ab09c120e61d285c90b1d20de3438e23054e185a41ac6950d26067c0ce804901451c5e2bb80af0e2e17ba417c40b08a120b6168811b05e50ef61d783bd0055209e0c68785097d06e600981b890430134053470b8e161eb22e7c66d0b9e1a1240fc081010a18041078290900f020404282bb04060a22401d18b1e9609948d443e187c222523cdc2fb222d0f86143887707c2304c2a784eb0f36211440f8081003e004404184f1024e21043f3810b0266302a3cdc4eb18260a1c3cd882f100620e412580b3003e004404284f109ea049c3f1807702663dac81981571cd1200e275882f0166021c011801f00220214057883709e213d441681270fc6209c03b83cd02660e9c7b88e6f02ae41123cdc849182613c43cd47c9817a02ec04380850c7619b4682479b803e0044093828701760dc4590455b82161c7a2a7cd1112510f86688892907c20d3405d8d168a87041c25d448f869a0204041854287c3123c3cd884910ee0a1c1f0885d09ce153c41743e190761e6c4248877050e007c00883e1024e20d40b188f48a9f02f404188e10a9e234a1f0c849050e020401180111a32346c42288cf0d0a347c45783e1118a022c1d183c90ab50f8628f83e08ab73bdc7a082fd1e51123e3cd80bd0166021c04080230022020c297855b10ba346468d8515116a2114472882f119e147c68f83c9091e2314457808b074611cc7a9455b8f3621dc14380870046007c008808511aa1f242ad880311de20cc47088f309ce13b405788d1024e201c45883cd11e206f408583a71f35200e4248087010602140008685003e00442818803024e20d440f87e310420d2495482f4906b020c0408d0f17862e8417e8cc11ecd200e05980110106139c27988e5105e200c03b81bd11ba41f417e90788ab7235404280830bba20fc2ad84e7108a239441788030496058c0de907a8ab72124059801f0022020c2ad881f108a058c27681270fce01dc68088dd05fa2f0a2adcd1f0496))) (q (q (ReplayFast.packedGroup 6 0x29a6bbc2c3064a0b7a468c39911a135d62e086849ae335c41704d7382be144a6b8cd6b0e7933962b886070bc1332e67286a5199535b63d587ad0e7e1d846b682e29adf089c2dd428b840e0a2a6b6c62b097d35ae3b084c09ad30e6c2c34d67821e0eac2604d6188c6105a6afc3ab24c9357608784589ab7118c24a4d3b869634ea6acc5c915e1290e2e48a429aaf4d9c2318452885b021c01581250859106629483c1083135561a58a328f6b1ed43b688449aa732043518c7e9aa332043528c7099a735446a986a319a5354e66a8d518d4a1aa467b4d4d99a21a946794b0f961e30463528b24981f303c35486ab0d463042607cc0f0d4e1ab466b4c0f98521a946074d4b804a009c12f80c326cd35160138017025532ce3038cb29a8300949444d3f820e0b8269ec6ab183d121e24380c49a770aec14941e583ca2c7a69cc7610f5534de3e887370e8a0b8431584ba9a5f081c2d64d2b8576081c1494d298a7248622e5c5cb10e1346e8d290d90aba469a68ac6071899333e3038cce9a03181c63c4cef821e04344a64c8d895e1932621c53919192f7e257813d0dbd24f6087810d12792f2639c8798950718bc34c4a5f97fa1a9c6404a218ae2199c492c2c511ad1dc63b887b50bc9236e49286ad11b5249661386a5181924761d39264922b4d7c60f490d864a33e2108c3c3042216aa481ccf30d4633c247fc92b0d46249247ecb250d4e2ba2473c6a31649236e66a86a71819232669484c0853b078414e825e91732c943518b2288eb035423a48b58a4e22d244fc20915051f1e07987c6811b035c046489380ba2882444c4650aa91e260668788909f11c400e400d80ba003238bc6950e2d20be28f882e8947194c251481f8b86227a406c49b17bd1ebe0a987ae901314945e447df8cde346a392c07b1b0d12862fc84a08dcb0a7c13b4347869e207a137c29d0dc9071e431807900fa071c2fe85f9109e24340f9826f0e4a4c441a347d7809608523abc091082e1294216c393099d0d8e48186a512590d1e3dd8892838f218c48e8363083e01ec03e81c7109e1814449842d058a1d5c1a341c7923a071c1b147bb80f601f418547b988da0a84062442d80fe01e403e82790e9a1d3c137842d0bca07b41cf85690ae216a42e689148ea31a8c49641c780fe01e4300890d038e1ee43a8842d07560e9446d88b909de13cc48186a9124d0d8e1b185ff11910d8e486807900fa1f5c46485fb123a213c0e381f306c61eea3ebc60311911ec632485ba8eff15dc2fc85a68eeb192c18d470981c20292382c04f02591bae333865d0cc633ba368c9e313760eac4e04635988e222462141d581ba075230bc0432485185602e908e8b7b129428945658b0200aa1f5c0e507d601da25bc1e10dd5015e0ac805687cb0d3c38440d38bf6160c20485ee806300c4069439783b208a21bac6150186185a142c04d013d09ee02383e500ed087629681a2811b061c046421b8a52133a0c9c49d09710456388821a817f159434c40b5a3d247742ef9188811b09a4046401d803a0f5c1ec9214803b48041ed9204800b439400e8d0101a200140188061016a045405f9046822b156440640c1834e05f205ac01d01823404002806120d2069c076815301a200c41e980690fae1b04361855926164b443ba811509a212dc27b405781a201a200ec00502fe015c0c3801d1e85018e28f844e803b00740608d0100c602d400780a1013e180c00c817b0a3e017c20e84371a5e1a62031c0b5001e028404f8603003205ec28f805f083a0f4c22488fd0d31015e0c0909e803b03046808005016a0184007801d00ae05fc0c0819307ae018c68c90ad0142027c21b82852162422403f84570efe3ffa0c9cf59032642ca05fc1a70fad015e680800502a6015c00e855901a200c4030806300d21b1c38281c9034e06947ff406383263d0a00ec0c10d2e015c2b386951a0200140a9810707a6007400c800f0112061c3ef819925121434925806307ae02fc2de83c8817f061c0a980d123fe108c368406380c20e5c8344057818209ec680800502a6034401880bf00c6018402b80690d824c2c31a916f20d242cc10e87af06ea0bdc1b9836923e118d6680800502a618d213dcd01000a054c0c9827b1eb218d6406880884f700140c3827b1a0200c400c845d101a05d41cbc06322de069c0a980d1017e0d349df92d5072e47c222ec1a701a21f5a13dc061208d064e00c819302e9030606081a700c206ac52f906a81830f4c06080b5092a3404002815301a200c43d885591a0200140a980d103920014680827b030e3d0a13dc18102fe02d400c800f0142149421f843504f6239c0bd80b5001e028421a852500be107422e86350ac6144222ec0b5001e028429283d308b9239e02f841d07a6361422e427b816a05fc007809f0302054c068803100c6018402b801904f60a140ba90b121124254856908f1ffe0e3c9c980ed001a1b0a406c55d1a29003603e81d7001916f627885bc8b5f191c2674005800a340222ec699018202d40cac443092100164738035000a16bc030845d101a23fc2ac856521ca03440d58fcb208e37dc34c8d2b1a6e0d3c0c881950fae427c0c18f429a6f006400781249a57018482380d102fe1f5a47fc0c1101a02d4695480d91ce0f5c8e947d7829a1f5c034445d91ce00d41eb85af07a6) (ReplayFast.packedGroup 6 0x14d44954fdd82be0b227ebcd7303113f3624d84d2926314ac93643e787ce24c27e2c2fb05f240b27e0c149028e3a4a7dcc6490c760c6a7d9c2c50d65028605082929a570d2c695408d806e023209dc09d0275384e2e98e128423180c10845738bfe15ca417c5fb105d3d4e28d8f529cd7148473541ff8c0207fa46cc0f30281001646c8004889b0d341c2444b889a1a4c2254fb180a2498c09348ef837623ba7d5c04300ed3e7e1a7820305d93e5608782ca9f1b0d3c34c4f8780a20f227c1d29124ee0b2a477c49d021612ec3c2929090f30b54169867511de15d470983bd10f23b827c0c04d00a206627bac0830102067a7b6c081010e11427b5c13d063532367708c8c902f205c453832d10cd037606e80a29ebf14847af4f698c9218ec18c4c9b8cb2326a7b3c34d03e925e61ad89789ec315242b34f5f832e03125d2c3c517493d661b683189eaf1294254928883ff15ec0ff85a6995f068c0cf80f50f813246028812a99130b549444c29992232246574b91972230a26efc4ad0739327633b8dde8dd71bac64e4f3586a2068c0cf81171e6909b6125826c9ea7151c38c4e87a2763d2c133918a974722fc7438ba31ca11cb639685e29e1715c41628d0c8da71b4c785869e9ea31cfc3ea86809e730ed425384ce9e6b020c0154f219e4244a413291209e6345ec88e82691e6135066a082569e03021c7804a7d86ba0d6c53e4e6b82e639aa797c29504b521de25588769e572b4c34c4f29849a145278dc295053617c2788c29504ad3c3612583409e174b2c9be82650d9d3c1e0ed825c95a72b4c0cf4f01872600aa77dc41b0af20e4c2d54ef7853e097a777d3b90015370e1cc841483b3133c271863d0c9612a491481d91777050418d470b8ca22eec3288c8d0e15326e3758c9a97cf370c28b4625867a18925c8cbe706b22e425ddc2cd10ed05960b2825096a32eec5a84b2986b62ca2776c31b1dd303fc3264ee787b63ad2646c67719193b9608b802a9dc70b3c168802a974b0d441da8ba49dc30b4c77047a9809a1ea226fc4df09b61932770c2d500552e960908ee096a32e941af8b50991314d46444ee1905a0bcc167802a9dbb048417a4edb8cee12bc16a864c9db3127c29c928e9d57192c18b4b2f86b60d745974bb986b62ee24cbc359132d3a8e4e389d10a72272274fc9d9139f14c44e74b97972e0d7c5a14bbb86ba0d6c59e4bb9977214e45dd4e8f8ce239ca746c527146503de07b80f90c993a0e2fe86870d3139ce16a8316827714b409d4e6f8a421442599c2c505862cca735c4b30a252b96572853915c5327632d8c9c9ccf1a8c5f24e598ca239362fe83530d0e149c34c4e49934a1a9c4fa4e1d803e3872719c4330d312a5656186a71529349e69382de9c6313c445c4bed97da2cfc0998998907315b441c4e2f8cb219746524e2d8cb2197c5c74e2b8b862c6a2f2c2490bc9326e3308c9a8bcb0fc42f24e29984a0cb44f94e27848a01141204e258b8a33aa710c49d0936321a70fce1505d92b461d58ad09c3b00440958dbe9c37314c3538bf28fb72b040f98b228d7b1f6c0c94543845e0c6a26ac49b0cd604cc35e84d502be1e3c0ce87450a8538660f98b249b5702e42ab4c2d98121a9c6624ad1874e30b24b6c489090203123b1cdab15a20cac4b6462581de1d8a2bfc6250b2115962bf85649c2f0ec42674e1583f608240154e138cea089c708c57f0b75383e2e985ba8f6b1ed46f9445f88be0fea35ec66b0d7938366648e0b8d4a338a615c3ab074e30aa704c2c306462f5a3edcd390fb5235e46b84be999f333c66a4e0782be06726ffc5c110e137ee0f682ec9bf314cc29a8c86984333146108ca4938f14cc29a89c69be715b42f14df18642260a6f6c7370dd9121e00a8025025511fe23f84869bd71714390476f893e14c43b78c209bd30eac0c98de79a7216526f2c19d033e378e024812a919304344644d0d893634326f0c0b90aa91c2e25692348a0f1c2c283409188d202426efc4ad0c99377623180909bb71a1433784f69bb3127c298926e9baf18fc3424bd7821a2f5a6eac469082d37462ba85a89b9f19d42dd4dcd8fa21a026e5c01500520f226e4c57b03fa16aa6e3c5d70b49371629685ff002e026c1e18d569b8711a42aa4b798102021c05980bd16f12c3632c865f0cb62e12583c14104a12c065808b0d0a622c1a580c5350a662c026e0c5330c0e0fd490f4dbf810602040d04d579aae114245ec45101c2125243cc20d0b51205645e8879102a0c8c00245b78cea089c2ba85cd0b6d34fe24c862b1a7e133a6ddc5d110e11e669bc83ee8edf1e643b7926e9b730e4c20d470b8ede1e62312c6250e1536de024809e9b6b0fe4270490d821224326d8ccff0e4136be02480df013d324629c8533192136b60c784ce9b570c9419889829b530b0c084832324f2062a6d3c57b03fa169a6d2c51d094a368e0298da1809e133a684cd091089367e24d83a71092342668487aa9b371a5c2294d998a5a4a4a6cbc229047d33363548ccc9b2b043425d44b9893a0e9c25c4d9387561bca6c8c10b12ed363e2c78d8d9ad61eaa6c5c671062d362616186690d6516ce2b886070b6511862d685a7078611826c3c2c305bd361611182509b0719d418d4d818cea35ba6bfc3a709812f5e5eb877a9afb19fc2c84d7b85860c8416f4d798096)) (q (ReplayFast.packedGroup 6 0xc9c3ef89c710150936183880710de093403287f1114e0d1c44e4807900e0f823f8c86f060e093403283730fe224a41a3c0bb06d2008411480bd010e021404185c10486215c10190a90d0a19bc3e487df0aae187c78b834723e6140c43388468fe302ec183837306d221bc0108229049a01942e0891910e60d6412187f10406212c12589130f921a12437c5c110e224a242bc85711f221ba42bc66506b221f23f8c08523210c1e126830712511e4e870814d208519961ad835d10d50c1e2e088df0102007c0088083119a0664083812b1742139c18386650d4e21f4434881b11da22641638359059619ac0998b5a8ccb1fc43f6832710ad0c1e42c87f510de220445487f1058a0b2c3c9866506be0c1c2738133113523ce24f8d88803b170400e48df81762e841b888de919b004400f81250102020c44a8011003e04942e087e3003e2e841fc88be90f7339c7bf41859e1e41dc0c28f92855b0ab41364867910e092c4794347a32e16c48a7424d922e0932147c5c10aea3602126c24d051e02042e0887b068e180469590d50c76219a43dc0bb01660f8415f48678d0a02ec1b4887b114e219c44b832106b246ea147c0bb06e20a3a465c6490b51229668e8f42912b34647824855919a215471c82631c7d215613282671d2d0a3e126828f112a1a9c43e88a511962152452c35912fe248c04080850496489c799917d0eaa09a439c911f1af6082c434428f914a020404283e10c020d2c14748cb8102021467e424d849a245c46589288f6318fc3d847df810e020c31e88e90fbd232e05e8087010635d431e866f119623dc2aa88e98a36145a465cd75010e18f404185190176008433682290c7e0dc43e480b30022237c46584f500ed232e05d80b3003e004401085c1119623a434986950c060afc120821505de01dc7ba84f3024d23a6040801f002202140108d050d2e14a429688e9046e0a3c10a812705dd23a605d80b301020214474824091970dd446547f18fe221bc19187f48fe30c8419687f0922f24cc49448cb922e232c043892f120a247c6e088f49a0b021c040844f07d22de2499c5c11741244605e80bb010e0214682490789960f3247bc0bd24e6154a474c291057d237e0cd83e090a3214448f824b1129233671e8e9504d23a92126c8cd1bfe020c74080811c8a02ec00f801111be09341b688e9182623dc41e885d030a049c72b48e98176225c1b68163182620f246fc0831d0202147548ec1067a225a466c917226a24a2126c9331222107405e808700460044041890711d209342a9851f10ba23341e788df07563b1a474c0831d02021c7698ecf0a6a23dc47484ab0a3144d62e08685017a02ec01087c90ce2187c1148ed79dae16c47505129829e3a2a230c5ff08c144862ff85a4905b0d2441645af8a520efc2d78572a23b009c2588175051935be20185490a2125fe0428087015d25964b2897f021e24e2319c2270bb518be319862f1add446e2e189ea9c5738ac58a51198c520b7a7fec43501c23ff2751d2cf0b1d293e527810d14313a7e7518e9f13b9058606d8160a22f14a4809510fa2be413c18191c28397194c1a981caa21b03dc01551038ca60c6c77684a30281439e097828ca1bb012405350d5840e434e30085a6991b32340154dc38956370a867c1ad034a06c480a50cb80b2016c73850c5835a069473250bd8d261a540cf50bb8ca61a2428e869881bb010406e50b980961c52777ceef0726002a85bd26509364a0a84dc35f058e0d0283ec46d2601214e84d8853030a41f2858c269019a496a855c5ff0b59428629584cea137061c4294eab8caa0bbc347864c9b8f17e46e34b9f8c7a3aaa0b4c37702d12d2e60e8b9f06be2d2a84bc0c900d5420611382409f170e942c74f17a41e45b42d892109e133c240c281811e2d3c26784818721013c167828eea9f133e240c18f9a9e0b3e740c18f8a90a73c4c0c08f048f53244442981f310cd15062a087a8a12b0094092509380460f2a848c6a313e9423e3518a70a11703dc0925089869a067a843cab304ad3b3e76985031d9d42162d08dd6a1072acc3744ffd88c612420d4c1a91ff918c69728630a0f705d482dc01320b541e61638342a0e729e41658a8e9817055445f8c0aa0df014c01583b51bad419e18683889e0701f403d8f02a0b7009c1e550498052009c16b8394826b069c9f08134a033407c17c9018a08341048ac83032375410617e82fb22c540fe0239246a0730d4c2fe8e8ca06f176446e40fb81f60502819c04324b924de16e8155030e24da816c043025540261cd85170a2616a41c98dd49fd717e47f541158aea4022006c00d0229066e1a5819aa057237411f502988160a32598c10d166115fe310857ea04f0b0c1928bd688ef115c23b4dd780a6085210cc78f073e0862386c20b1bae0bb434a870ca04704843ad439b8c8e144c28b839b1ba9404e34385fb14651c363868684a0230d2408950098b9a169a802c3492003082c0894fff882614427fbcdbb0baa2e8436e824087a310d41e847598eb214227fac5b123ad1cce02c93b284b71c7439940ef81de06940b541e984b6095c0f485ee868b17e42eb83449fdb17f42eb8577040e169a7f5c5770be116f628e85bc9fd31d143b54be197c233e27f1c5d917410f9e48086a907cd238e2e985b887cf238c48083e71202) (q (ReplayFast.packedGroup 6 0x287a49dcad91276259a56cc10902162b6257ec34b1f1a2092527cf93149e042c0848afc9f27270c4a5810f12e933f667e89f29ab335645914a2986b60d645144f8d89d60d2c46d4f7f9f463f0480b4f7789d6236a7bac13724f605d2517c3a7121126462ea90d492772644517810d12752646087810913213cfe7e390e1028e410a781c233053a0a220dfc9db134a06fc4a44bd189822f4475c48df82ea3d4a38cc4dd02ce1c62466c8cd11bd290e5218a6296e305d428b4101820205ea269c49f0a72134a32cc65f0cb22dc2663cc29198d232e10588ca8c5f174c3174ef1880e4472035c3db00d53bb60738ef09a5f180c6974d918d0e364270bc5291c2d1b4e97a86d29adf146c6b74dc78aee371a708c687207100be0179096987b19cc70843d188c60f42077c18101dd1bae33d86ea9183149446043f38a3a0fca1f4c3e911052f662fc8bd8987701e4781470d8baa1c32619c6870c7219042dd837483b3148c0ec4ad385aa3bb2398c45b0e6121de3478ad28f8f004c3e348178d1221da332c665102d1bae32c86ea8a6b30cc61e853518753cee027928a9e670e0434c47758c7a1dd2485c90b23a5159608f81190ac93ca65d7891c8a13127494385091c0f041c7034d2f8772175c6974e398bae38e2792c22704a13c5e94084d69e1f0eac5d78d5e9e0b07f465a4baf975e1e1a145c60106960aec1454ef5821e0622779c3c7079a01349254c258b2233fc75c4b4f998a058c538432fa31a3d3413291aa86530cbc5748b2306522b52197cc25169e0cbc5c64c2586420c946124ebf99d6181c67847938f263ac2691d0ef20a2053475f405980f201640648d229de3119c24a4ee988164b8a767cf5f08220312417c40b21ce12cc0938051009220ba6ffc5f50bde0a8430e4ded899637fa483c051120d226e6f6889b1de5056e0de813302b53b2602884cb24c604aa75cc2c505c53aa62ea8ba09d4b08fc0ebc2a3045100360eb800c8e170b34385497b8bf225ea74cc4ab08f13a5e0f987a50e6e3a5688c859098ab44548978303203d30ae6158c2f074a3152740c34d1ceb0af41c54e5b8cf6334a727c4ed19a507260d381c8818305340604a398212043451c4e459a0a161c9388015024938fe2b586670c59349e1628d269c7b0d241c24e39877242aa712cecb08463b22711c8ad20c537fe0288d45079937b6044889b203609a4818403b811209947984039805e00e401d8e989b830054012812688c300940148dcb08c20f326dcc5d117412fd61ac835f17e92ec623184148bc7067c024819c8683178c5d883409b2317f46aa4d7b81ea05ea0adc1090646056c6f68cf89aeb2cbc5a24cd79852335a31ac6351aea17242e38cd89aeb38946704cb98ba6091a069c02904ae097415080d2996b0fdc2d44cb3997232cc65a48cba52e175c4654d2b8b5216b4324869505e534861d5858e87830f0410d4d1d86924044027928c91c7089c471433da386462c19e90a69a330d3c10181129a0b009c00b81249a07340c085810d142d340e526810915f529de53b8f3f1e4a098c79d4cfd94de04245914cef8d2a0e0a673cce71eee412c0ab8e7499cf339c72d81511f9d339e0a581491d7132ae2988ca4990b321429a8caa996332b46fc8cc498171a5c1c24bc7804e10525e0c63d0c960c625d1c65119612e761a68174972315f42bb85da96ff08cc1c14b698c0612425adc68720fa388a5a8c0e7247d2426087890909812d2e32a8f8c966f18042d543df86a20f7a59ac77f20112ca6125909a952f057c1854a9188160e42544c0e1013d29fe324863b062d29f630082070229263e0948ba2914f10dc6dc488d911a229c1ae835f131d0e1e1a6838694ef29dc8c08267225929de13482652249207e1a4928c8c6b18d440f8c50938f0dd430e846b0be9265e20285fb043d25ee2bb85aa92a7039c4a94979a6ce105c28f85128f3b05443ce495385364e0a2dcc23d046216e24a7cab304bd24ce29184ce8e670354399492381fa3ba23afc3950ebd247e05c827a80d700cc06a806a9233036c23d49178a8a0b2247cc2ed251a013c093485390a6340a47bcfa91f6e098c7df48ed96962f6c1ac8b8491bf2dfc60b835917a923364668b4906be2e72466c35d06b62cd245fcb4b06ba0d6c59b48a9915229fc544835f152d22a653e8a8706b22a423e5c0db0f95229e4468997134d0e5e1cb8246911b22344c6489d96a22e4244dc89b04ce098c77a489b9de2099480e48999116271244bc8971132280408689f8913304240858a76912f254c49a810f129d1de6690815902a2403223bc42108ee177c3bc800907f904b6028812c88ef108423b488f9f8a202a446c97912f5222e6778d9114350da62a983690189220e0728faa91030d74594487d96d22f041ac8bfe90e72f1c5b88359180921be357834d025121ae45f8ba31816393c0a58e6490cf07f43bf4859802a00a41e648478242211a42bd27d05c5212e1138244908f0d442958dbe8fe317fc3f847f5893a042c25d47f18a520efc7b6424d9a2209323efc6011a55199633287ed0cca0ccc42c4665865e0cc43fa43698d1202f404380831e510d1e13382651f490c1e3019232849b245c4378307017a02ec01085c1050e08a44038369049a225c440886b111e1c3444685c51132220c33284f509da46ec342888b0aaa) (ReplayFast.packedGroup 6 0x89c33a8e5b19ea172433d824d0fba2ba43e9862f1486285c7098c508c5f0934317889f1ab12ba652a889f186d1f4e3ee8e5b0fa6290c4a48a35058a2ba42778a4c95d30cc45eb47d399ea1724126889f10fd0cce19989a506622ba2199c3330fa5403608d802a987b0af41c4489f869a0e141b3838b057a120c420837f11c521ee2a485111ade210420684111ac118be33a8351059a09342e0875b10f6044c113889f063630f40a045818b82089c61e8675049a18bc6c088e30c8219242be858114fe41f4980846717be077c03982430ebe0fba6d2c6530d1236944af4fa582320012628c2cd103e3144079831a9e8b2b4c5dd4e478936043c42b4e239dc20de2628ce1520212d761638133180e2d743a181071c4530d629a85330a7230d25fac2bb205634ea5a5c52516952d5e43f8c508c27184430980c4910322045ab8b3e972700cc22e4b5791022fd45c948819f4a0d644408b56959340346ea497d956609724b4c1091f891dc612587709263194c49848ad92fa2b24193896890bf04141e0802a8ff705440a58e5e884f01343954425867e17da211c8ad0ff60544210c425084e108c2108f40884f47242138f448ff7217c3fd8421084e391a212cf4723b610948e5506fa5120682810d28921110e561ca800492fb0c84196897ca03341241e54c4786a6311a80bc2431fba09027ffc2430482011c7eec0e300ed3d7e46e81f48c6718cc12342f39b820bca79dc2bd0d61323606f80a4800b001464647b9800a1ee2259c00509650de600283789e6b001479d4565800a1592767c0051d9d32d60028cb488c300142304f29800a4c923afc0050ebd254e002895287ef00141fb4369800a0da2358c0050d613c16002906e9e0300147af4ef3800a3c020ecc00503b13b960028f348e1700143854ee3800a3b8a5d2c005174925b6002896c9dc30014770447f800a11fa70ac0051c2910b6002842c877b00141de489f800a227a1bfc00506fd27f600289fc9d27001491a40c5800a0312241c005090500ae002802a9c8700149144e3f875626a25a5c603169538960f98c249b27364c6e64e238ea63f740ce4e1f8c0635526bec73f1c7d34d60f9810f250e1e1c3c5872f0e7e0b8c17286291af9343e1a6852d202514ee0b187f50a7641e2136c26d197531561a482bb0715311e301809d052109b613687ac918b0f1446284ce9863029c4108049099d2a460538821009625ea24bcef3092d1aee2fd840b152217cc2be86ba95a3147c20580ad0a2924ae6188ad1188d248e00284b31ffe00aa19fc005067d24060028e1e91ff0eac5f548fb800a07ec70a85831c4521be34a886e916f001478247698bfe490218ac3150ed121d6002811d1dc92196491814090bf3894721480f9cf2056480b47e9a25239c23cdcc550f36406481047b582a2053c74943e78bf6149435743df869a0e2a030c12107be192c850405fa18244e42ae91368033042c2244005800a0f9c47f4005800a2404352892a801f092c3da40059a6a018402f8019001e001447f880f10ea23ec278812b10d500163f488ff116e1c342788004902b0e9c2b58f288fd30bdc68788150fd20c8c40747e99a1e13ac030805f0032003c3f4885f026639c4278815702563dca40ac81510c944362fc86988dc7147437150e78a021052870c64b099d20fe2a3883ea18b1e9442250a986a602743018292a13704841a890a1212f192c1774ea38936199c2b583a71d4541068209054a0ef36342ca502f85f60be48174effa0ee45a2686c3a71a1933361dd8dc687cf13b427a83e6909f213c90a4b099a4247f2581c5ef0bea0a84843484f909e3b52580c63b0b5121ee01380190eb6227c0894729843a14b434a8452830b1a8c666418190f606140c381811dfd116e5808b031611058622d8160819b03347a380db1e79033606680cf234909b6394826ca0e3022c775504384c63c7a81ec3cd079217fc692503ba1d63d240c190a48cb3197432c4f3780fa01e403f8f36991b48a42674379993a32321bbd03d06ee0de481d503da0860df481e4ef98d46319a711c6890c9a12ce25984b1005522b64568e231df2109c838507f88b6115c9084ff386960e2a731c577145237fa5adcb5b00152cde382812d0b5506ce2bb8b36835f431473d81a71cc506a60d481ad034e06cc83f41a9835206940d7900a835306a47f94eb18dba17c2729d0971d62052c7295097829205447e34f239ede410c0ab8e6c999f333c6684b1184de4aec18b47b9810a1ee24b3c3ed1fa511d60198474924324844b38a3684cb448c791826522552c0e58885391605424e2998531187125c632989708f370bf43cd41ab835606d480b507785fa4172831c05f0086443281cc583082617da80fc411203d23ae4759178a063340c4a4810f12e520364068ca2868f0d1c775501f8a36152428a501d85de0b441fc40318d8e00c280dc34f04060bd275fc0e70929348675f8cf688930eac6c68d20850b113c1428448a01b34143ab4b37840e2cda7c5c5c50ad63e2a450c49f0a622282804c58503d512fe5d784be9b1f0e9c6c74fc59ea20b2a7d2c88117552266008909288d711ac20a488b91162264528810915fd3e4e00f81249f1b19243238a41827a0412514c613043d1d660b1849d0eb241e2490c92112cf28a44b38a4095b3498c096496786be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37e46558cb0a2db1a9462951698fb21552176c2ed05de013c9214de7874e379c48e516780a2241c01381269ba32e8433882cd20220d241178a1487cb1314326420f87ca083c6e882f49fd30e8c08583dd1fd2130257cc68915f1128e1fb8ee10945446e0b9802aa113181c5c150838aea173489048ff874a23fa57cc6010ca22be283cc68915f137ee1608dfa947314349a3457b8af60bba4cdc1bb038924f649e8a39133540c60a1886a9c2f047c08c83f69a0744740934cfba062340c4e04ccb812e002a437c2970451018610580608af315cc3f885790b5d071651f81c514c115ee325857a89a7198c2694461804211822d3c68f10dd06160c28cca80c3169c423806087cf1a1c1f34877864633ea02bc03300ad1a36346887688ef129c70b445788ae11da47cc2cd11f100ee155803a88c300542304879a596420a317c5d310f117962e6862e8277311c2f2813a9aaf01246ab4dd180a22ce22c6cb2702860b442c64ba58b9a37422d3c84717490ade2ff85a685230a4c14882b704bd105e6d28417025e41e2813c2b7048126de1d383a5136d3b7632584a9094e38541784bad874e0e945d64d6592da159a645c3511db9232e05d836c8e4f111c0fa467d913e385417a457b859e227c1e08ee289ab0d2432584a9094e24021dec20704270aec12342018a4e3d9c07a9088823b0afc642404d809a396a030c12100c242841098200809b01342778e5b223e0134274857b077a0474026824d0cf61a8c64590910cfa121441283510a4e0f7c226884105320af429780c50a92331426a8ca48cfb1a8c645867f051e19ec412852707be0aec0a28ca50c0a04cc6b286ae823b396c08e804d09d215ee33d8d53051e1a8c33d88b9194a409c5c7411d877a093402687dd0d924a5c465811d22d109f613e8726877b01348b3867d0af619f48b3804d049a0ef43ee457b877615ea1dec6c9252e232c6e082d10779322e1478b8e8cfb322c33e470fa236278a33ec6a30cf629c46a986a3051e2e3c72d86a313ea042c351867d009a13a467186a30cf6329438f849b0ec245b4481856d0e1d45b61638be4a2d30ebc771516791ce396c02684ef009a396c274828f225b1a8c5c78c81194a409e81389f4991744b402645c393e2170c6714b6b8cba197c5b548ed85862cea0fcd2870e3e322a050c01503f2028245fc8bf11d932161cb8244988732142998c4297f704dc09782ee976f2fec1ac8bb69e3f44bc10481fb1e3d36d62558e6b1b6944be1a8801b05ea04747714f1f86a221d477182ee85e70b3c1794ed189de303a6b8c1f301163c7a3b8c2c70ee1171e0878d70809b21fc2e3804d13e108061008e42809b21fc0268a7d1da13496301897096bb3ffc6e8404d809a1f72395cdab0acd013602685c919ea34943518b25009a396c395912f0cfe138c351834d0a462f944fa8ca516ba0d5c1c2516581be0dc41c3512f851e3b9e3518b8e8e5701347688d25009a396c773828f0cf61a8c45c8b8f14e22b0c633808b13ea36a40af872b169f2d3c5f24ee78b820134768862f8aea18ba768c5c919e93b1e56a833113113496126857b0d924a5c600c3b5059e227a564cb1d14f22b745948b24803b007476383d51da1232677391d28e57148c25285bd0a2e1524564404da23e1f7460088c922ca44bc105867b0b82374469285ff24c6013400b839307be1cac27d90bd01624a228b2cc011192082c2e08d250bfe3744931834905ea0144093503d82be0224844404da07a3e1c0268f66a2c704a4775515ba06235c2464c87f22b607b460085750cf6170445c86a322c623244fa5163873e0e8c8908c66a2b730042e08dd1073e0a3c33d88b90d4619fc5c782c31ae204344fa5157858a391a8aac51b16e1454e1d18c5aa2a31a9c60a4e93816e08947134c018d46300262fc3a318bd300667185c918a5166e328859b1d252e8e1a98ba28cb7197432d86ab18011c5638a90bca29f0e7477051478cf613ea89ac0f7024d44be33d84fe8c5f0efc890457b841615ea147c62f051e44b633d912389de334a672c3f119c9160625384a91db50a3e89189f1051e1602317c67b0b0218bc80248c986622322317c62f223f19ec6a9462fa122447c3518ca5066218ba895c52724d9426612581632131401645c9005104944a615d83dea23f396c2c0911f13e2171c892c6a309d2314a891c5c710fd447e33b85c111cb089c4724edb841a07f40154d2b86ce09422bdc24d0b8216a469585798af215ec44f4e238766388a6fec6510d0e15dc76d4093812637f2749c4c30c991c2e74985790e15447693880f69287250c4dc808b12b544669388eda8b2734e42c950c18a361a6283dc013014541e62de84691b4940ae722908a8bc7178c0519088a01b37740054f9583d217ca709c6e320f616f26d2c4a50a3a35665b880f50a2d285650a831a98a3390c326445b9d3e0cc422d4ae9809a068a521c6530d1212943264a178086133a50ac2cd028203cc177489f824640322c5c4a51b49160667a85c313e2162c67a85c90b0221fa2c5ccf50b86162c4f847d381f606722c5ccf50b9221fc12687dd0b16089c33a867b1c26314445c458b8b161a8c652458b99ea172443f8e5b0b1613bc19886a3190218be50a8be48b1733d43178e5b0cfe264c717858b09de27022c5c2c509363e542c589088c5f) (ReplayFast.packedGroup 6 0xbce029834905e64044166867719a6139c2a1cba105da150a179c2f319a6014c337884f0d090bce669805309ce0d2417a8b3900220bcc7ad82b9057a031444cc7d91c79212e1ff901c908f278c1d389c08f933dfc0a9814d1ef51ec68f68ec107ae47c20a4c06f02923a2c0a38e568dff234c6ff46af91c23f920a4c14911e23e7233ec027079915ee92b844c899b404492b405380a613341ef857b202208e45d0457b80a615e622684d5a4ae0f7a266c05307be113427d902324ad089642381210af5087e7e08e788427155c2b34053844a0d240298e752139014e11283490dfe1abc37f8053044a082c0fd8213100e226440f83e70bf61332109c21f0692089437f81fb0af213541228e350426014c86785830cfa3a147498a1d0bea0dc4677467d804e1a1c1a48655059a22ec3af45799c6a021c1c990ce89ab082c33e822500a6087c37f822b05720af43e4858d100e0d240fd8e35219e0ec42bc86350b06009c26a8b5704e617d42fb869316e2109426588c90e46453490b88c91daa38dc4fb457986921ec42bc47c98dfe0894265881e8dff087c33e8053044a0d2437f901124be0bd41238243100e192c1678b5702460ae415e90cf0452285420784090922007237fc21f00a61a1c11283490caa08240fd87c9048a212c742881f059a1bfc08d8087067e135432688bb861e0e0a37fcb91010202cc05e86ff0922007445d4b91903e046c1a484d5219e0cfc1ce484b843e1f240fd820900a619f411283491096201c26a90cf142a103c2048e7b188128562be839c8f93014c3e48349044a07ec1048087219e103c10f8409057a124400e867d16ad1f2611581fb0412014c11283490f92201c26a90cf0b060e723e4c349103e285408d8141059a0c6c3ba863b12220e7486746ff8bf642ba109c203042519f610f8053044a0d246f486850cfa08240fd863d0c761f2437f8ba5219d087e10f82250692213c357c4cb05e917a685a89da843f014c1128c011722213c4bd85db0692497c16782f50246404440390cf0c7e192c34384c90d5e087c1ce85e90b7d087e73a8233043d300602982250692213c808925f05ea201c3258649059e048c8678f5b174b0ae415e8f1d073919f61a486850c7e15e626582ee80a708941a48c551ba2148c029901124be0bd41f08645059e048c35790cf0af20ec460086048af3014c5d2823f0572425c9e58dd118aa014c80883e10692089417a812324be0b3c8678e75174a08fc15c867d212e4574291824309e2192431f85bf0bb615e40488566a2bb1034062514d8d4627d41958b8ea12f014c112925f0692315417a81230c9640441f082cf22f2433a33ecba500a63744112852324be1914357824318aa19f25d2c2251ba2014c278834920222e9484b838305460dc284bc23318812e966e8805324be191462a82cf20220f841a4865507160e1414b81d7174a02fa37bc2fd00df418437b8e7080a708940378c551ba2014c84b5115844e285284bc5230692132c40f82ef07c2191477191810d5e0ed4302406f9ba20894278884f1882315442782251ba20d2429190972202046c2ac83730caa0b642b1838b070a039c14c8bfb1e520504105822b103202fc45d8d1100dd27de4e689d70a7227da880cadb071537466e884fc9a2b10cc1ce4c4f9a2a313a867cee322e942d623989ba899b13341d88b79113d425e84b84cea15f14a422850ad8a464952849c349173539ee73a8490844b0894793482d8bfa34ea112c2b9044a404484947799b7613ea158d1590b624762112c2251cf5073e0ac8151201d01be03781cf0fd23ad20e7c77907b206be3da91d680df01bc75a833b056206ba037c06f105a073c86790ac80df0f64037422584722e8427d421f844a087c06287d919dd3d6e6dd8e3a843f184c112821f1e3b103c06246ff974236ec74244258922119c79480bd084901be88490b50dfe3d6a001c06f0006034478e49c7938e17c2150c2a104ad3d562f885f3010e0cfa793c349071537a6342863f24bd26b64d789ab135237a44d64ecda20242bc7aa86ff1d99223e92f82cf1c750cd617e8334901f03240688f1290174454793826722990c0e447880b209a0c0c8ae47b58f6a203a8b5d16b1d41424e1b88e3c9cfb009c00b81269cd32ce417a47b7a54612423cfc7d92546125219ac3350f3e1d1c73487b71cf902fe05f896d0c09310600e8b56942b0d241668675142930d615383708a6b30d429a9093188145ae8b783d722d53a1612281d7070539ee92b8e3c909f0d2495441cf86761d2c38987030d8e000c78c80d1039d007600e884e9ccb054483086f787ae41a20d7c1af06761d1c9858e650dee032c0e74e3b9d4a0e0a369c6d3070538de0ab81511ee538d6028805305e91bde71a8e3b0dee38da732ce651d0a1bdc73d5185a44646742ef921ca307328c661853919ed4276022807702460bd2464c8c923ad20b67a0877921c61bfc84e467d8692460c2b1838b047220b492f81130c9619241678137100e19f42de839d086637728c1c34909961674946860507c24606265857b876215ea8bfc5ff12e130fe8b68c3e9ba33744658ce3d06924b7a655ccab196145f664786a5194945ee4fa86a513b545e6324839ca2eb227c1775173a6762aea6fcc10b1b1b0e9c6c688489a2b34546294cb1991e335429c8cb09957)) (q (ReplayFast.packedGroup 6 0xcee19d858d23ae44240a7906c86b31f1c1fc42878a46159a0c1c2f500060dac0c18011003e0a1c09384f10306000c107c7dd1251060e3b881832036041c7cf8645041e000c1b582f50eb213ac6dd8b2716960d620c1c00305ea060c17782d10eb213ac0a1886b1c91060e3b887590e1a459c17a875909d62c9c001836b0b6a195417a87590fee14941808dbb09d62c9c3b8800306d614642b184890fc61c345938003111a2484466870f0b1a330434181830026005c480881f0c9620345fd8512903f37e448a480d90fa2ee45cb41838caa2ce4093809f05d203e493881830c990c0634383008fef1d6417a8dbb09d62c9c386810700061dc41b5835986b21fda403c68921811fde1b585b486b30d643f1c1511c910d6646688bf0b1a1e4c2b5858f1f160e9c5d68b5906b22fda3c9c7ab0ec235fc52f477185ea13c43acc00310490a1e1438081010621ac4468b130fc5060e1b5860b0c621adc34f818312411c3e446858d035d1c2e879814f20a91b2636491be86770cec8dd86c907aa47b2364d059029e43da358c0b7045116d644089b302a31e4c0a88159029e39b20a8d00b02a23a22029c65501be237407180b700a50bce77180d305e5163645f85c5119914661b587b111762232266c68712e10f9e013851d075b104c5b84349857e365a19dd05d21f2053c8e142f58006236a179c64908123b8a0e7c257138d000e1a480031cea003c32a81cf0d92406c40f82f505de201c10486450c7e13a43ac8ee30af2347c2c6809f06760f9c2da83ad1de2121422583f1080213341ab82f30e1e14622dac5790c0a1a6428d838507160d5c11b886b212214621f3c6490c7e174c2da870b186a08ac1c1433b839e406c1a480031cea0bd4104881f05de15e404f800f0c7e347c36481fb100e1d64274858d1dc60b44324864b07ce0cec35886d188264552358c17b0d620e141ab8519173621aa358c6b10d7b1f641c246b1899a1ba451e85f707260dcc1c58239046e21ac36844cd9cea1ac41c1433b8c9218fc73a85d30c2616d20e7c349000639d40078655099a07ec10182e919620cec08b844d07be304c43a84e906ce08ac11c823702820314241831b108218e41f781cf0a9244ac573928921790cee1a48cb1109e23e400f80031cea133417482ed0ee20d9c06280f90fee35bc292800f09063f8c105880d220207b408384e9222a0cec44c844b073e1af244cc34911f2007c00783670906223e234856686770a3c3518d5303f234e419d47f786920e2c266820b109e0d240018cb105d20bb43b8800f11f206e400f836709061fda427c75900052036266820b00060f9c0078cb105d20d2427788f905da007c0dc877106ce120c1c587f7847208dc1f74771870608ac128470fa30631fc5c6880d14dd1b4638786d11d991af64818c7f19861af4670475989de003a266c0030692003c32a925f0226191431f864909de15e489a8073099a0d24089800f1972223a28cc94b13ee275c4c589c30eb22652179cb0d1206354c351929919ea38845c7851917c9000e007834900060bcc177470b8c9218fc707437992220de22e7c5831eaa077c30e4003801e000c2bdcfe319a5102620483908a77092c30383408a3315b43b8447f97ce144a001c0031e4d065e208819687c30eac63f433b99da1c846714335971e1a945bd40038af6000a0e7c3ad08fe0fba001c3490fee000c8b4838480070f8411c834903f60824403870b219e1fdc27c86850c76003c2e7867b1c2a03d407c820304161f1c11b83d305b209cc44c923b039e0fbc00188ce839f48ec1398239046e28ac001c7bd12f21464427827315b608ac11b8373070a0d5c0e78e9f13de02d419d87130d8e000c75083351ced073e660853b1dae073c158453b98862f6c63d8b85197e14ec534484f835e3a7c8c289ee8fef393c007470b87c208240138127001e14c62798cd2895b30a466b8cc70a62329a1f0d25f001e0bce31f8d1f19a509fe4ac86a512c5037e022807700860bd2029c289052617f44a7400f801e424c1a4838b001e0d2417a80431fb9003e02983490caa0bcc00790111a3a0f84609852707be11341b3827f0d163cac06f827d018a25b42a5884084ff11341b383df1826207c08b82cd20220d2432a912b0e1609fc78f8e75193a03142c1854b017e2102211c5fb138d0f8600782f32046404427f884f174100061fe8000801f0bcc00783df089a0a640298c1306923c7c73a83e1004e12b4062929707f2152c69843e185e6003c1ef844d0532014c2718c1306923c7c73a8027095a03141fc854b108213844b68f290c760f1c6ef4061810e02043fb84231155003e403800f05e60d2478f8203057600a464583e0801f003c38682f3001e018427f400f801e3c9a1f0cf5b09fd08962738cd2801f0f84007822500a608e461184fe91e3454c639422585e6014c1a4852b0242426c1778e35044a0f2c1c982b9057a0b4413e8f0120dd23861d283a7153d003e179801b0c7e0d2402983e1191644bc17a84ff0d0a0af415c8dbb0b820b3c78886490c96041c1ff80c509c211a423685f7073a0e7c470916d001d23860078e0b1a9a36346a8400f9992333c5e78ab7001e3342179cf2719620bcc02984e30cee0b34808834905da08ac18d48bb92161fa673287e8899b133471e488f8692223a237c46f0189) (ReplayFast.packedGroup 6 0xe7600188cf0eb21c3417a84eb024e0bc4278841306d60b440a18348866f2c0c21784050816084a093c2f50eb2037c386805306a213c48b340df85ea1d64275870d119e000c029834f06a21a5c3478655066e049c178864b0c7e1a144be85c1073a4de417882d102860d6c209836b08720e8460a80df16f910e617882d102860d6c20982c106d60e8429d881f08bd0e7609382f105a20bd43ac84eb00a6050c00188cf0e1a1a5c1ad841306d60d264098e48824f0cdc17a875909d6014c1a783510d2e1a54278834926f20fa41ce81268693000c1b588cf05ea1d64275870d09e210e219bc2f50eb213ac38688cf0006014c1b5834f06a21a5c34a833705e20d6c32482cf05a2104c0e78f1b028204dc1a493791626117e4a48a2701be28fa1a4c3491d6208fa19bc2f50eb213ac38688cf0006014c1b5834f06a21a5c347869509e2104c19b845e824f010c2b3812700ee03e46ac8daa866f0fa40219379020e1c34001865508a6252c34185c1047a44d42b48519066e305228ccc2b0f26163a22fc36b09d610e62098b270fc50e864b088470741104e46688bf0b1a21bc40a887287f7070c51d85bc873b114c2b38e7d1ba90d6e87082f0866f43cc8d7837d23750bce2be8a29143a17d2177c2ef06be0d745ca42ef96560d6c5a042e980ee08fa154c3cd0c761022101c8f9129507861e5905b1de6160c2f541c98d2e1a54229845101ca3ca20c1cd5b08a104c644e87be82430cfc2e780851ea9037e1938f3e8157030c05c89c7057e078411f408f980a305c5ff8815183901a64eb911280a7060c17a852700a63c7c010801101023b92029c00305ea21d417982f5030619542c9870d0872201c029901b05de18142038727129d014e0c188cf05ea164c275802702861c3400b802905e6000c1b58107024201a402986b1011e08b428c870b2375023e1ba815123ea47dc62789e300b717144f540538006233c2c9870d05ea13ac21c81070306048403484b1004e050c344836b00b63e7c101863f00a61f8a034c8cd117e22042e2839c80b7000c46782f30b261c3417a84eb0caa10e44038107030604842e0839d004e12c40a18501071a005c01483750fba0dac2ac817f05b20974302841f080e35bc474818f1e6e01a411e823507d608ec06f80c70552016c0478131039202ac86141318e061c043a5800908be46f409883368157436c86880ab21e9016e82f91fb21f6016c83f81a714590aa6364907f0826023c15483fb0ece1ddc92442a9a37a053c87a408fa0ae40d4805889b0bbe0ddc54940698e1a181401183750ab205fc0a88069003608e411782a912da03a40624069883e0dd432482e9101a45048fb80691d4e3b0c7448ec51c82177c06c87a680d301a406880c91e2901a601980690d86182482a808f17263c621cec39d1bf61c5221cc2f50b261c3401382f30306149c395901b05de41bc3228e8d0c0a10e4223894e9027394c791480d887a3452395c18305ea164c395800306d6149c275840f119e1c340838121003607b41ce802702861f8a395c2f50306149c2c984eb081e048401381430e1a233c001836b058218fc34285c10fc61c5643788cd117e21cc75188808b27233c179837500061f7469087dd113a0dac4f98413a1f647140a7884b20bd0bce001836b119e0bd40c182f300360bbc0f6820b020e045c090875909d613d40a1839d08263c7c059881301be0542209c18305e60bbc09082f50eb213d400d820b0d0e3a342fd83c70b06203417a875909d613d4467818305e6006c7cf800303da082c177810702421a1c746839d0bf60f1c08b820906d6149c20792890e2a1ec454f91ec881f037c441872a873b21bc4668881074e164a179c183119e19244888f1f002e0bd4293840f0406082c53482f308261d6427a84f1078e0e72207ca2b0306233c32489111e3e005c168868705ea322c3ac8e110e1a3a3427a82f3078e0e74209840f1c22005c94485570e2a210254fcc2b18890e868c7913f04ce3d3a1a4c5e707420d24152823e9457060c31f82f50a4e28ac534818305ea13ac467864912223c7c00b82cf0d0e149c32a84e90d6244342ed4a6985d20b44944819c8d63213c80b86b101bd233e00188ce9457151c6da4a1585ea000c4fbc4eb1049275e83a814f23d5262e061836e92f3308466a49719902340463e453b98fa31e46408bbd154e15b429d494f8c9645e24a5d1f523da0f548f84921841625ea480c5830813034c2044593919a21bc45f8873093615ac2c984bc8bd737fc06181ce8bcf02dc05c861c8b9f0dd419f85eb0bce02ec2e7439d8c9619241ce89111e3d1fee464888d119a227471b85c90ff639e247cc23b0f6121ce4398d7506be2cbc5cc48cf9b762092455d08917011bde48586f722d5226607382be90fb104c1ce47bf8bb618d458447578eae1efc63a487589ea2092437c87d172e0d6c1ae8b2c909f091c4378242901b104c258839c8fef17ec1c882a10bdd1efe1d183a718b91d5e1d283a718ad103623b851d07ce2dc420687568307060c387c2f509ea1d622e1c51b1ae516d62e18cf686b312142fd92408677191c4888e428307060c06f80710ee239a4101818301be000c03887711cd208b411d820b01ca1efc1ac88251b761a1431f82ef1cfa241c19d888d0a3341044c4433b8676386a244c6a718a5))) (q (q (ReplayFast.packedGroup 6 0x9c338808f00a24a3434a86971fc62de410184f68373023c3ac80271a3219c41668b110e1a000c32a84f50d0a170427883750372041c20782ed0d1208cc11a822f1a0601241048c4f13662a6c42a832f02b2432486b826321bd08261048a5f1b1a2452104d15119c506e63ac86710d0a0b343868655251a1a6c347822f089e06e2047c2f500a2009c68c80030eb219c42fd870d09ea1a142e084f105e2082417681e10ad2386c083808f1b1e297a047c51922a2023a104c0271a321d6402884f50e1a13c417886550ce21a142e08003059a1a1c34d81ed041208bc18d8f45062e059c2b48b19013e0a344d98c450b221eac52f8761091228fc3fa8bee851b225453185910f561d8452684b914b9082e3c2855a831f12cc203828d1cde063c4448d0680a301441a88003004e0b343ad8113022e1d647bb81b883f708bc5d041eb816601da0dcc67102471a141178bba80a31c3c02840539ab23754097851280a3014401382cd00061d6433880530246082c176822303720d2408941b98d2e0db438c86cc80a7009c3ac86710e1a014434482cd0caa014c0dc83cf03d6082468141eb8caa014434480270eb219c4166805303720f3c386800306b608841118e7d0b0e19341b68865178106e60138671059a000c946869b0d2e07ec1048ba1045e0e7418d8eab02ce0e6a029c0270eb2014402981b903d60bac1d641eb8372009c33882cd1a32000c089835b0d2a088c0f0836d063203cc1d041b9804e129442e83e7023638540f5405380a2009c16687590ce234643868003251a1a6c029869703da07ec1048d7903722e842e0822f073a0c6c0b385130a5e0de4615833a86f345441bc45438cc619846494379912a299219dc4cd067616543d58a5f0ec228fc93286a714b10cee5298a4b14ca198c85b420b8caa009c166881709561a24946869b0d2e07ec105833b223235a45b8433b804e4a3434b8b750d36082433b82cd000619541bc88fb044604f41b686cc8247009c33b80510d120b3432a885d0a86046c091833b079d150e013805304050e7625988cb173d0cee42e851d004e0e740f542ed804e0b341ad831b05d60bb2028ca1500a1080e166928d0d361a3c34b81fb0416082410140518ee2014401387590676103e338870d059a19546e08e7d249a161c326868f075a044a19dc051004e0b34001928d0d361a3c34b81fb041608243ac8fe30ce22e8411783171632232c101836d01861244061821309ed0c4e3ab892a80a3009c0288fe30eb101461898051004e0cec1758759075b19c41668542869308bc342433b804e0c4c02882cd000613ec338835b044623647ac4313804e000c166928d0d3608244128695174219c411783170dca0db406182a71eaa2f1c2f9405180a2009c0018fe31da10b9e0e780c30dfd014602981230006009c08d83ad067e34640288687059a19541a481fb0676193433884fd004e19c42ed863505d6046c16682e70006148c2078593062606bc4f94593848a30640b243498d0e009c1668d190caa044c34a81e11e8a19c41a441e18442088c0e74053804e3464028928d0d361a5434b81fb0412078402943e187c231922c6cc150d5a3322209c413005514ee32385830796133a1e7c41711a236920dcc20903720f3c011839c8a33298c5e98c73196e23bc4f144cd9e123e24775445f89de18d2055c5e913650146166820b0d36400449083450aee01444bf86950036000c7d881eb076a227c37f80b900ee02aa157c6550246046c157444fa4e23d1221cc46d0acd0de610481fb0d0e0b3400186550cee0de418d83170b0604f44658e14882712cc43e435b859a006c1ad41eb8d36046c091833f059a006c00184a507ce227c11081eb04aa0db40b243a186da0e82204c33f081200aa1d6c8cb12220e860a08f6886b70b3418b80030d3630641ad439d83f612cc1d68e1486b70c6c30b823e855f1a5c3478695055e161c015864d098e3db2101cedd000a3aac93882028693176c80b42af8d2a0ec446890af15120aba178c2cd0caa20bc20582f103f61fdc323863b205211e40b383491ed10d3e2368dfe869321e435d433789de21fa173c0030fb90b462fd84cc831306ec0c442cf98be3122154ce8b21fa0f5c882421f918e102c6ff420f8f92087c72f42038caa1d7c1784131935638fc4d741279f56213a082c04700ed009e387802681bf3cfc06f8155029e3dba06fcf990296402a029c35b099e07ec104833a804f000c70d88cf05ea000c029834f06a21a5c34a80df05d6082c10481050262049c10183c7079a009c1c984eb08260dac0a1834926f2070422742038006233c06f820b020a0bd4098812709d6104c1b582028263000c029836b01be0d3c46786550d1e082c10482e7020a04c417a882509d6104c101c203041e0394022420f80060dac06f88cf0416041417a882509d6104c0a2815100063922098c70705520f1a082c0df0416233c17a8003020a13c4093c3750fba0dac098410585ea014c06f82eb09c6233c0018697069e07ec104812705ce082c1a8868f0d2a19540f0833b09e219e419b8121041e4de40a281c1020a3ba4925420f8c6a176c1b58145020a4b8c23c85630ff647d2093c00509e2083a06fc2f500a60d3c1a886950eb21c3406f812705e218fc16782d109e21a141e3839d26f2011c1f58ef32495) (ReplayFast.packedGroup 6 0x18ce7a88d8686ab2bf41aa4617821219747e243a18fba006672d83a1202200641cec8e706624242157c9b9137e0e8c4d74131936e04c200cc0190e4d07567928e730281006600c83a1008219ec15784ef03a90abe00c83a12022188447386a31df24a646b88a7080330e741d0828f2022006415d84e9055e174c84042af8dd60aba00cc61700310e761d0828f2022010433d839d03ab0d2c15d819b1cea0754319823e83ab0aec0ea8077105a0a2400a8ef6873b006402083c702521a8c4458fa71f920e740f988e1153100663518aff15ee286c00c89768743000c1d087150e4e1d2e2e483368e2b1c54395d12d11cd1c5638a8727808233d238ac3a10b9244921d0c0410742138c00187270ec62dac7a887148e4f0e84176c00305da19ac38b83251c5a1a043e887a50e6e1cac422874b09de1c9a3a5c9bb16be21dc523472b93de29ac43b8b8685db0c9471688e71b9a0c9439b8e9705d91c9e1d2887e8e2f000c47346178d4632046338a7115860eac30b43a180060c941d0471593c6298c58a887716f90e8602080030d360e821fac68707e91c0e00a87028dff17e437f45a78d2e169a387d2e51ee91c3623b885e8e171a1c58147078006257a1f1c3e31ebd115e1c784568bd717ac4914703804222da37fc0c31cc51b4e1178f028da305fc49d43a18d460e8463b46c9908a246c67446c38b7a064470946b19d2e1f4232dcd5305b20eac2ca87ad0e7e196a356cc130a4e21ec062469b9c5a0aba335c6530d0e17f4856465b91160b92310c8210e12437405286e30911185e0878d2c8c1f0eac2ca43a194ca0e8458b45df8bbe173a2f5c083010e14522f1c0dd0331164e32d86808823152420883f287eb25fc4bd8dfd07e9128624d8fb286db127c7d9432b81860db2020c0410fb904563238e172141010602081150656175c250829d853a0a2a250c04109420d3419580030cf6164c1b385e3057a183c66985e9818a173c24188410a92177a2f1c3df0941164e22684a089472d3c4bc44a19cb6010427784a087eb0f141da84a2826f129428e81371485010633d804119a50d6e2958013023e41ba020c3f50b2614ac0208c1306b60af415c85cf1eae031443d85dfa51241ec100459380820aec19585190cf60fd408a804106560af415c8cd3182603142e785930a9621042318f0117be4a222e7c527069a178a2c9c6eb0cf61a8c80289031aa62d5c77c8ced194a2f941d18f0a89b303dc59b43f5865613641fa45198cea173447244d98b9a089c5ae43f58cf6334c1fa84a18656000c17590910cf640146a98cfb06620e72244c5230ace138c6d5444f86f21b8a20bc68f0da5010619580410b9a42021fbc4d90acd0a7614e90d303fe3bdc53f404187be19ec669804107eb000c17584e30dd61a8c4fa8a71164a2f9419889688083396c1ef80408403149c1009020808301041f3c695071504f633b88df027a20fa1cdc29d1dee0c5a020c67b09f60cac1f385ab0736000c09483f51a220fdc20b8041047e419c4359090882f0f9c2d5832b0b5a192431d839b000604a41fa82eb1a220fdc02a806500e208d418b831b06ce2e242a5838b0d2e159c238867b0d46354c5ab8ef914e23fa44fa439b87ce19ec08a85ab0c76146c1cd8167107e13ea1fad2e31f190f9e1ef8ff3228e20846e5811505d60fd42ce825d07cd0fd608a83751042000c56c92631b9619ec12e88df1df61a8c48192991df233ec1a48cc507ea1f341348f2087cf29dc94c42f583c208fa08ac1151cb50b9e1a69078822b17e43438651225615dc4bf832b05ea148c8568699022a0b9c0f083e70bf204542bb832b12f60f14548800307120d9c0e7802502ea1a8c092889514e10b9e2fc811512f60f144bf83b51dc2194429186870d3242b42bb877f03c20b9c20b80250702059220bc1e10dfe247c11f43e79e360e0415e825102ce407c06242f585ea0f2615d8ff2875b19ec45c8d5319f60e7217ac5f90d0e1944895857712f625fc1958345022a372c0f082e7039e0bd415c8047047d0cae00183ad064b3b1c192832b12e50eb6773867b19a60cec2938651079218041d683e70fba3bec92a800b186a103e15d809687cf0f2472c833a875b0eb41e443cf894a42841e78f6687930bac001865f0d020f2419d87dd069a149c3e8875315921d4c39b8cf9020e06740af8e67272a0c2c679824b15850f3e57380b722c90f262fc833b0ca21a1c89587dc875b0cec1a98af88743043c1cec6231a6e1a021bccd05082d0d6e15d8a7d0c020d2c32890ad100e1a1c77d837519950d260948cfb1dd50cee1758319800638b433d86a3117229c45c783250d021f4439b8877212104de09b847e85eb498c6e583c909661b42178c46705090bb653c8a0d150a24344b04019803218846c942af8d460aba175c5c10efe0132166c51b0a250abe6408d931df10a367f584a104ae030c469427da6f20722131c33f0bf63db2104c0a7002605d2101c57d0b7d07ee28f813e8373022c63241178cd6045a091c04b04f9045e3b28dd88227148c79c408f955a022c62c405188161c5a013c5c117b20132001c8cf0eb2009c0018f76804f1d640288351004e0b34338875b0226045c0914051811e009c101805103721d6408dcfe309ed01463ac8671059a3464386805102362eec11082af03f6044a101c1b90eb2)) (q (ReplayFast.packedGroup 6 0x2c3c0f790c70302158453041ef85ba07cc0f78fc30f963eea0abc33f19a619c425f84e717423f8c0ab81f6855346dc8a587a1233507de1e585891fc619c4273813725c60d9c2bf8ba11b760dcc001865f05ee0f9c1c586970696203439381cf017219240fb84cf11b20c6c117823500ad07de13d87d2826f147409b8759025e05d4009853a82af12342bf83730006197c2c482f7057632341198f11047208f423f855125c61f4c02b88d90552055c2af833901561d1c8cd81f722ed157e0ac81551cb9055e24691111f423a440ab80aa8553123429a82a9112a157c53040578aa212343f48cc1067202ac389911122963b7c36380568fd314d43f48e9e8fa71544246905b1d92050443580ab1d3e444485f8fef0f5e3b7a23fc51d08fe04da1e5cba1079608cc1c443cb89ce0c4219fccd30ce212fc2738ba11fc616241a6852b1a1e3644409838b023f14ac1a686870afe194c3e9823301f60c6c64483cb067e047c5744813869a2e845bf831088ef341423b45838c3a3e5420a80290b06073a406c6970d2a28f47ca8415072600a400b8d0500091fee43589f287e70d3c1f947e396461f6c61247d385760af441a8f328f9b14ac3e4d2b911b206722d9c2bd0903184c2df4197832e3cec2d943119d1e2c1a04dc4eb0ce22e846dd864f07be113474082bb046608f479d82010bbe120404d884108d220648958407088e0c447dc914f06350c46327814124e20c423dfc071012a03a23dcc68907be0d3415d82b9017e3d8479d447f8c8e3ee407d847e85d30f043ab82e88acb11dc1e081de866f0f7c2268e8105760ae4277833704021dc44b6884120fa159469086350bb6486a2b2c675044e16fc323922f0aca111c49947b78952130c26287b687630d34273867108ee3b843e9831a831f129420c818f08fe0ec488d47b7800a026c837472b80ee1caa3d6c5fb0172101424082848cd705042ab88c10cd603123c8c2b9070208cc53f81ce88fb1e4423e46ad89d62e841ef8e81057208cc2ef84070d5902662fd83df245e0ae479d896d080a0264420454987be0ae42a48f3a8cd70d9c6c242d18cd60d3416887708e4f1a1c32381e1080d0f2e176855508da0cfc06187270795077634382d30442077455990088eef15ac712477187be3a0415c83370bbd16ce1a68e8107060d9c76744139c921dc4209832d0f5a2c72209c4130eee1e145f985b3183d1eb620987770f0a16cc57847939366272c4e089ef0b6627aa284c9c5129a14244ec44078ce2193c1e7c6470c963d120c7c6e3094a147420c81190056101c0c783f30a2e0f3c444844a88272c141968c02867f1b8c08f8119067e104a25fc8251eee12fa3bbcbfd065a2bea25fc8250ce2000c3bb88db09ea1a146dc85c11c921e4c2b588fd065a04345f98c03074e126c25f47938f0a39223c8c56308f11e1660d832d16351dde41288db09e2297a3b8cb25065a309a3b3cbeb13560cb4577471b95da26a41968be88b67199c2e288490e3616ca3a5c2d501e61d2a3b2ce2916451d7e55d8c99189a1d7c58d404b80962a223afc1f31bcd1d6628e875881e33e3c0788f788eb717ec29484a508f2102c6f0923f05091d66252847e8eaf194c1e087068b9f1a8c2e745498a4e21ec2a484ab1082120c27d474b844e360a395c223047d1c9e12b90388deb379c5d5915714891a6e02782148cff10147ca465f80060e72257c4af148117be7ff8243202e010c49945eb8446409a2e7c81b066221a22e4c23d047642a20eac2270cea0752101c613040515fe01282d304422eea1c8c0cb0f2102662fd924b0bde0e4404c87b8892f0c943ee447d881617ec24b434f869e17ba192c00301210bb62908e6b0bd5024672d80910b9221fc27484ef0e5502461928090836b231c79d41b1a5be0e12048c25b01220bb432981b1013a180c72d868d215906c6176865304b60244296834d0b12396c27781b1073e0ec427189070cb23d9c0ce8681088e057c3e8912b218a05e20d8c2ed04b602441a681b505da396c271865905da096c0488107069a0b4434087d10f4a1cdc0d88cbb20e61a8c70c421f8bf6087a1c3c38700ed06d629681b503390f3e29684471b5906d67ab821a83632c7474b8fc5151906b60d68ffb036a42920d6c1ad036241321c3c0e51b310c6631c8a8285db096c048852d05da0274301834d195e34ea176c8e705da1f4474b929885db1a8c340865f0afe2a1a15ac2cb1c0e0b22048c67b19a6024415d83df04b5024618c858905da181412d834d0d3624c485d82b50122002c95185de856b210415a900c85db0bb418cc4ef0d350bb612d8c130cf60bb415e82b9063203142ef841109f50cde25286ac8633304c76785de85db096c6098387056a0dc434d80b7053e0a9c2e785df0a1a0f3c81c81730bee047c2c2802a856b1f643db884084b71f74001867b05da0c642e4804d066e21fc669834b04c217ec3438373083e1564292866b090a1a640948cfb1a9e0aec6a180db056a096c23e43379cb60c642e4833706321a8c538867f164a2b0c6628d35190119fe02682ed0dea44b4592457f83e615fa176c0031df20bb433f867b19a6423c38b82ed074207b433d86a3171e361c39e87611ace1d2c6a942ed8fba0c941764715809e2a2c09242ed8d46239c1768e5a8cb70b1447642ed85da0e840f6867b0cb5) (q (ReplayFast.packedGroup 6 0x4840ac86f51872363465041598f261d7c2b58c25146a2f746fc8ba8824307cc08dcb1d1b1a2bc2088c111153a2afc6cf8aae82231e4c5068a9b1bf22af202bc67109d615fc5d08dbb0c9e048402b408d89e2000c094867109d615fc5d085c11fc636ec327858900da023411c8f1102420f1c0888c8d1dd6056408d8fa907562bca0acc1f304ce2bcc1d58fb6824314942fd8791060102360018dbb1fc613ac5d085c109e201b4094858900ae0f1c046811b15e60eac83b411b8236189c3148856823730942248bb2811b36ec5d085c1022219c42bf800303da07cc57983ab089223dc2b486e919de0232088caa5089215ac55d408d8ce215fc6dd81e1039e0d9c18840578c9e149402b830080db2a9c57d81f3177a30942b58c7880af13ac6dd86950e4e1a5c338857f09e23f8c00189010f5a11f42ab866b1182004c06282150e55000600083c9097d00060008cd28063089c001874b0f8240b412140018242015c25f80010b12193c6dd8fe3174201b430282e7006101b60008057097e04841a68dbb1fc62e84296808d020e046c32783730006197c2c482f7161e354416e810d02220ce438986c700da06d411c823d0d7244649448de480db000c587852d174217047408dbb06ea3f8c3278589069a0e0c1b392bb012e25840629119118e41bc81b8159074e313c5d489b100da092c75641599a2e1eac3b0819313a902362e080030119048602b8001097e334c0018dbb1fc62e842e083c919f602365878d51011a13043c3872f0d92211468b86a51569023609083a70ada15ac625405780ae12fc04681590a42065a0acc4bf011a00046698dbb1fc62e8468783c9006317041b980030cbe0bdc0ac85c1091a16241e38003161e35440b382dd185604343798239067202ac4d6876b0e260f7401891b282cf12342c483c7161e354416e8c2b021a02ac8a24159961e354461584c10f0e1cbc68b891b157502360468cd281e30b547b5408d8b1212fc02b808d1b7612ac33b864f03ba07dc0008fe3078e2e840018129185633ec2468fdf01563e6c078814f02b229847b88e5502ce40dc26641f78956147c23c821f1b221c647b486e90d75055e3578e56811b334c00080030252015c25f85891b763f8c1e4808d078e07dc6468c2b25c6055a0fbc589078e000c094838907ce0d9c9718583185602e40528157899a298407886a5111503c62468f9b1fbe15740558fe1029e13747b8408d8bf6055c1b38ba10b823f8c001808d0d2e0e2c15e8f3b080a3e547768cfb025203c4225809f002a1fdc2b48fdb02432c3c6a883a7175230940f98a9a81e324042c4839f079a00543fb85690b1e1eac6b58d50811b17ec0ab836717423f8c6dd864f0d0e404c799808d012b02e420282f11f2902362fd89010b82000c09485890c3a03142a98f9503ee025467d808c812b40dc0e4408d80062c3c2fd8bdf05ee03c432385ed04c61b7c04a830d1dd604840468faf1f7e0c547db41f7879a48dc3df4157974236ec1c4838503361e4411982d31b1504865878d51011a0e9c5d440f18bf6108c0f08a1d047d02362b48585024230940f6805480af000408d84f8800312fc2c4865319a636ec33884e702ae000402b84a50eb21c3c173860505760f9a02bc001097e334c27381570ce22e842c48057069a0e2c15d82330c0a1f3418d86451261015e0008157097e334c6dd82e906ea139c338857f17423f8c32983730006197c2c482f700ae08f481b82350476025c16d8fb9011a3414831408d8aa232ac04680f102aa052c80a40f19ef2053c7d0408d891a0ce40558749236e452c7b18fef22221824046405789ce4b8c2c4867117423f8c6dd865306e6000c32f82f70fa603c411c805702822364938851c81e3162400183731fc6139c97187d30aa212346dd837506ce19c45d08653012e0e2c34b834b05b603c486e8d0501d2106c23740f18006197c17b80f1067e133a000ccd309ce055c338857f1b76194c2c48529000212940c781df8e1e1d62000c529083e12fc669867109ce15fc0ab82e91dee0d9c5d08fe31b760dcc001865f05ee0aa41a68e810f6e031420c845500ee0e2c15d823304720ec408c88d92512077c1c684011956154466083390e921d1c004930b000209ac2b681f68553055c25f8cd31b760ba427386710afe2e8432983730006197c2c482f708ee4b8c2c383cb057608e411e851d11b232ac2a88cc1055215b42b589e88a3b4b8c2a880f110ca1adc36d86b502aa3a7a1e5c5891b7619c4273857f25c6000c23b85870a520dd41b38ba10ca60dcc04b83e70716387c432851d0796132c07b8d5702490f2e001865f0b120bdc1e580f08a3b19c481b82350392011c569802a81e3154443583391d3e2c3c3a3930b01e20b7413543cb8ce21d5c19fc22f080d0ba666983cb097d0b6e0a0927110c907be5d0838904660c420abc33f0d0e334c33884bf09ce15fc5d08fe31b760dcc001865f05ee055c29490130bf6387c3c887270eb60e241b386e9039e4b8c2b4864903de23647dc822f046a32ac154c55119820ce43a3930b04d607de0fb8b0e84d7431c8468e9d04d640920fbc1f305b625544ac8957114225720f7c4bf0a52334c80984e71fc61a1c70f875b0aa236ec338857f174217ec3c885dd06e616243ab870d061a32ac11f82e9206e039406382a90006) (ReplayFast.packedGroup 6 0x155427c80878bae0f4c12680bd0166021c04080850fe221741dd849302ce3d94911921d2442467490480cf08ad084e02b80011d5213f427d80b3017a1fc442e85230922084a000c0570002243a02bc00300ad08466908375158229bc5f189032132330a0ffc357001506e6328813e83671a94538416788b612b202bc1b902ce13ac02b81b3225220920d9c1b3037227dc0b341b38372059c275805700020e340c1c0a1040e38e43008bf505160884111825f0ca21a1c2bb81b30422388a0b3c0570372059c0ff8183181d07fe0ff820705e2175c14e41ff8c02081c5fa822105760a2c7fb84ff05160aec10383f51dee0e22078c67701e106e602b82e3037213d413a82071fda175c0ff85eb073a209213ac2e3037213d4000838c83730b8c02b81b91d5209d429383ab104909d602b81b9075e3aa441280a18c020d2c15d828b0fbe066c73a80a104ea06cc77b43af85c606e402b852507563aa4199c3330ec90eae30082070ca20a2c5fa8d4924a906e60dc83c900ad0e7612f828a871b0e3467042e3873a0b8c7548c0e873b0b8c000858c85c715ec02b82bb02ce081c1458ff709f907862778519041a07f4259851b0aee17e420883f303c2073c1718f3b085a02dc0798e270b42076202bc39d00ad0e3658a833113c50d6e16a84ae867f28145018539141d065e2bb819712f50c4611d85aa80af015c1888ea910490c4602b81b98002087a02bc2a900ae0c4409ec33709d614642718a4f02520d6c537813d03723bac54882091a420dd4661833f1f2106e60dc8ac086b70cdc28c84e3025213ac527813d005634841ba92e31f22330c537833f82c62f8a015c5250ca217fc19b86770aee37f43d6802b1bfe37240ee842f07ed0c46154831100ad0cde27583df1d02138c15c8f3b0a92152c2ef896d10810c46275831085a30d342268ea905a20cda186c12511b20094171408d861a023427d40578552015c19f82e98bae13bc174831507be3a043e282b90bd10ba62eb865105d10c567f18a4f0252175c1a18315158a29cc634808b1dd60d169bc8c8d1af2091a18ac5d706863f8c64d8345194627cc5918ceb18fe2f8c18a8cf0868b3f8c527812915223bac56081b914dd0d0e24285ff07721e64920433f80ae3f8c18843398d0e17e489543118002338202bc0571d5213ec02b851905523aa418882d1089a0d3419bc7711a4220dc8bf43118552015c13186211d5214645608a6f19fa31940458eeb1a0a3b241888d2106ea3d72188c5770bf225ec6e48edb01e60b8a131cea90a3217fc1df8dc9022234841ba825d15822f8c1318cf0822317fc1df8dc90aee25ec171820d11b2076202bc001162a0c44000805719c20aa40008dbb1572338c19b808d8222023219bc8b10a86311464a89e318e6298c4788c5b09361dec4138781029e1e3426b405786220aa402b8099011a13ea02bc00106220aa467080011b76015c19b8c9718ee29945ea89e719b6337c24d8a210ab50cde2a18c9513c631cc66c8bd319ba0c563bd849b0ae22492188c2a9000213c4670430d89e20b4419b42f19b8e0d146fe83af1db50ba633a862f044e15d42db8c331e890b8e0f08d2b039d0b062bb89c68553060c669402b920200ac76d83c312f509ae01a817c84c7092c8cb421f962a278c1968c1483ef19c4273857f080e08546eb8da0836b19c4273858b0afe08543eb835a827f14b409f41979b96073a0c9c3750d4a32b46678d29191d063e1d983c31dc1060e0008ea91c19059e0008e0c82b32364128411b9ada165204dc3a7175d01860c1848c807314ac173818f0c09008e04080110042020c3d482150301000632f80011252000404d84f50072000c6dc84f1004613ac20940238b12004401183cd003e04ac05980bb017a13ac4578077010a008440484250236018403787ff029638443f387ed026208540f991428137236c01cc001017a02ec0598023003e0044001858905ee36ec7f180770136304c27584f1024a22bc1e687ff02360f2405d80bd0c3216240408eeb0022008c1e6824d0042020c10a803902b2059c6278d8d12e1059e73080c91f223df43ce8e6082b30934489884d11221ddc58e411b8166004403b80bb003e0214404842502ae018204dc001125e00043528904811b193c293809a800312fc00080030cbe023408d83df089a0f241558357069a149c45c8ac117c607cc16281591d72041c7b3819d0112057c13883b70685056639d873504f24c44138903d0591046e25f83c9023504860b182c882370234001865f023633f445c8ac103e6240c5f18eb904961cec39a874f262237cc58f869d19ed046e04680030cbe33f400184bf0002023445c865f158205646a9811b0cea089c2be8e0f03e62d5c1d38bd117c5046e001865f0242354c45c8ac103e6162408d85b517c633ac75c82c50ad6198439f862d093613a465141218006197c0904159800622e456081f30d0e056433a82270afa440c16082e30e761cbc0b385c10b75059e3438675044e15f4881864b0ca62b4c271857f000616541cf89331a0a3cd483185b3047d056627780030243162431a811b97c633ac2b587e2811b000425f85890c9e0234293811101371ee404d411187921a1c68786ac811b12fc1e48001097e13c4001806d99f613c45d085c109d63f8c6dd8003011a01b408d806d0222))))) (q (q (q (ReplayFast.packedGroup 6 0x42c40e940bb810e01ac05f803906e611340cd80bb19f6094407d80ed10da3c4205dc073033609440a08025042a085a043c06b017e01b401c8fe30002021c1b3848301b60aec1c08f3b019a152429388410f9211b443588e313e61bac14786a30d0202ec4b140cd807201b405f806b010e036c79d845507020aec1b384830ab23f8c1e98001019a0a3c67d8e511f9e3f4c11c8fa70032107c23a40cd88aa0f4c0008a4f1ca23f3c7cb811f1f72263c06686751c1d047e00080fb02821f1c7c28fa700f60694019873281b702fc000811e810f0dcc226825101f6021c06d8cfb01db000417b8fad1f8e3e140b68fb481b7066c788802505a60592043c19b010e0942035c0bf00da156401c8fe300020884111822700d604a46a285a702fe44a42a483df0a4e1134740869b249a08c43e48309061e08042f48de3013249c43268db31a1636745c98d6280d7088c2ac83d306e60004035807504620f7c24180c508aa33ec06acfbd1f9e036c48c82b30ef9033652789ed138626544f28975139a126c1628d7d059501ae111806b090623542ac8fe306e6000417b80cd051e047c1198fd31d7a413c8f2886b21da03b406a8134823f0f7c077ccfb1f95033646a87fa80d701ac147844d00020eb2035c44d04463f8c0008a4f1ca20e24119822b1fa63e9c2ac83d309063cec7e7845501aa01ac365871d08f502fe03684ef007102366908d2280e318f41e7405786ea1544256805680db15ec01c40579a4247a2027c00105ee470c8c58fd30c4a429a01cc08d044e013c01c82bd047a01dc00981411f72360201cc04f00da023433a857f00ae0f24374822700720e2c34b80bf1b061dd427d83df00e202d4713407185aa01c407284891dc2049420640bf87161a5c1ef88dd079219d42bf822706e6000417b80fb02822364429801301d601dc10a80e50ace36ac2808a0d10163cc468983470de21c4497c816f01de092c789878921b1013e036808d0cea015c1e4822706ce00e402782bd07023cec10180cd1b063ee431b80ff09f602fc14340ff88da16fa066c08d009e01b40a08057070203fc07d88d90072000427d86530a4624cc799819d20b6111c42980c9a11e29ba027c3c90cea15fc113800107160f7c11f82150fae004c0278141173a21ac4298948811b01b402b803900020bdc1e480c911ba023415e8237047a18d403b90ed1e96005400980430dd205047e98e87049e413a046c0c9011a0f24000838b11ba176c31a8e2722be09042f386e523d6462c4018ff522e64cd2064c08d00020bdc0648f3b0bb618d422a915f04863af4876805d04e603448c5807d0de24d8c9a881a7034a413c07d90a68193176c122408d8002023411a863523ad023646a8559000202341b98233045618d48768ebd209e06bc89d80d10066069c5c5408d879209bc46a82210002023205dc9e70d6225da046c5db0c6a091c0d787d710062582043c23f028202160128013042901b601c81d50bb618d400091d680bf429c0b6918a80af13f401cc67b00720234278812900020f2402b88b11f95015e278806c807319c46dd8ba10c9e13dc0f78367010e101c02b89310a563a0406280b500be0b6c1e4867106360b545d084f70a563a0405a817f0afe193c1b98001007218142a887830aca06b46f68cab1d7647348758cc104d5017e1a684f70ce22e8468785fd036a047c11f40578792021c33881ef0c9e36ec02b82db06360b5427b847f25c615445d083730002017c15e823d019a36dc092802d195606b475d90eb207633040be405f83de021c02b840709ee2e8402f838b0d2e02d405c8084816b01dc13d8a16810b07bc1c586971742021c338864f1b76015c16d831b05aa15fc27b847f0aa2101c1b385c1018a01c4770842d010a253a02fc6710c9e36ec16d831b09ee11fc9718373000208fc37380cc80af0f242ee84f70ce211fc971855106ce15fc6dd8ba106e6000437480b500ae0af41c0823d222e1f4c24680a5121614d475d91891e9244e481d80c90f4d015e2ee84f70ce211fc97185511b762e841b98001047e40dc1f389c70c923ee45dd90330026214c03b83eb14c2031c02f8d1b00ae1e84798833e816b19c42bf81f7042a1a4c00989c70c922eea043cba104660f7c338864f1b7607bc1848ba1046608bc11a88d506ce13dc2bf83730002021c1e486e9016a02ec97180cd1c8a0f92066c55110d63a7c75d90eb214a1ebc7e840b587161a5c1f383c909ee36ec3388373000217743938095091a30c40668137091a154497187d3121614d402b40878ce2193c6dd81ef06122e84119822f046a23541b384f70afe000430e8555018a031c05a839b01760dcc1c58697010e005c6828394810f4d9c2c380870c9a3a7c262886a817712940ef40b5879217741b380c5018e155427b86710afe0dcc00086e900ae0e2c6558ad10d8502161cf8084810f02d402b40859c1a064c36487a30f2a128a02bd1a723121e8489c40018006021402b80011d521992042c08500ae00042db897f017a02ec30d40858006015c0418001010a0a2c754808705523d4c609897f0b9e0214041821081673aa4669408780ae02f40008ea912fe02ec00f80110c3e02cc095812510ba304c2a8808709f902ce0008057017a25fc05d861f1d52093410985d7016613bc60987ff1fe2173c69040b3817a) (ReplayFast.packedGroup 6 0xf7c343801f001a138c094867709d600841b38001017239d434a86910d2e00f42b383f709d2151c0ee92e306b602c42c1805f0afa089c0418dce81631efc204405f82520f1c02f403d817219dc2758003000225b424180e501620e8411f8227007902c634886950d0e09dc0588a311b861c1a058c013002e05d47a9858317620bca041c23b0fae03a202fc3a10626293c7e4401f98260044001801f024a0204041800110a620ea010c02100bd02be4a9843880bf000c343800d003e05047b48f251221013e2ed86351fa50086010804f187a0e141c4869705723ca444780c48043000c010819b12fe004410a801f09d6113400084e30ffe04944048fa707421ea2027c0b10cee13ac0cd8c3d089a000c1b9800105ee138c09480af0c9618dc32482d302021c2c2fc8cef1e2217dc2748613009e176c31a915f00be470a057c003089a138c094819b016219dc1b986cd062e4ae413780af0712013e11384eb0006000411984e90c6a3f4c19e86d1009d04d62938cae823f092c088c1e5059503b65ab89b302222ea462982c5187e03b42758b55186e0c8c1af8c070e862cc408f40bf8e6e1d1405f40ed81da047e2788c2e81db03b4088c00315e103b64d98001058a13ac5eb8c3681b7175434240d9821206f47c140d586be0d0205fc2e10c563652059c24b0e5a0b2a050c8ad1331027e00881ea8133068c0cf80f5205902360e281bd1336303203aceb71d76140c73f4073a1fa0f647454071815e1bfc50e406d821e058c75c8bc905fd001e0f9800680931944024406b886238ca02bc3db1d810156009867c809317fc245403d8bb618d475e8fd321da054c4f9403988ce1872017c8db001b0004006804900720f4c2eb80b309de00f4174828f005e014c11b83df0252036a029ce39008100be000915f0ca20bdc12282431d7a09cc8c586f125f61b040178f4b15b6048c1a6813e807b44a469780a08073003475484fb0002012401e828f001a00e428c805300ae475a029c52300aa01040298883077e23743b440578dd60a3c754800103da08342d081d9020e1a043e8873705ca4012029c651047e01042ff85731e6629fa01cc039001900f60068651009201c401c80011d5213ec29183ab007a146402985ef05a2011407285e7091247640f08d2080a7003428c8651009201c401c8ea9007a148c46e823d047602d41d583df016e02e473a80e50bce1a54244856704c629bc029806d06f1014e00082f71266214c2cb850d1bfe07a46909161231a46ac89e8f4d21621bc201ec00d0ca201240388ea9000200e429183ab00a6091412182bd0572083428c82d1013e29bc02b806d0079015e291865100e2000449985a300ad014e006804900723aa429183ab0ca201c42e682d104c629bc03581fd041a16642cf85a1000a04bc1868d0504ba014a035c5cd05a2188475485230ca201c411f82b900d601b4797809880db15dc2fc81cf118a4252035c5230ca201c400089330b3a015e799825101f6214a024c00d0442089c0248231046a08b403580731c72010402b807507be028418a40579c7201043bf8ea9000213bc1dd8e43169a001465a805701ea2cd2035c235045a1dfc11882271d5223743ef84b709f61dfc3ef8ea9000202fc1ba8d21065e2b02024c00d1d521944024806d0bae0ef403581290b4e13e42a48e75027e177a036c00d1d5213ec000800d00da0a3c024808d23ad02fe02080bb877e42aa046c0011d52089c27e85230756088c117804111b204441df896d06ea242c62786a31a4626d2036c227001a00e429183ab05a2003401c8523075609bc7548049044e01b4046822b0efe098c04cc3791af60842046c00d009201b41108247041a390c01c8523075604bc682826f1d52089c111826300a6021e2fc82c080db341401c8523075609bc7548227045e098c097806d078a131c2ce8597061a014e029821080db25ec22782108093088c0068ea9000201242eb83bd00da021c1478fd309f202343e28e810bd102360008ea90bae0a3c27c8223112e0d0c020822b143a35e4401408785d201d675484f880db0034024806b9d52448a024c00d1d5213ec110800d0072044c291804900aa083411580051dc2166c187838880ab16bc0204049801a00e429183ab044e0b4400680390a460eac11382211d520004024838906120c3c02a8247041a166c00240558a46194411785af0c4201542cb83c518a1015602a8004809308cc115877f007b0dd469091d880733aa427e400d800200e47f1806d017e01ac01e81070252169c0ac817f225215241ef85271d02177c1b387c904023cec24180991bc6012442092bb004a03ac16a874b0a5e0dfc23482150636195c18c844700ea08f40068d21051e475a006d16123d644f48f091cf231a0ac41c7803f001901d61f785c100ea1a8c34087d10e8a1e5c2848d2303f225c203ac08d13e500f603580bf00da156401c8fe306e6000417b808700ea02ec1b38483018a035415d8237047a0e0407685490a4e177c42087c9033a40fc04c837f08d24a246a088e301d600f4690828f12ce4794876904f01b2051c09a403da2c23f548f5913d23c2473c8c682b1007a0e3c00640ed807202fc0438fe3000203b40008a4f1f95035622a85591fc60f4c00083df01aa03b614780db99f6259a06aca4f00020dcc06a40cd9f4e)) (q (ReplayFast.packedGroup 6 0x13c402780570d0a195c31e8b65171e126c38f87810f161e3437e88b31db2135c2978b77029e146c7eb405782160424565404f8646008427a800f160a04cc00d84f1004213d40078129000205147b98155201d008600d814b09e21a1431e865700060084000804f065a28445658acd0216156c3c0878b0f1a1bf47e681890a5e170c034404f80022b1c5a28b43143e2d4c3bd849b0f021e2c3c686fd1f9a134c26b852f168e053c28d851302be3bd2010c323064e284c5708ae30936156c0998f168037000402f814b09d613d4278801b186e000c456876715be26647048b3e8037017c0a584f5014202dc00d804509d600040a2805700c6158c278802110d63304001804f00021f047358069064e2b945754069959a2b5c29c8ace809f000416c8323065a1f045a28b531cd614e45a340218ab205fc02f814b09d613d4342866d00ae018c2b180a10002051405b801b008a008431c804f05b202c202cc0010335013e05b8045000205140a5864f00e6013c001896e809f432c293817f0ab220440348059220e3b4c83581a701a2013c09c860d22e20a9490c4073800625aa034c00312ed016629f853d009e3a2c51680d71d5e0a6c14b8ed6809f016408080730a823c62010c0010f6a01a401083210006013a010d0cb0fde2634010898080d3432c4d3899d0fe60082027d0cb12d625dc3f580219daa485c88481ab0a7a040200dc05f02961a1431f801b0002028405b805709ea19b431d80630042389c12386dd054623740e082890b5203b40278a77115247d2010c05f02961a1431f801b09d600040508145016e015c27a866d0c76018c2b18299052a48ec14b80ed09223ffc3de85a9009e00840348b8f115623ac35091f4809f0004027821e80d300048fe80691119028602f814b0d0a015c031866d09ea031c1a98899000202840728077002a08a471340c78002015c02f814b00c61a1433680c701ce039464240c78002149c02b805f029613d40318685063219b45b4819503460fa408e405f87be304c79d80578002030c02b83710899015e02b84650a4e118c0a586850c7a144433680011316002c02f80b90186321415f835314660a0c45a405f80ae119406180bd0906118c05c852711ba01dc7d580131ece052c34281990c7a1444944405780ae0584342866d0c7603ac00084eb028a13d405c80c301da028481f805e81430004642405f889a000400e8197008a3eac2d4805e80af0584342866d0c7203ac226800109d6051427884f50c9e149c001816b0d2a02ec063888d00ae02820b5c0b901862c8434c4161800215e40a5c003066503ae00087d88177237404c40638002018c26a836a80c7113403184f509d600040a280bb111a015c4cc8003115902ee27584f509e21a1405d8063018d015e8fa805723e1031e2268001108221ac0a8852f020e21cc45f886f1102126c45982190039018e34284f509e202ec275852702fe18ec2ac800111ba05140318fab108202dc06380e31b563a04001861d06de14048168099004a03ac0b9869506a608a40e78259035230ec0a581610f0a442488585b1219905860a78377039a1c0497c816b0c2a401c7fc81612005052e00080b080c713ac00084f5028a237434284f101763d9c1b58177073e0f8c34a8351108240fc0cc852f016e36ac30e850d00c6372c114814b0161066e4c283211341052e000836b01be21cc45f886f093622cc3c787c30e8a052c25e417789ea23747b384eb0002051434284f10176149c31d819b0d2a0d442d2845302ee017c0cb4177800222b438d888117da2fc447f905280bf000402f894b029622fc46685c502ed066e27a8f5e832f0dac446894a82ef00047bd8fa306d6053c4468fd8816302c44c4404f8b8a013c0bb8321183505de2e28b82819f143c0bb40918cf600040488328813b14b41a9809d019e311a014c029002e08520c9ce2b164503562b8860704960b1c06a418393e233aa0bec50126cd05be1a98e8282db11cc0764167800600340a2416587da23720acc6ed02b9054e1568304827f33fc182413d9b76066c1ba840e819f06841248a96817719b433984fa8153081c697813f21aa18ec05486850176033a054c6510c0202a4103813f215604f402488da811b02340df413d86960aec09e413f9a5e02a42ea81530696012409f41538baa209209fd17f09fd04f634c84450525033e57e84fa815304dc30086430d0e18e432086450d121a3c53e820721aa0dd4074813d00163bbc453842f08aa0a4c14886d3047a074436286310d3e1b6430586d5019e0be4054413d881e0d8209bc651013a1a3418341258ca20ce2080c0d1145903a632885ab0d161932058c97306422692041c4cb1921017e836906907aa4182027c5c5163500f600a90948057442488283db1d150086887902f1dfd007e28085508033000c3438001003e0034275802b057a0aec19b805f09c604a40278021003e000c343800d00560af402f82bb066e0e041b385f9027a01241608273003100ae0018687003e0034010836707be138c01e85770bf20bc428c8183138e00ac50e8196807b000c1ef8687003e0034271812909d6000401e834b1cea013c02fc677010500f60018687003e003433b803d00be020e2be82270901017e00f80030d0e00341ef84e309d604a4000804f99f613a4027403d8006) (q (ReplayFast.packedGroup 6 0x32dc5858bcb2252074c0768ab103e604fa0e9ccc503aa13d43528cac839f074c9b181e082ab15dc2fc81cb143a055403840d18396034412a8a1c837713bc076417182e227520cbc3a701d905c60b88cc30d56065a0b8c171032e06ec52e4197832e30220b8c1cf02e213c40ec8003025200847cb41cf80062c2a0b8c171032f07540e780010432065c7548fe301da2f2c52e8c6f145e32da0cbc1cf09ce08442a8800111ea32ac70081968433000c587821180062c2c0e7800109e213d40768ea9042236e400c8375000604a427581d91a8e3f540068cb318de20cc51788868423000c4b989d3132626f4517894083b304240868a48839f073c0eac2191985073e0018b0b039e13ac64389d503aa38245bb41d5839e13c463741cf839e03b400181d509ce19bc0ec8b0f14b62dcc63889d1058600842e383a70421075664381d51989084606d8ca883ab1a940018b0f14b62dcc4e882c3004221dc39a874104222f3a0e7c4f309ea13b410f81cf198a089435281d513a1087e001821e844b1a9464141d58d4a075210fc4f5161d08663518cc4842f03942b1831c842b27d40868c8080b337dc32a80210ca2193c02c89f2842733743038ce28423198c1af9284841f14b42b983bf041a07f47d28eda80773cc401d90431e79082e34087d10e6e031e33d80c6840708f41c442018bf20c445ec41ff8bf22f6411c85aa818f031c47341f984720e220fbc083206107be33384a08057339c107802b07b62f0c72b40498e6e0b2c083852d0ea60d340248f67086e07fc15a41eb8cf6334c147800103d638bc34041eb851e000435189f50d02000c47381eb09c632020f5c10d0c45079632884d880f301e439841e180f2224a0efc32519e907663528cc482e33314352817083171aa40c541d59c122dca0e7c9bd16c629240d68c6a817f043405f403b9e6200ec1339126838f10bc7c3418b961e2ccc0da40c78cb6073a04ec1070139028657a8a19011629ea03fc695088e42f40d180f5010501f6026868080f31d4449686a700f2228a03dcddd1ac212c4166407986c6249c27a84f1001e01e41a685270176075403f807d1c22076434487250d9e1b5c6a5929480f30d8c49384f5001e028443181c7031613d400784eb00f20d2c0f280c703c101e603d8079103a1f940ef8842838f4b9439240c78c9e071c40380c70fc2357440240c780f601e40868459018e20c43c586fd06f507962928e1e83c301ec03c88290ff2230c0efc20b06f502861b1892709e213d4007885b0ffa20ac01080a0831713d400784f10316216c3fe802103be20ac050c109014222120efc4f5001e13c413081de831713d4007886309d613d4007818b04c213c40f081df0fc1078627584f5001e062c13084f100420434050882303bf0d3429380bb03ab07540ecc1c71d19075603e87250dc21b3a0c5c18b0df21ce437781d5021e12ec315849b05c2008440041d592e6156c430418b80f601e41bd818b0217042c4b940a18a8a1eea04dc0c30cfd016e9518388802300447c9402180420c8c6088021064601cc03185d5162a00841918073161e13c402d866900c6176407684eb0ad62b7457d8b05058e343202dc06300420c8c03985d11635008602f81d50ba200840008b828043075402f85d903aa008402d80ed09e213ac02f80010baa2df402f85c1000215ac5b68b650136156a02dc1d500b600840508001171d028602f85d901da1754275832d000207642b5865b16da13c45b2810d074e02820ecc001169215e451241d58002016c1988b8c80b7000402d41d1a2863a6c1eb9148839f0b7c45c41cd8d26133a0e5c5f108d617d20e2c5fd0d0e072a0dfc4e3044906d616f8b0e835f349c4c941ad82b63824638405792ca015c511810d142106ae21e848c834b171407641a18fa21cdc17288b8822f000c00640eb8ede03ac2828116833f1d14379926514a5066e58e804d1975065e00184e7005d065600086d4827b14944b086031c9204f46aa41898a4e2e8a09fc13f1bd504f6343813c80b319ec02c4177804a1c0a0b5c611132d02a610380a9008105863378d1e82ab030c20a414f858a07cc182873b0e6a1d3c9888bcd0d3a3c320a5ca670b8a298a047c08f14ad04e649e8a12823b0d2c741410189de14c2075c5071bb1035e1dd802681a30a84146405980b2052a063c71f17f20e8c61b40a18cc6126c46b4073800622e2034c12910d5018e02f80630646006c4ed40638036000c587405f80360086010800116f5016e0018ad480b300041928762804300043528b8e8037000401089890042006c4a4805b00b200844dd405980be1a1431c866d09e213d4010801b000214940398e1f1696018c02c812906d622340348321127a26644cf85c51fb101ce02f86850c7613c42758021000601a416189611382272c72381ed03e60adc4f14069804225ca02cc05912dd017e32f802113e5016e010805b0cbe27ca02dc05f00c61a1433684f109ea008420f80ed078e278c423805b2409018e342863b1321017e01089610cbe00844f9801b083e0d14045801b000613c41a4402180024534001802100be13ac45c405f804213ac191805e809f293c8b140218006197c010804f06462c8a02fc0011719013e000865f171a008600d8001009e289c027800116da0004438804f1706000427a8021001e) (ReplayFast.packedGroup 6 0x4ee0028d20821f001441e4101800a2dba06bc005178902a60028b66814f0014554409d800a33da048c005194d01f60028bb480e3001459e406f800a2efa036c0051559014e0028e09171901066518005800a1f72013ce6b027d00361098cd88013129409f40059cb60024001800509c613bc0138d110019009e0048523051e197c321868f1c061b5473a80b4800b002400284ef0012001401384e50011009e32f86590012001403780d70d021f4439b805303da000c0c54009804e02a400440279cb61a8c048804103da1c5c32f8e2d171e35dc39f87d500fa00245f28ac30122010410681ed223e1c5c34385f900e20fc43ee812514e2043c036813f004e072c63380a70b4e41c2048c7170cbe07ac3e8873717ca08541654009801233d2037c67b00120612026ce99027d00260488009042201341d0849722520274004804d074214ac108835303d61f443d281db00de027469e8e5b107206ea026c1ed009a084404e81c503da01bc04e825b051e07ac3e887a50b2a0e9407684ef04b60a3c0f587d10f4a16443148737000606d2026c003009a125c0f587d10f4a1cdc0cd40c78dc604fa04ec497223e07ac3e887a5051e002410887dd00de183c0f69129074101be77c80098012147c34482110c0601bc063809d043e327a063c09d0012147c344871705b2125c0f587d10f661e9414782110c0615b44228cbb073e07b409d86ab018e0d2c1aa8c02813b002428f810101da1c5c24b81eb0fa21ecc3a287370f4a1f3c14782110cba24740db86a3013a15b44228cbb073e07b409d8a371f6634fc528409d8d4606dc10f8717092e07ac3e887530e6e0844536809d17b906de3518009042206dc34486ab0d522f3c0748ba6836f125c0f587d10e8a0404076891d0cba002428f86890e2e1cdc3d287cf051e084430182c50596041c0db856d108a1acc1cf84990436031c1a58a5e836f125c38b828f0c2e002428f821f0422180c34486ab018e0d2c4d14009843e1c5c24b81eb0fa21e5c3a987370f9e0bdc20f8211027e399c04e82250416127c2b6856f0d461aac536816324ea0b242858537036e0d941fe80090eb9089638b849703d61f4439b8e670ea6084404e8225037e295438b849703d61f4439b82cb021206fc4e54225892e07ac3e887370e2e399c1658753042202743a2810101da04fc25c8a4d02121a8c4e2421f8cf62094343821101d2396a080c21102021c5c24b81eb0fa21d4c39b809d0d461aac8948ba682031c5c24b81eb0fa21cdc08082cb1ccd0406080871705b233ea108c21125310866288813e84231f74192828f000207ac3e88e970e2d083e2de813e8123000c048420b8cba0db20cdce950335075617b82ef176d007607686950d261a2c2788c1303aa11341ef80bb003a0a644b64207874603b20ebc1e32059055e322868700022c446e940e98c061494074406f95fa031a00ec4f1003a2104001812902ad00760eb806f0039075e51d8001121501be2788207121622ec0378dc10006055e67d815680df00042e8898900de1bdc17d81d70f61081e485806f117600044c486f705f608cc3d883df06d507460f982e48297052c0764149a37246b41be90f0828313d407680130282052448581d102ae0b744b9409d860a0b2c0f6809c80b3016472641fb80b240aa0f1c0592239077e02c901880d7016403541dd80b207720edc0591d05072e02c88068373016418041a180b2137a0b9c059223105be02c912a82ab0164387413780b23cca08ec0592091046602c8878822b0164843411380b20c1a07bc05901ed03a602c925481a301640f140c780b21a62028c0590c99012602c811c805723640a084a9099d009e02c805103f500160028041046e011402d87dc800b016402480410006077c33d80e90d0e15dc72d820d000a422c27184cb0cf217345ec400583be010401380e91cb6148c00180490226081c2fc8071041a0fc46bc857712fe07b48a680ed000a0e7c2d080d107f600ac286856708e2031c39d874d0d4610a4633402b8b7a158c351802b112a2532068c5f90aee0342089cd050225001600286e303b6072a074c67b19a6138c0208003229a01340f686590415009e020914d0006077c1df802703da1794586820a8093077c07485f9009201040018115026e0d340b785a11b4e0ed44bf852b1e0a04640ce817302a905be02481df01d204dc092848d008245340768bd90476242a09bc67b181e04540ef80e912fe0124020914d000604dc1da83c50b4205bc782811903423fac1398a1d04de02dc71341a18bf215dc07682a1039605cc17685630bc623220b7c1df00821684433413783be03a44bf80410b02077c27180e917b2009c33d804103da453400190a1020e17340d08592822b0164074852b02dd03a6001914d008201340f6867b0d4622e47168633171d012602c804103be19ec2ff83bf026e1a8c02487dd19e63c1c49882e7253e2f941258dc5070e1b3a024c7f1077e045409b8901041d01063ee81df04224534001834d008214b42ff82eb0cf61a8c45c8cd303720c6491792311c5a2f9432280e90d0201243e842118676077a0f0c51f027d077e0ef87dc83b301646d1870683ab016403f912a812b030c04a417184ee271a09fcc2d02e204fc2bc41d3869a4a840dc413f83aa36ec65e81d5185a3aa4001800102e2)))) (q (q (ReplayFast.packedGroup 6 0x6dc04080190062000c010801d038a01b429280251206000c010800b038a33e494f873526220b0c03e819b0bca420c786806f073e171a012c00b19f21cd448181830ae2362424c873b0e9e04ec2f083f1043223cc24e80490081007629281070032240c040806d00060f2401881b70042002c00e813b06ea3f5470280110252138c08b401d844e002c94f811b03361cd4125931102220c2c1ab815f02c62e7c09f40198006041c45c8025003202040368003020e00c40db8021001600e403887350e82071400e8041180e066c1af809c803b002c29284e30112082c00e40258032041c04381c5020e0f24040870900e601b400181b70042002c67c873d0df606d4012818d0006041c0db80210102002c67c873b0e9a11c403680311b52013c775842b02be138c2778b27041e220c2818e4b029a3bf2043c081020e06dc018806d0032000c2b3852303fe22e40438877038902260108039010f354c39e87610fe9020600283de80db041c0644053820201b40488b2901ad01262718d52806300140188388807301c41704031800600140838031009200e445c40498a4a03a4024907d012d00e60188107000a0f7c0db80030042002c01c835706e201c4153829f05c21cd4988819b253e03247868121120617ec10585f280730d5c005801912064a7c08f819a8063041c0db8005000600840058031016e0f241c4835711724a7c0cd837102220064125890280630f240838003036e008400283df014a4a7c06481b501163d0a012d29f011606d2011c039151d001600181071172041c01182bb004a0ae41558003036e00840058005058633e439a874105ee008c0838003036e0084018854f1e76152c2368041028a04cc603869d20a100c6083809c800b4a7c0e280190336240c9c481530b6e07cc00240238062138c0838d530046041c0da800b020e06dc018800309d2014c3c5873f0042046c45c4053840e1302018c023004a0af40018107036e008401880530a46159c24880bd015e16e436a811702ce1f640a88d2319821a8404e4053820e13ea018c0250006041c0db8021001613bc2e980530062351c7e9824d022d014e01182bd0576041c0018579014a06dc0278d530142014c0474023804a0ae40018107036e0084043802318263cec123808924ae11a41138093022d008e04382b906e200940018107036e0084113802301e205d40448081021e0044429408985723cec2a582468047009433a822705720aec08380030a32008c79d8247022e190407f4023821e004401140878a4a0ae4083854f12da159c0128003020e153c79d816b0a4a0ae415e82bb13fa11a422681b700420a142ff807d800a027445c8903253e053c0cd4039811601f2012c089020e0ae415e82bb000602cc291803902f204ec0928ccd0032076c043810509c600947884179820e06dc001802123b100e639180390acd02ce0448107000606dc010800b016604940a040b3820e04ec48181830ae201cc15d8003020e06dc010800b253e02cc0cd411b80160b2c0cd4073820e01ca044c10703060aec1558003036e0084002808911720aec0018107036e0084005811b0e76074494f411b8e5e062c390408988be00140c1800b023605e494f81930b6a07cc0e88007030a1cec1cf848504f21d3c138808906b2112c672890282f3002c45c8005253e07cc6d881d08237001431a811b032e354a08dc005117234b494f41078006041c010897309e2006c2ea85c109ea002c0bc89e31382065c08d41798006041c0108973003617541e489e302df07cc4b040d593be256c4f089e701aa260a054c0a9055d041e27584f509e2000c0838527069a304c05d83df089a1b5408b925682af439422e9046828304a47e5410789e2000c094800b1f95028e0018cfa80170954001800b19f500760f682188017041c7b391290a4e00742b380e1069a0674005816f0282110c27484eb01ba028c7fe8013069a06740dd821509b60862005c15f0d0e18e40bc92c700164b841b3800102ae4e3c9968e048283304c08b8578803b041c293834d033a057c0a0801d089905068948c1300020f7c79d84690a96045c31c817916b64cb40ab401d8006041c12a92e102de00740db88b9021a354a00ec00322523d9c27a84eb07be3a0400e856311ba048c0518ae702810956278810709de095427884e30a463d9c1a688dd033a03ec0dd4255836e095408484f1019109560018e3084a7412c0a390e88493264c4a28935129a24e406a8946800f074467f8006848f14946b2424583c2082c10940ed87ba03b2120c3d701d9019e03380ec84630f6c076422f87aa03b2116c3a901d9089628084b4843f14042a9421b8a024b8a10ac501251105ee280817a827f144c09f42138a2a04fa108c517027d0836201813e8417102c09f42018a9a04fa0ffc51b027d07b6255813e83d71a2409f40cb8196094a04ac5fb0129071e1c981c681630004058409b8bf6026a0edc57703fd050e2bb82008263242c07640af817a02ba058c021016102d61f680b4815316240984025804a00f40a181ba80df3204054835f00dd072e16b858700a101c616282c300e100160028ce0838b00145c640a1800a02820ddc0050ff506de00289f2811f0014047404f800a013a0dac00518c9008e0028022833700145f1418b800a1f6a0c2c00507c1) (ReplayFast.packedGroup 6 0x86c067820b02a900f6018800901b22702012c0190062000c0048a3514c6293452a82c502c2065c8ad401d8baa0062005c34d071600940058123003a0d3400180090269007600c834d0716009400e80090472376a012c34d07160aec00c801d00160d341c58009004a03740718fab03ea08f46ed403380322c04342402d88c205da012c019005a00740058005091a05fc00180091bb617541e38025025603cc0988021015602a402f8ecb00664512016c019003a002c002848d02fe000c004802d1bb617541e3802500860ffc01e805f80120f1c002848d06e602ac0548ecb21fe0304832404380320074004800b0baa0f1c002848d000204c2012c48d0006009401ec021026100962468031001202ac05491cb1fbe0b748a2401d869a0e141c582990039002e1a6838507160a64005801d80323f8c1b8400b8a5a0d341c28003001202ec012801903a63a046dd8009003a13dc3378003069a14b470e8d0f070a0e2c14c805f007a010c10a800a80bf0064687852d069a000c004819d03c63792021c38507160a64062803d042a07b41068218807b05cc0d840398032036c2ea863b224100c60018005161d00be0de815c805700643378685047a058446e84eb038203945a68060804b0654970400f9b760062004c0190012132c01284f3001e13c404380211f962c3c084801f83662982008c9e3034a27aa004c019004a13cc00784f1037e00e434185d10022027c46e823d04762d3401586950d1e0d2c018802f046a051400f8009018e02d401e8883008630f4374845303f604bc2ee805f0076226c01089730156099403f81f305fa250c796405f80be01bc010827e80bf022402f80aa811305b455b406fa1d2428c7a391370196461a02fca8114ea2a8c550815b13fd007e00c803900561a3c27884f30022027c0078031037e00bc1a58025047a2d342e8823b003e017c26784a7095205ec1c4802111ba214c037803b053e1ba40e48015091a01dc05c90e70842291a037ca0913f627e45018a0b140e0b0c2b580ea80bf0064015868f09e6003c00881bf09e2027c0178fab016e0dc461e4031803200e434180da805700e4008823d0715007e00c8039002208ec11e84f311ba13c40df801f00de00ac345868f1a6637bc6de8293070609a49be402b803206fc2798011013e045c00c803909e206fc037801f09e600440a2805f004a08f45a6823b11ba003c10183e72546114c7d580888023006427984f1037e0044018848d0a5200ac4358087803213c48bd405f803213c4279805f1d7e016c24a405f8032264c279800f12e613c42468529004a0f242ea85c10fb202541c482ab04660c0c04040318032004406384f3001e13c40df805e80230064279800f004a00440df8031032a045a018c01909e6003c01280390792175438a85d10992131401e868309e2021c11982bd057236bc04583850d2a1a3c0308453022a04c401080ab032200c4859408b803200e41e480250ba213cc007803d0baa1c5492b808680bf007c02f40879d4a0e2201cc019004a13cc0078ba11b761a1431e863b079200e41f38389169a169426792a30e2a00f4093403980321a1431e8dbb17420094279800f09e206fc15e808711ba3f740a282371f560f0401c80c7091a007c04480211f96094c5878109029629848f3855d21d9022600f848d015601bc7f391111ec6478c49b914a810f00640438ba124ad021e00c83c90d0a18ec31e8dbb17420094279800f070a302c34a84cf0b4a00f438a884e80fb22f4246405f8262017c0444025803200941a68ba10361009600c852b069a13cc7408025016a01dc7ab934a804b0064740834d09e613c403e80250d7a1252012c01909e60094043813080fb01f40df848f022d0206040898281133b4c90982412405021e00085788103261c4a8807f04d901f600c80250a5613cc00784f1037e190c0f584cf003e3a047d5807c804b0064295834d09e6003c27881bf004a28cc0f5801f1d02041403ec6d50db6017e010806e804b006429581bf069a00945d08145099613cc00784f110e23a0408281ab010201f41c1822b00be01ee03d8eb480bf0064279800f0042017c4b98087011208c47f282dd2291022683682fb23e901f6151807d072d021e02f8e7105f63b02040c01909e60094740852b069a132c007807d1c4d01ee8eb823123a5009600c85d1037e1a0c345852b069a132c6df84c309e6003c7408117020a01ec03e802480ff25440f9898280fb068c03f842680f700640df868b0a560d342658dbf022e167434184c309e6003c0ec82051a4a077a012c0251c7501ce001808d02523e5a038c10d017e0562037c06f139e2772037c53900dd019e033815680df14cc4e4406d8ba20062029c20b0bf609141088647069d013e1058dfe8093475484f850323a101061088dd5027d00e60e685ac806344148e991f122de05a48ca402581a208fa011cb1103ce0972003c10d000d006666980051049002e1008368800b002c1ab80050711002e0398107010201b400181b700420094039801d0032020403683c9020e00c400581ff0072008c0208209025e3baa020c1ff042601ec2b3403983d6240c00181b700420b2c162891702221cd40af885104964c44107813f014e07b45eb811700a5009608d8735262204840cd401d820e000c45c83c9020e)) (q (ReplayFast.packedGroup 6 0x460108fca800b222c02b835d011e00140858008801f007c007841d0046004400a801d078e000c018806f0b820e7c43589730032021c4c9811d079a3e040af82c90eaa1db468b89e2802b01cc0078011003601ec2b1801f002e05fc0118559000621ac0fb81c701ea009c03380748023005400f800f083a149c0bf8023000600b400d805b026218ec01e8035002221ac243869b109d00d689085a90b4a42e434a8cae8023007c00d8559238e004475e803502ad00f600f80230312016408991c7007a02a2016c00f005a21ac00e89e3001e00b44358023003e000c04f89c1007f065c8e3402d802a003c00e841d02fe008c2ac8003090e00848e3802d007a016434d9133007e01060ab8eb4807b008c00f83750072348a016c0230006121c00f89730152044c00c869b226607cc4f140218006027a007c5590006003c0108063003a00cc043802c8067007c46e8023000607046f68032805b007c001800f00421564031801d12e6010c0118009032e08f411d88dd02fe013c052400f805a003c00f8105254646ea019c03d078d00b600f88dd0a4e008c001800f020a02dc071809906a6020c452802d04ad00560118017003e1de2007c01f0046013c0078237047a00cc8dd8081238d003e027801f11ba019429380230006003c072809900ee01141a980152376020c01d825d0286020400f80a2801f013c00f88dd0a4e008c00b8003008e02440078fab205a121c6a280b7017203d407c8841013208a414081a906a601448ac804104ae01740a180850bce00ec8ec808300f2467a048c01f11ba1ca4023801f11ba02440278023003e021c8dc822f015200748e14091809e005c420819901be28e4210809080f7007c03d40a798c6319c3038c608147471c0828eb480fb342403e402d805a2162048c0a301222d82052c149227e46b418f8f4e805b00740fe802c81132ae40898c5a810302040cb8088800b001409c4019827a0062051c00503a90286002832a813f0014058409d9742006204ac00506a9024e002915081230014177408f800a24f2046cea90031022e6dc8018811300144664087800a2232041c00511510206002886e80ff001454a407d800a2452039c0051c9101c6276801880df1a0c00c40618ce2006202fc66f0031016e342801880a31a546cd404f800a0daa025c5fb009d011e00280030162474a021c005000237c44cf403d8e520874023805510b21a547798d06807300340cb89708063020c6f680190d06165c07b402f81e640b40df88d88057001446d4025800a23f2011c4f10031007e27a8018802f13ac00c400b800a33ec039400994be001600c801f02c2005c002800b006200240118c71138231b45b2815b1499008e011800522f5008e00b8005066a0064011801f001200c40b08005035a45f2011c0190016000c00f8021006204340b08017144e2f8452a401f800a002c00f8019000a00246ed85d51c1a00240028d510032000c004800b000a33ec6ed85c10062065c26087870e5e345c01183c912c1008e0048003001633ec260878b0e7e00c400b802110ee242459d40178056005c3528be4802f0064001800b001204a47f180170002008c7e7802b000a13dc2688ea9004a351c5d085c100620b2c39e86bf0ec200e40178fc9098234b41e3803d154e078470f402f8012065c120802f138100e6018800918e6278c48481bd048201c2015c0190002002c0048ea91fc600140188c7114c22f3c48481971c19008e004800b0145005e0028019001600242468017087610fc217802303621e7c347834b07122d4475f80ad012a084c6ed80191b760e2400580310006002434181f9047a175408e805510b2241c2c382d7039608940d080691326092406a816f0301008e00c848d002e06ac21d8b79085e10fc00580010ce22e8401181951c3e010c75f83890056172c2cb818f1bfe014495d8039020605d2015c3890016002402a885902ea1ba401540438032002c24680170876008c0ca8e1f174219c400082f7085e10fc0d580c308aa119423381e9015a084c03a880f007204dc11c823322b244cc8ea81cf237500e60058003001200ac2d08597007607944298a0c8057002c001800900aa2164096908510a600ec506402380322e842e08001091a005c217843f087606ac1cf800908e2002c032823d042e0fa4023802b01da3fcc0568ea9079a1dac42980d3114a067c500401780321234005801701ca12540618023071606c411e8ba080470d2c13e4017803236ec00c80170072008c33881b10d2a0184073805a8047008c01cc48d00161a5c21881e1169a06c410d8b5100020122011c48d0016008c34a83e7086606c45a88001015a00a602482128047002c1e4848d0072005c004845100c2118c02180b701ce30f420b8371000200a41058023009608fc18482211ad201440f684f680970f240058003001202143828895114a2832014c3710716105c1e48003043e012c08a805f00de00a40be406f80020f24005800303ba1a6c44a8a61114a1a94507405f801208fc46a84e109ed012e323839902fa05c417a401780321234005803100060024220844307a2038403e923f018602b410987730092387c000802100962a2404a87d9002a004c00b838904520b5c15580390486161c2e0868300a208940d0899301aa02040b7879a8087) (q (ReplayFast.packedGroup 5 0x234001801700c215fc006800f00221a6c005817f000e007c01183c7001200041039131004a01fc01381f100523aca007c009000601cc0868024800f001c005c003005600140118129000203ba003c00500560234045809d000e08d4019801304a20084005800e8027007c46e8017000600bc07d8198801f0014000802b0046022c00f808d013a08d411d823d11ba0034030800304a2007404b803b03ae0014015808d0116008c00f801b00720052005c02b000a02340038033003e237429281b90bf6002c028838707d2004c10a8198800f00ac2928005003e0004003839f02620014000802b003e0024116817f0ab20104015801f0ac6005c07d800f1ffa23640cc4007800a000436a802d00560014045800d001202340018025083e005c00280010006001c044801915562aec2b5810d151e41cc0f78734800f001404e85c1000200c408680071a5a3362018c9e303e606ba003c0050002001c049402d801a0024002808d011600040018ced13ea338c56180071649002e006809b0bf600ac29280050116005c105804b00a63e5432480fb00150036002809d000200dc00685c9006900360158005011600dc02c8375005a0024046809d0b82005c00f803d0062003436487ab0ec2319c6af8ca4807b065c1674037800a00ac011802d0006222c01b402d8056008c001802d19f600ac0028023000600de09480011f9500b6004800500560234045809d0b82005c00f800100b20dd40168197006200dc6fa8113014e00f42b586071e1e327a01ecc99093601f201bc0050046007c0008033078e00d636a811280630014011801f000238148e78113078d00b60158005011601641ba808d000200348ec40098056008c0044029800a000400b855911b2055a013c0050006027400f800111ba08f411d82350076456400e802f000a000417b8fbd019a3baa010c0a11479007600280610eea0464128401b800a000417b90451f923d0412790e2802b001400082f720a23f54877824f1e99003e00280010051002e002806104460c6a002c01b001e001400a81c309ba01c400b81bf0016000c03683f907fe03f402a801d091a008436a81a124e20134024843500d6066404a401d8006027c098400f802a017c00e805a801700140a2800f000a070c001802f02ca051400b81990015006e0078015828a0012007c05f00b5002e00181bf013e002a002c02b0042008c001800f002a222c002801b12e61a9c047401b8006008c0078068800b0054002800f0046007c2ac904711ba01948dd8f43254600dc05190e5028e061c0d3893f040e0e4200ac0030046003c0a040058006008c00780050252) (ReplayFast.packedGroup 1 0x50056008c00f8001011a002400383c7007e000c002808d000e316a001c0050056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33566 : (runProg 6 (evenMask 217) (s33566,get4 s33566 0) p33566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h35 h56 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33566 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4015 u76 76),Z7182,(R u1 Z5 1)⟩,⟨Z899,Z4927,(R (R Z7798 u35 35) u99 99),Z899⟩,⟨Z1898,Z5620,Z1898,Z1898⟩,⟨(R u126 Z2816 126),(R Z6560 u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4372 u93 93),(R Z7299 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,Z5211,Z1116,Z1116⟩,⟨Z2058,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2058,Z2058⟩,⟨(R (R Z3095 u44 44) u58 58),(R (R Z6772 u35 35) u99 99),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4662 u56 56) u120 120),(R Z7466 u80 80),(R u65 Z430 65)⟩,⟨Z1351,Z5382,Z1351,Z1351⟩,⟨Z2295,(R Z5972 u80 80),Z2295,Z2295⟩,⟨Z3470,Z6919,Z3470,Z3470⟩⟩,⟨⟨Z653,(R Z4804 u76 76),Z7641,Z653⟩,⟨Z1634,Z5499,Z1634,Z1634⟩,⟨(R u121 Z2548 121),Z6260,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7055,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4060,Z7206,(R u65 Z29 65)⟩,⟨(R u84 Z945 84),Z4955,Z7846,(R u84 Z945 84)⟩,⟨Z1925,Z5648,Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R (R Z6648 u35 35) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R (R Z4457 u56 56) u120 120),(R Z7356 u92 92),Z295⟩,⟨(R u71 Z1171 71),Z5259,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R Z5813 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,(R (R Z6811 u35 35) u99 99),Z3231,Z3231⟩⟩,⟨⟨Z485,(R Z4718 u127 127),Z7506,Z485⟩,⟨Z1395,(R Z5414 u127 127),Z1395,Z1395⟩,⟨(R u126 Z2384 126),(R Z6044 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3522,Z6953,Z3522,Z3522⟩⟩,⟨⟨Z703,(R Z4833 u76 76),(R (R (R Z7690 u35 35) u92 92) u99 99),Z703⟩,⟨Z1717,(R Z5517 u93 93),Z1717,Z1717⟩,⟨Z2602,(R Z6316 u80 80),Z2602,Z2602⟩,⟨Z3763,(R Z7079 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4216,Z7245,(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4990 u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1965,(R Z5692 u127 127),Z1965,Z1965⟩,⟨(R u121 Z2958 121),Z6722,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4516,(R (R Z7401 u80 80) u92 92),(R u71 Z329 71)⟩,⟨Z1235,(R (R Z5310 u56 56) u120 120),Z1235,Z1235⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5832 u56 56) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R (R Z6849 u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4743 u76 76),(R (R Z7532 u35 35) u99 99),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5432,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,Z6124,Z2423,Z2423⟩,⟨Z3572,(R Z6993 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z775,(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z7738 u92 92),Z775⟩,⟨Z1756,(R (R Z5550 u93 93) u127 127),Z1756,Z1756⟩,⟨Z2666,Z6408,Z2666,Z2666⟩,⟨Z3830,Z7122,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4279,(R (R Z7265 u35 35) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5039 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z6747,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4592,(R (R Z7444 u80 80) u92 92),(R u71 Z364 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5342,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2241 u99 99),(R (R Z5860 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩,⟨⟨Z606,(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z7596 u92 92),Z606⟩,⟨Z1569,(R Z5463 u127 127),Z1569,Z1569⟩,⟨(R u64 Z2474 64),Z6192,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3610,Z7024,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z4890 u76 76),(R Z7758 u92 92),(R u65 Z849 65)⟩,⟨(R u108 Z1858 108),(R (R Z5583 u93 93) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6488,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3975 u76 76),Z7149,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4022 u76 76),(R (R Z7192 u80 80) u92 92),(R u1 Z16 1)⟩,⟨(R u84 Z904 84),Z4931,Z7815,(R u84 Z904 84)⟩,⟨Z1903,(R (R Z5629 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2837,Z6580,Z2837,Z2837⟩⟩,⟨⟨Z247,(R Z4393 u93 93),(R (R Z7313 u35 35) u99 99),Z247⟩,⟨Z1123,(R Z5222 u93 93),Z1123,Z1123⟩,⟨Z2071,Z5794,Z2071,Z2071⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6784 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z452,(R Z4672 u127 127),(R (R (R Z7472 u35 35) u80 80) u99 99),Z452⟩,⟨Z1378,Z5390,Z1378,Z1378⟩,⟨(R (R Z2318 u46 46) u61 61),Z5988,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3488,Z6924,Z3488,Z3488⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4810 u56 56) u76 76) u120 120),(R Z7649 u92 92),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z5504,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨Z2560,Z6270,Z2560,Z2560⟩,⟨Z3713,Z7060,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4079,(R (R Z7220 u35 35) u99 99),(R u65 Z33 65)⟩,⟨Z969,(R Z4965 u127 127),Z969,Z969⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5652 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6666,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4468 u127 127),(R (R Z7363 u35 35) u99 99),(R u7 Z302 7)⟩,⟨Z1177,Z5275,Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z5817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z6822 u35 35) u99 99),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4724 u56 56) u120 120),Z7516,(R Z489 u76 76)⟩,⟨Z1401,(R Z5419 u93 93),Z1401,Z1401⟩,⟨(R u126 Z2391 126),Z6060,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,Z6963,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),(R Z4838 u76 76),(R Z7695 u92 92),(R u7 Z713 7)⟩,⟨Z1727,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1727,Z1727⟩,⟨Z2610,(R Z6340 u80 80),Z2610,Z2610⟩,⟨Z3780,Z7087,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4228,(R Z7251 u92 92),(R u65 Z66 65)⟩,⟨Z1023,Z5013,Z1023,Z1023⟩,⟨Z1971,(R Z5697 u127 127),Z1971,Z1971⟩,⟨(R u121 Z2962 121),Z6726,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4543 u56 56) u120 120),(R Z7410 u80 80),(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),Z5315,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2175 108),(R (R Z5840 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3357,Z6857,Z3357,Z3357⟩⟩,⟨⟨Z548,(R (R (R Z4748 u56 56) u76 76) u120 120),(R (R Z7547 u35 35) u99 99),Z548⟩,⟨(R u126 Z1539 126),Z5437,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2429,Z6136,Z2429,Z2429⟩,⟨Z3582,(R Z6998 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z780,(R Z4869 u76 76),(R Z7742 u92 92),Z780⟩,⟨Z1760,(R Z5559 u93 93),Z1760,Z1760⟩,⟨Z2680,Z6428,Z2680,Z2680⟩,⟨Z3840,(R Z7129 u92 92),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4312 u127 127),(R (R Z7273 u35 35) u99 99),(R Z162 u20 20)⟩,⟨Z1088,(R Z5050 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5752 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6752,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4616,(R (R Z7448 u80 80) u92 92),(R Z386 u80 80)⟩,⟨Z1322,(R (R Z5349 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u108 Z2273 108),(R Z5865 u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩,⟨⟨Z620,(R Z4787 u76 76),Z7603,Z620⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5472 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2507,(R (R Z6208 u35 35) u99 99),Z2507,Z2507⟩,⟨Z3627,(R Z7038 u80 80),Z3627,Z3627⟩⟩,⟨⟨(R u65 Z856 65),(R Z4894 u76 76),(R Z7767 u92 92),(R u65 Z856 65)⟩,⟨(R u108 Z1862 108),Z5587,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2748,(R (R Z6508 u35 35) u99 99),Z2748,Z2748⟩,⟨(R Z3986 u76 76),Z7158,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7196 u80 80),(R u65 Z20 65)⟩,⟨Z909,Z4937,(R (R Z7822 u35 35) u99 99),Z909⟩,⟨Z1911,(R Z5637 u127 127),Z1911,Z1911⟩,⟨Z2863,Z6600,Z2863,Z2863⟩⟩,⟨⟨Z270,(R Z4408 u93 93),Z7326,Z270⟩,⟨Z1127,(R (R Z5234 u93 93) u127 127),Z1127,Z1127⟩,⟨(R Z2079 u120 120),Z5800,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3206 126),(R Z6790 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z460,Z4688,(R Z7480 u80 80),Z460⟩,⟨Z1386,(R Z5402 u127 127),Z1386,Z1386⟩,⟨Z2342,(R (R Z6004 u35 35) u99 99),Z2342,Z2342⟩,⟨Z3500,(R Z6934 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z684,(R (R Z4816 u76 76) u93 93),(R (R Z7653 u35 35) u99 99),Z684⟩,⟨(R Z1680 u35 35),(R Z5508 u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6288,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3719,Z7067,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4091,Z7227,(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),(R Z4971 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1952,Z5670,Z1952,Z1952⟩,⟨(R u121 Z2950 121),Z6704,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4484,(R (R Z7377 u35 35) u99 99),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R Z5289 u56 56) u120 120),(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨(R u121 Z2126 121),(R Z5822 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,(R Z6839 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z493,(R Z4730 u127 127),(R Z7523 u92 92),Z493⟩,⟨Z1410,(R Z5423 u93 93),Z1410,Z1410⟩,⟨Z2402,Z6084,Z2402,Z2402⟩,⟨Z3550,(R Z6972 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z4845 u76 76),Z7699,(R u7 Z720 7)⟩,⟨Z1743,(R Z5535 u93 93),Z1743,Z1743⟩,⟨Z2620,Z6360,Z2620,Z2620⟩,⟨Z3801,Z7101,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4244 u56 56) u120 120),(R Z7256 u92 92),(R u65 Z70 65)⟩,⟨(R Z1047 u23 23),(R Z5020 u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1975,(R (R Z5705 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6738 u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4560,(R Z7425 u80 80),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z5321,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R (R Z5847 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3375,(R (R Z6864 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z554,(R Z4769 u76 76),Z7572,Z554⟩,⟨(R u126 Z1545 126),Z5441,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6152,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3589,Z7003,Z3589,Z3589⟩⟩,⟨⟨Z811,(R Z4876 u76 76),(R (R (R Z7748 u35 35) u92 92) u99 99),Z811⟩,⟨Z1764,(R (R Z5571 u93 93) u127 127),Z1764,Z1764⟩,⟨(R u84 Z2701 84),Z6452,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3859,(R Z7134 u92 92),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4340,Z7278,(R u84 Z179 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5055 u56 56) u120 120) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2030,(R (R Z5771 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z3048 121),(R (R Z6757 u35 35) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4628,(R Z7453 u80 80),(R u1 Z398 1)⟩,⟨(R Z1338 u92 92),(R (R Z5360 u56 56) u120 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u108 Z2280 108),(R (R Z5869 u56 56) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3441,Z6903,Z3441,Z3441⟩⟩,⟨⟨Z625,(R Z4795 u76 76),(R (R Z7615 u35 35) u99 99),Z625⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5480 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6224,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3668,Z7045,Z3668,Z3668⟩⟩,⟨⟨Z881,(R (R Z4900 u76 76) u127 127),(R (R Z7777 u35 35) u99 99),Z881⟩,⟨Z1871,Z5592,Z1871,Z1871⟩,⟨Z2767,Z6532,Z2767,Z2767⟩,⟨(R Z3992 u76 76),Z7172,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4046 u76 76) u127 127),Z7202,(R u65 Z25 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z4950,(R (R Z7831 u35 35) u99 99),(R (R Z938 u20 20) u23 23)⟩,⟨Z1921,Z5643,Z1921,Z1921⟩,⟨(R Z2874 u120 120),(R (R Z6634 u35 35) u99 99),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z288,(R (R Z4420 u93 93) u127 127),Z7342,Z288⟩,⟨(R u71 Z1163 71),Z5248,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R (R Z5808 u56 56) u120 120),Z2083,Z2083⟩,⟨(R (R u126 Z3210 126) u128 128),Z6798,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z473,Z4704,Z7495,Z473⟩,⟨(R Z1390 u92 92),Z5408,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2347,Z6028,Z2347,Z2347⟩,⟨Z3506,(R (R (R Z6939 u35 35) u80 80) u99 99),Z3506,Z3506⟩⟩,⟨⟨(R Z699 u80 80),(R Z4826 u76 76),Z7673,(R Z699 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5512 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,(R Z6304 u80 80),Z2590,Z2590⟩,⟨Z3737,(R Z7073 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4108,Z7235,(R u1 Z41 1)⟩,⟨(R u84 Z1009 84),Z4981,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1960,(R Z5679 u127 127),Z1960,Z1960⟩,⟨(R u121 Z2954 121),Z6717,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4503 u56 56) u120 120),Z7385,(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5827 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3325,(R Z6843 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z518,(R Z4736 u76 76),(R Z7528 u92 92),Z518⟩,⟨(R Z1419 u20 20),(R Z5427 u93 93),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2413,Z6108,Z2413,Z2413⟩,⟨Z3566,Z6977,Z3566,Z3566⟩⟩,⟨⟨Z765,(R Z4853 u76 76),(R Z7733 u92 92),Z765⟩,⟨Z1750,(R Z5542 u93 93),Z1750,Z1750⟩,⟨(R Z2662 u99 99),(R (R Z6376 u35 35) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3808,Z7112,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4264,Z7260,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,(R Z5028 u127 127),Z1072,Z1072⟩,⟨(R u7 Z1986 7),Z5723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z6742,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4578 u56 56) u120 120),(R (R Z7434 u80 80) u92 92),(R u7 Z343 7)⟩,⟨Z1288,(R Z5330 u93 93),Z1288,Z1288⟩,⟨(R u108 Z2216 108),(R (R Z5854 u56 56) u120 120),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3385,Z6869,Z3385,Z3385⟩⟩,⟨⟨Z563,(R Z4777 u76 76),(R (R (R Z7590 u35 35) u92 92) u99 99),Z563⟩,⟨Z1554,Z5454,Z1554,Z1554⟩,⟨Z2454,(R Z6176 u80 80),Z2454,Z2454⟩,⟨Z3595,(R (R Z7017 u35 35) u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4882 u76 76) u127 127),(R (R (R Z7753 u35 35) u92 92) u99 99),(R u65 Z840 65)⟩,⟨Z1834,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1834,Z1834⟩,⟨(R u84 Z2712 84),Z6470,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3868,Z7143,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R Z7294 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5205 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z2054 u56 56),(R (R Z5780 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3069 u127 127),Z6762,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4648 u127 127),(R Z7459 u80 80),(R u65 Z422 65)⟩,⟨Z1346,Z5376,Z1346,Z1346⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5956,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3454,Z6911,Z3454,Z3454⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4799 u76 76) u93 93),Z7630,(R (R Z649 u79 79) u93 93)⟩,⟨Z1614,(R Z5487 u127 127),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,Z7050,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z891 84),Z4921,Z7782,(R u84 Z891 84)⟩,⟨Z1888,Z5601,Z1888,Z1888⟩,⟨(R u126 Z2803 126),(R (R (R Z6544 u35 35) u92 92) u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4007 u76 76),Z7177,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4016 u76 76),Z7183,(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z4928,(R (R Z7800 u35 35) u99 99),(R u84 Z901 84)⟩,⟨Z1899,(R (R Z5622 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R Z6564 u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4376 u93 93),(R (R (R Z7300 u35 35) u80 80) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z5218,Z1118,Z1118⟩,⟨Z2061,Z5789,Z2061,Z2061⟩,⟨(R u108 Z3105 108),Z6773,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4663 u56 56) u120 120),(R (R (R Z7468 u35 35) u80 80) u99 99),(R u65 Z431 65)⟩,⟨Z1358,Z5383,Z1358,Z1358⟩,⟨Z2310,Z5976,Z2310,Z2310⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩,⟨⟨Z654,(R Z4807 u76 76),(R (R (R Z7645 u35 35) u92 92) u99 99),Z654⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5500 u56 56) u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u121 Z2550 121),Z6264,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,Z7056,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4067 u93 93),Z7209,(R u65 Z30 65)⟩,⟨(R u84 Z948 84),Z4956,Z7852,(R u84 Z948 84)⟩,⟨Z1928,(R Z5649 u127 127),Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R (R Z6652 u35 35) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R (R Z4459 u56 56) u120 120),(R Z7357 u92 92),Z296⟩,⟨(R u71 Z1172 71),Z5261,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R (R Z5814 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6812,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z486,(R Z4720 u127 127),Z7507,Z486⟩,⟨Z1397,(R (R Z5415 u56 56) u120 120),Z1397,Z1397⟩,⟨(R u126 Z2386 126),Z6048,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,Z6954,Z3524,Z3524⟩⟩,⟨⟨(R Z704 u80 80),(R Z4834 u76 76),(R Z7691 u92 92),(R Z704 u80 80)⟩,⟨Z1723,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1723,Z1723⟩,⟨Z2605,(R (R (R Z6324 u35 35) u80 80) u99 99),Z2605,Z2605⟩,⟨Z3775,(R Z7080 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4219,(R Z7248 u92 92),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z4999 u56 56) u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1966,Z5693,Z1966,Z1966⟩,⟨(R u121 Z2959 121),Z6723,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4519,(R Z7402 u80 80),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2164 108),(R (R Z5835 u56 56) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3352,Z6850,Z3352,Z3352⟩⟩,⟨⟨(R Z543 u76 76),(R Z4745 u76 76),(R (R Z7539 u35 35) u99 99),(R Z543 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5433,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2425,Z6126,Z2425,Z2425⟩,⟨Z3574,(R (R (R Z6994 u35 35) u92 92) u99 99),Z3574,Z3574⟩⟩,⟨⟨Z776,(R Z4866 u76 76),(R Z7739 u92 92),Z776⟩,⟨Z1757,(R Z5551 u93 93),Z1757,Z1757⟩,⟨Z2668,(R Z6412 u92 92),Z2668,Z2668⟩,⟨Z3833,Z7125,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4303 u56 56) u120 120),Z7266,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5044 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R (R Z5747 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),Z6748,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4594,(R (R Z7445 u80 80) u92 92),(R u71 Z366 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5343,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2269 108),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3418,Z6887,Z3418,Z3418⟩⟩,⟨⟨Z609,(R (R Z4783 u76 76) u127 127),(R (R Z7598 u35 35) u99 99),Z609⟩,⟨(R Z1574 u23 23),Z5465,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u108 Z2485 108),(R Z6194 u92 92),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3611,Z7028,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z7760 u92 92),(R u65 Z851 65)⟩,⟨(R u108 Z1859 108),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6492,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z3976 u76 76),(R (R Z7152 u35 35) u99 99),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4024 u76 76),(R Z7193 u80 80),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),Z4932,(R (R Z7818 u35 35) u99 99),(R u84 Z905 84)⟩,⟨Z1905,(R Z5631 u127 127),Z1905,Z1905⟩,⟨Z2839,Z6584,Z2839,Z2839⟩⟩,⟨⟨Z267,(R Z4396 u93 93),Z7314,Z267⟩,⟨Z1124,(R Z5227 u93 93),Z1124,Z1124⟩,⟨Z2074,(R Z5795 u127 127),Z2074,Z2074⟩,⟨(R u126 Z3197 126),(R (R (R Z6786 u35 35) u80 80) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z453,(R (R Z4682 u56 56) u120 120),(R (R (R Z7473 u35 35) u80 80) u99 99),Z453⟩,⟨Z1379,(R (R Z5394 u56 56) u120 120),Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5990 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,(R (R Z6925 u35 35) u99 99),Z3491,Z3491⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4811 u76 76),(R Z7650 u92 92),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z5505 u127 127),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨Z2563,Z6272,Z2563,Z2563⟩,⟨Z3715,(R (R Z7061 u35 35) u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4083,Z7221,(R u65 Z34 65)⟩,⟨(R u84 Z997 84),(R Z4966 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5660 u56 56) u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4472,Z7364,(R u7 Z304 7)⟩,⟨Z1182,(R (R Z5282 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z5818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6823,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4726 u56 56) u120 120) u127 127),Z7517,(R Z490 u76 76)⟩,⟨Z1404,(R Z5420 u93 93),Z1404,Z1404⟩,⟨(R u126 Z2393 126),Z6068,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,Z6965,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),(R Z4839 u76 76),(R Z7696 u92 92),(R u7 Z714 7)⟩,⟨Z1729,(R (R Z5531 u93 93) u127 127),Z1729,Z1729⟩,⟨Z2611,(R Z6348 u80 80),Z2611,Z2611⟩,⟨Z3782,Z7089,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4236,(R Z7252 u92 92),(R u65 Z67 65)⟩,⟨Z1032,Z5015,Z1032,Z1032⟩,⟨Z1972,Z5698,Z1972,Z1972⟩,⟨(R u121 Z2963 121),Z6728,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4544 u56 56) u120 120),(R (R Z7413 u80 80) u92 92),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),Z5317,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2177 108),Z5841,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3359,Z6858,Z3359,Z3359⟩⟩,⟨⟨Z549,(R Z4749 u76 76),Z7558,Z549⟩,⟨(R u126 Z1541 126),Z5438,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2432,(R (R Z6144 u35 35) u99 99),Z2432,Z2432⟩,⟨Z3583,(R Z6999 u92 92),Z3583,Z3583⟩⟩,⟨⟨Z781,(R (R (R Z4873 u56 56) u76 76) u120 120),(R Z7743 u92 92),Z781⟩,⟨Z1761,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1761,Z1761⟩,⟨Z2694,Z6432,Z2694,Z2694⟩,⟨Z3841,(R (R (R Z7130 u35 35) u92 92) u99 99),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4316 u93 93),(R (R Z7275 u35 35) u99 99),(R Z164 u20 20)⟩,⟨(R Z1097 u30 30),(R (R Z5051 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),Z5753,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),(R Z6754 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R Z4618 u127 127),(R (R Z7450 u80 80) u92 92),Z387⟩,⟨Z1331,(R Z5351 u127 127),Z1331,Z1331⟩,⟨(R u108 Z2274 108),(R (R Z5866 u56 56) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3428,(R (R Z6894 u35 35) u99 99),Z3428,Z3428⟩⟩,⟨⟨Z621,(R Z4790 u76 76),(R (R Z7605 u35 35) u99 99),Z621⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5475,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6210,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3653,Z7041,Z3653,Z3653⟩⟩,⟨⟨Z859,(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z7768 u92 92),Z859⟩,⟨Z1863,Z5588,Z1863,Z1863⟩,⟨Z2758,Z6512,Z2758,Z2758⟩,⟨(R Z3987 u76 76),Z7161,(R Z3987 u76 76),(R Z3987 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7197 u80 80),(R u65 Z21 65)⟩,⟨Z910,Z4939,(R (R Z7824 u35 35) u99 99),Z910⟩,⟨Z1914,Z5639,Z1914,Z1914⟩,⟨Z2864,(R (R Z6602 u35 35) u99 99),Z2864,Z2864⟩⟩,⟨⟨Z271,(R (R (R Z4411 u56 56) u93 93) u120 120),Z7329,Z271⟩,⟨Z1128,Z5243,Z1128,Z1128⟩,⟨(R Z2080 u120 120),Z5802,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3207 126),(R Z6791 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z461,Z4696,(R Z7488 u80 80),Z461⟩,⟨Z1387,Z5404,Z1387,Z1387⟩,⟨Z2344,Z6008,Z2344,Z2344⟩,⟨Z3501,(R (R Z6936 u80 80) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z686,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R (R Z7667 u35 35) u99 99),Z686⟩,⟨(R u65 Z1692 65),(R Z5509 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6292,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3722,(R Z7068 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4092,(R Z7228 u92 92),(R u1 Z38 1)⟩,⟨(R u84 Z1003 84),(R Z4975 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1953,Z5672,Z1953,Z1953⟩,⟨(R u121 Z2951 121),Z6708,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4486,(R (R Z7378 u35 35) u99 99),(R u71 Z318 71)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u56 56),(R Z5291 u127 127),(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,⟨(R u121 Z2128 121),Z5823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R Z6840 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z503,(R Z4732 u127 127),(R (R (R Z7524 u35 35) u92 92) u99 99),Z503⟩,⟨Z1413,(R Z5424 u93 93),Z1413,Z1413⟩,⟨Z2404,Z6092,Z2404,Z2404⟩,⟨Z3551,Z6973,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4846 u56 56) u76 76) u120 120),Z7707,(R u7 Z722 7)⟩,⟨Z1744,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1744,Z1744⟩,⟨(R Z2634 u35 35),(R Z6362 u92 92),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3803,Z7107,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,Z7257,(R u65 Z71 65)⟩,⟨(R Z1049 u23 23),Z5023,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1976,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6739,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4564,(R Z7428 u80 80),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5323,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2210 u35 35) u44 44),(R (R Z5850 u56 56) u120 120),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3378,(R (R Z6866 u35 35) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z557,(R Z4774 u76 76),Z7575,Z557⟩,⟨(R u126 Z1546 126),(R Z5442 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6160,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3591,Z7011,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R Z4877 u76 76),(R (R (R Z7749 u35 35) u92 92) u99 99),(R u1 Z814 1)⟩,⟨Z1818,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1818,Z1818⟩,⟨(R u84 Z2702 84),(R Z6456 u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3861,(R Z7135 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4352,Z7284,(R u84 Z183 84)⟩,⟨Z1103,(R Z5056 u127 127),Z1103,Z1103⟩,⟨Z2041,(R (R Z5776 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u121 Z3058 121),Z6758,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4636,(R (R (R Z7454 u35 35) u80 80) u99 99),(R u65 Z415 65)⟩,⟨Z1339,(R (R Z5370 u56 56) u120 120),Z1339,Z1339⟩,⟨(R u108 Z2282 108),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3443,Z6905,Z3443,Z3443⟩⟩,⟨⟨Z632,(R (R (R Z4796 u56 56) u76 76) u120 120),Z7618,Z632⟩,⟨Z1606,Z5481,Z1606,Z1606⟩,⟨(R u57 Z2521 57),Z6232,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3675,(R (R Z7046 u35 35) u99 99),Z3675,Z3675⟩⟩,⟨⟨Z882,(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R Z7779 u35 35) u99 99),Z882⟩,⟨Z1876,(R (R Z5595 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2769,(R Z6536 u92 92),Z2769,Z2769⟩,⟨(R Z3999 u76 76),(R Z7173 u80 80),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4048 u76 76) u127 127),Z7203,(R u65 Z26 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z4951 u127 127),(R (R Z7832 u35 35) u99 99),(R (R Z940 u20 20) u23 23)⟩,⟨Z1922,(R (R Z5644 u56 56) u120 120),Z1922,Z1922⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6636 u35 35) u99 99),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z291,Z4436,Z7347,Z291⟩,⟨(R u71 Z1165 71),(R (R Z5255 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z5809,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3219 64),(R (R Z6799 u35 35) u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z476,(R Z4706 u127 127),Z7498,Z476⟩,⟨(R Z1391 u92 92),(R (R Z5409 u56 56) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2377 126),Z6032,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,(R Z6940 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z700 u80 80),(R Z4828 u76 76),Z7679,(R Z700 u80 80)⟩,⟨(R u65 Z1704 65),(R Z5513 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z6308 u80 80),Z2596,Z2596⟩,⟨Z3739,(R Z7074 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4112 u56 56) u120 120),(R Z7238 u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),Z4983,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1961,Z5680,Z1961,Z1961⟩,⟨(R u121 Z2955 121),Z6718,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4504 u56 56) u120 120),Z7386,(R u71 Z325 71)⟩,⟨(R u84 Z1219 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5828,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3326,(R Z6845 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z519,(R (R Z4737 u76 76) u93 93),(R Z7529 u92 92),Z519⟩,⟨(R Z1420 u20 20),(R (R (R Z5428 u56 56) u93 93) u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2415,(R Z6112 u80 80),Z2415,Z2415⟩,⟨Z3568,Z6980,Z3568,Z3568⟩⟩,⟨⟨Z770,(R (R (R Z4856 u56 56) u76 76) u120 120),(R (R (R Z7734 u35 35) u92 92) u99 99),Z770⟩,⟨Z1752,(R Z5543 u93 93),Z1752,Z1752⟩,⟨(R Z2663 u99 99),Z6380,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3809,Z7115,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4275,Z7262,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u93 93),Z5029,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1987 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z6743,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4579 u56 56) u120 120),(R Z7435 u80 80),(R u7 Z344 7)⟩,⟨Z1290,(R Z5336 u93 93),Z1290,Z1290⟩,⟨(R u108 Z2219 108),(R Z5856 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3386,Z6871,Z3386,Z3386⟩⟩,⟨⟨(R Z569 u44 44),(R Z4778 u76 76),(R Z7591 u92 92),(R Z569 u44 44)⟩,⟨Z1557,Z5459,Z1557,Z1557⟩,⟨(R u64 Z2462 64),Z6180,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3596,(R (R Z7020 u35 35) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z7754 u92 92),(R u65 Z843 65)⟩,⟨Z1837,(R (R Z5580 u93 93) u127 127),Z1837,Z1837⟩,⟨(R Z2713 u120 120),Z6472,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3875,(R (R Z7145 u35 35) u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R Z7295 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,Z5206,Z1110,Z1110⟩,⟨(R Z2055 u56 56),(R Z5782 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R Z6764 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),Z4652,(R Z7460 u80 80),(R u65 Z424 65)⟩,⟨Z1347,(R (R Z5379 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5960,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3456,Z6912,Z3456,Z3456⟩⟩,⟨⟨(R Z650 u93 93),(R Z4800 u76 76),(R Z7633 u92 92),(R Z650 u93 93)⟩,⟨(R u64 Z1615 64),(R (R Z5491 u56 56) u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,Z7051,Z3691,Z3691⟩⟩,⟨⟨(R u84 Z892 84),Z4922,Z7790,(R u84 Z892 84)⟩,⟨Z1893,(R Z5607 u127 127),Z1893,Z1893⟩,⟨(R u126 Z2806 126),(R Z6546 u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4010 u76 76),(R Z7178 u92 92),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4019 u76 76),Z7185,(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z4929,(R (R Z7801 u35 35) u99 99),(R u84 Z902 84)⟩,⟨Z1900,(R Z5624 u127 127),Z1900,Z1900⟩,⟨(R Z2821 u120 120),(R Z6568 u92 92),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4383 u93 93),(R Z7301 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z5219 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2067,Z5791,Z2067,Z2067⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6780 u80 80),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4664 u56 56) u120 120),(R (R (R Z7469 u35 35) u80 80) u99 99),Z436⟩,⟨Z1363,(R (R Z5387 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2313,Z5980,Z2313,Z2313⟩,⟨Z3472,(R Z6922 u92 92),Z3472,Z3472⟩⟩,⟨⟨Z657,(R Z4808 u76 76),(R Z7646 u92 92),Z657⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z5502 u127 127),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u121 Z2551 121),(R (R Z6266 u35 35) u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3710,(R Z7058 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4069,Z7212,(R u65 Z31 65)⟩,⟨(R u84 Z950 84),Z4960,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,(R (R Z5650 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z6656,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,(R (R Z4460 u56 56) u120 120),(R Z7359 u92 92),Z297⟩,⟨(R u71 Z1174 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6818,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4722 u56 56) u120 120),Z7510,(R Z487 u76 76)⟩,⟨Z1398,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1398,Z1398⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3527,Z6957,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z7692 u92 92),(R u7 Z707 7)⟩,⟨Z1724,(R Z5519 u93 93),Z1724,Z1724⟩,⟨Z2607,(R Z6328 u80 80),Z2607,Z2607⟩,⟨Z3776,Z7084,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4220,(R Z7249 u92 92),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5001 u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1968,(R (R Z5695 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u121 Z2960 121),(R (R Z6724 u35 35) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4520,(R Z7405 u80 80),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1242 57),(R Z5312 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2166 108),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3353,Z6851,Z3353,Z3353⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4746 u76 76),Z7541,(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5434,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2426,Z6128,Z2426,Z2426⟩,⟨Z3575,(R Z6995 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z777,(R (R Z4867 u76 76) u127 127),(R Z7740 u92 92),Z777⟩,⟨Z1758,(R Z5557 u93 93),Z1758,Z1758⟩,⟨Z2669,Z6416,Z2669,Z2669⟩,⟨Z3837,Z7127,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z141,Z4306,Z7267,Z141⟩,⟨Z1079,(R Z5046 u127 127),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R (R Z5750 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3031 57),(R Z6749 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4596,(R (R (R (R Z7446 u35 35) u80 80) u92 92) u99 99),(R u71 Z367 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5344,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2270 108),(R Z5862 u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3422,Z6889,Z3422,Z3422⟩⟩,⟨⟨Z615,(R Z4784 u76 76),Z7599,Z615⟩,⟨(R Z1578 u23 23),(R (R Z5470 u56 56) u120 120),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u108 Z2491 108),(R Z6196 u92 92),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3613,Z7034,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),(R Z4892 u76 76),(R Z7761 u92 92),(R u65 Z853 65)⟩,⟨Z1860,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1860,Z1860⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6496 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z3983 u76 76),(R (R Z7153 u35 35) u99 99),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4026 u76 76),(R Z7194 u80 80),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R (R Z4934 u56 56) u120 120),(R (R Z7820 u35 35) u99 99),(R u84 Z906 84)⟩,⟨Z1908,(R (R Z5635 u56 56) u120 120),Z1908,Z1908⟩,⟨Z2842,Z6592,Z2842,Z2842⟩⟩,⟨⟨Z268,(R Z4400 u93 93),Z7317,Z268⟩,⟨Z1125,(R Z5231 u93 93),Z1125,Z1125⟩,⟨(R Z2077 u120 120),Z5797,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6787 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z456,(R (R Z4683 u56 56) u120 120),(R Z7474 u80 80),Z456⟩,⟨Z1384,(R Z5396 u127 127),Z1384,Z1384⟩,⟨Z2336,(R Z5992 u92 92),Z2336,Z2336⟩,⟨Z3493,Z6926,Z3493,Z3493⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4812 u76 76) u127 127),(R Z7651 u92 92),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5506 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2576,Z6276,Z2576,Z2576⟩,⟨Z3716,Z7062,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,Z4084,Z7224,Z35⟩,⟨(R u84 Z999 84),(R Z4968 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5661,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6680,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4476,(R (R Z7370 u35 35) u99 99),(R u7 Z306 7)⟩,⟨(R (R Z1203 u20 20) u23 23),Z5283,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u121 Z2123 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6828,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z491,(R (R (R Z4727 u56 56) u120 120) u127 127),Z7520,Z491⟩,⟨Z1406,(R Z5421 u93 93),Z1406,Z1406⟩,⟨(R u126 Z2394 126),(R (R Z6076 u35 35) u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,Z6966,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R Z4841 u76 76),Z7697,(R u7 Z716 7)⟩,⟨Z1739,(R Z5532 u93 93),Z1739,Z1739⟩,⟨Z2612,Z6352,Z2612,Z2612⟩,⟨Z3783,(R Z7097 u92 92),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4240,(R Z7254 u92 92),(R u65 Z68 65)⟩,⟨(R Z1044 u23 23),(R (R Z5018 u56 56) u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1973,(R (R Z5699 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u121 Z2964 121),Z6731,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4548,(R (R (R Z7416 u35 35) u80 80) u99 99),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),Z5318,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,(R Z5842 u127 127),Z2180,Z2180⟩,⟨Z3372,Z6861,Z3372,Z3372⟩⟩,⟨⟨Z551,(R (R Z4750 u76 76) u127 127),(R Z7568 u92 92),Z551⟩,⟨(R u126 Z1542 126),Z5439,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2438,Z6148,Z2438,Z2438⟩,⟨Z3585,(R Z7000 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z782,(R Z4874 u76 76),(R Z7745 u92 92),Z782⟩,⟨Z1762,(R (R Z5565 u93 93) u127 127),Z1762,Z1762⟩,⟨(R u84 Z2696 84),Z6440,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3854,(R Z7131 u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4319,(R (R Z7276 u35 35) u99 99),(R Z165 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5053 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R (R Z5758 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z6755,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4620 u127 127),(R (R Z7451 u80 80) u92 92),(R u1 Z389 1)⟩,⟨(R Z1336 u92 92),Z5352,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u108 Z2276 108),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3433,Z6895,Z3433,Z3433⟩⟩,⟨⟨Z623,(R Z4793 u76 76),(R (R Z7612 u35 35) u99 99),Z623⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5478 u56 56) u120 120),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R Z7043 u92 92),Z3661,Z3661⟩⟩,⟨⟨Z864,(R Z4896 u76 76),(R (R Z7769 u35 35) u99 99),Z864⟩,⟨(R u108 Z1864 108),Z5589,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2764,Z6516,Z2764,Z2764⟩,⟨(R Z3988 u76 76),Z7162,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u76 76),(R Z7199 u80 80),(R u65 Z22 65)⟩,⟨Z915,Z4946,(R (R Z7825 u35 35) u99 99),Z915⟩,⟨Z1919,(R (R Z5640 u56 56) u120 120),Z1919,Z1919⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z6604 u35 35) u99 99),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z286,(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R Z7336 u35 35) u99 99),Z286⟩,⟨(R u71 Z1158 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),(R (R Z5804 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3208 126),Z6794,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z462,(R (R Z4699 u56 56) u120 120),(R Z7491 u92 92),Z462⟩,⟨(R Z1388 u92 92),(R (R Z5405 u56 56) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2345,Z6012,Z2345,Z2345⟩,⟨Z3503,(R Z6937 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z695,(R (R Z4824 u76 76) u93 93),(R (R Z7668 u35 35) u99 99),Z695⟩,⟨(R u65 Z1694 65),(R Z5510 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6296 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3733,(R Z7070 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,Z7229,(R u1 Z39 1)⟩,⟨(R u84 Z1006 84),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1954,Z5673,Z1954,Z1954⟩,⟨(R u121 Z2952 121),Z6714,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4488,(R (R Z7381 u35 35) u99 99),(R u71 Z319 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5294,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2131,Z5824,Z2131,Z2131⟩,⟨Z3320,(R (R (R Z6841 u35 35) u92 92) u99 99),Z3320,Z3320⟩⟩,⟨⟨Z514,(R Z4734 u76 76),(R Z7525 u92 92),Z514⟩,⟨(R Z1415 u20 20),(R Z5425 u93 93),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2407,Z6100,Z2407,Z2407⟩,⟨Z3563,Z6974,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4848 u76 76) u127 127),(R (R Z7712 u35 35) u99 99),(R u7 Z723 7)⟩,⟨Z1746,(R Z5540 u93 93),Z1746,Z1746⟩,⟨(R Z2660 u99 99),(R Z6364 u92 92),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3805,(R Z7108 u92 92),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z87,(R Z4252 u127 127),(R (R Z7258 u35 35) u99 99),Z87⟩,⟨Z1062,(R (R Z5026 u56 56) u120 120),Z1062,Z1062⟩,⟨Z1977,(R (R Z5714 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6740,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4568,(R Z7429 u80 80),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5324 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u44 44),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3382,(R (R Z6867 u35 35) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z558,(R Z4775 u76 76),Z7582,Z558⟩,⟨(R Z1547 u93 93),(R (R Z5451 u56 56) u120 120),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6168,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3593,Z7014,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R (R Z7751 u35 35) u92 92) u99 99),(R u1 Z817 1)⟩,⟨Z1830,(R (R Z5576 u93 93) u127 127),Z1830,Z1830⟩,⟨(R u84 Z2707 84),Z6460,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3864,(R Z7136 u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4358 u56 56) u120 120),Z7292,(R u84 Z186 84)⟩,⟨Z1105,Z5197,Z1105,Z1105⟩,⟨Z2052,Z5777,Z2052,Z2052⟩,⟨(R u121 Z3059 121),Z6759,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4640 u56 56) u120 120),(R Z7455 u80 80),(R u65 Z418 65)⟩,⟨(R Z1340 u92 92),Z5371,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u108 Z2285 108),(R Z5871 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3446,Z6906,Z3446,Z3446⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4797 u76 76),Z7620,(R (R Z646 u79 79) u93 93)⟩,⟨Z1611,Z5483,Z1611,Z1611⟩,⟨(R u121 Z2535 121),(R Z6236 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,Z7047,Z3677,Z3677⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R (R Z7780 u35 35) u99 99),(R Z885 u20 20)⟩,⟨Z1879,(R Z5597 u127 127),Z1879,Z1879⟩,⟨Z2770,(R Z6540 u92 92),Z2770,Z2770⟩,⟨(R Z4000 u76 76),Z7174,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,Z7204,(R u65 Z27 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z4952 u93 93),Z7840,(R (R Z942 u20 20) u23 23)⟩,⟨Z1923,(R Z5646 u127 127),Z1923,Z1923⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6642 u35 35) u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z293,Z4452,(R Z7354 u92 92),Z293⟩,⟨(R u71 Z1167 71),(R Z5257 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5810 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3220 64),Z6803,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z483,(R (R Z4711 u56 56) u120 120),(R Z7502 u92 92),Z483⟩,⟨(R Z1392 u92 92),(R (R Z5412 u56 56) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2380 126),Z6036,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,(R Z6943 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z701 u80 80),(R Z4829 u76 76),Z7685,(R Z701 u80 80)⟩,⟨(R Z1706 u99 99),(R Z5515 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2598,(R (R Z6310 u80 80) u92 92),Z2598,Z2598⟩,⟨Z3754,(R (R (R Z7075 u35 35) u80 80) u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,Z7239,(R u1 Z43 1)⟩,⟨(R u84 Z1015 84),Z4987,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1962,(R Z5686 u127 127),Z1962,Z1962⟩,⟨(R u121 Z2956 121),Z6719,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4506,Z7387,(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),(R (R Z5307 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5829 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3331,(R Z6846 u92 92),Z3331,Z3331⟩⟩,⟨⟨Z535,(R Z4738 u76 76),(R Z7530 u92 92),Z535⟩,⟨Z1461,(R Z5429 u93 93),Z1461,Z1461⟩,⟨Z2418,Z6116,Z2418,Z2418⟩,⟨Z3569,(R Z6982 u92 92),Z3569,Z3569⟩⟩,⟨⟨Z771,(R Z4860 u76 76),(R Z7735 u92 92),Z771⟩,⟨Z1754,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1754,Z1754⟩,⟨(R Z2664 u99 99),Z6392,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3823,(R Z7118 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4276,Z7263,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u93 93),(R (R Z5033 u56 56) u120 120),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1992 7),Z5741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6745,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4580 u56 56) u120 120),(R Z7438 u80 80),(R u71 Z361 71)⟩,⟨Z1302,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1302,Z1302⟩,⟨(R u108 Z2222 108),(R (R Z5857 u56 56) u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3388,Z6873,Z3388,Z3388⟩⟩,⟨⟨(R Z572 u44 44),(R Z4779 u76 76),(R Z7594 u92 92),(R Z572 u44 44)⟩,⟨Z1560,Z5460,Z1560,Z1560⟩,⟨Z2463,Z6184,Z2463,Z2463⟩,⟨Z3608,(R (R Z7021 u35 35) u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4888 u76 76) u127 127),(R Z7756 u92 92),(R u65 Z845 65)⟩,⟨(R Z1844 u44 44),(R (R (R Z5581 u56 56) u93 93) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2719,Z6476,Z2719,Z2719⟩,⟨Z3881,Z7146,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4368 u127 127),(R (R Z7297 u80 80) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5208 u93 93),Z1114,Z1114⟩,⟨(R Z2056 u56 56),(R (R Z5783 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u64 Z3076 64),Z6767,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4654,(R (R (R Z7461 u35 35) u80 80) u99 99),(R u65 Z427 65)⟩,⟨Z1349,Z5380,Z1349,Z1349⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5964,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3458,Z6914,Z3458,Z3458⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4801 u76 76),Z7634,(R (R Z651 u79 79) u93 93)⟩,⟨Z1623,(R (R Z5496 u56 56) u120 120),Z1623,Z1623⟩,⟨(R u121 Z2544 121),Z6252,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3694,Z7052,Z3694,Z3694⟩⟩,⟨⟨(R u84 Z894 84),(R Z4923 u93 93),Z7796,(R u84 Z894 84)⟩,⟨Z1894,(R (R Z5614 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u126 Z2807 126),(R Z6548 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4011 u76 76),Z7179,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4020 u76 76),Z7187,(R u1 Z15 1)⟩,⟨(R u84 Z903 84),Z4930,Z7806,(R u84 Z903 84)⟩,⟨Z1902,Z5625,Z1902,Z1902⟩,⟨Z2836,(R (R Z6576 u35 35) u99 99),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4392 u93 93),(R Z7310 u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z5221 u127 127),Z1121,Z1121⟩,⟨Z2069,(R (R Z5793 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6783 u80 80) u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z440,Z4668,(R (R (R Z7471 u35 35) u80 80) u99 99),Z440⟩,⟨Z1364,(R Z5389 u127 127),Z1364,Z1364⟩,⟨(R (R Z2316 u46 46) u61 61),Z5984,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3473,Z6923,Z3473,Z3473⟩⟩,⟨⟨Z663,(R Z4809 u76 76),(R Z7647 u92 92),Z663⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5503 u56 56) u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2556,(R (R Z6268 u35 35) u99 99),Z2556,Z2556⟩,⟨Z3712,Z7059,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4076,(R Z7217 u92 92),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R (R Z4963 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z6664,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,Z4464,(R Z7360 u92 92),Z298⟩,⟨(R u71 Z1175 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z5816 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6820,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4723 u56 56) u120 120),(R Z7512 u92 92),(R Z488 u76 76)⟩,⟨Z1400,(R Z5418 u93 93),Z1400,Z1400⟩,⟨(R u126 Z2390 126),Z6056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,(R Z6961 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4837 u76 76) u127 127),(R Z7694 u92 92),(R u7 Z710 7)⟩,⟨Z1726,(R (R Z5520 u93 93) u127 127),Z1726,Z1726⟩,⟨Z2608,(R Z6332 u80 80),Z2608,Z2608⟩,⟨Z3778,(R Z7085 u92 92),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4224,(R (R (R Z7250 u35 35) u92 92) u99 99),(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5009 u56 56) u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1969,Z5696,Z1969,Z1969⟩,⟨(R u121 Z2961 121),Z6725,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,Z4528,(R Z7408 u80 80),Z334⟩,⟨(R u57 Z1248 57),Z5314,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,(R Z5837 u127 127),Z2171,Z2171⟩,⟨Z3355,(R (R Z6856 u35 35) u99 99),Z3355,Z3355⟩⟩,⟨⟨Z547,(R Z4747 u76 76),(R (R Z7546 u35 35) u99 99),Z547⟩,⟨(R (R Z1472 u30 30) u61 61),Z5435,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,(R Z6132 u92 92),Z2428,Z2428⟩,⟨Z3581,(R Z6996 u92 92),Z3581,Z3581⟩⟩,⟨⟨Z779,(R Z4868 u76 76),(R (R (R Z7741 u35 35) u92 92) u99 99),Z779⟩,⟨Z1759,(R (R Z5558 u93 93) u127 127),Z1759,Z1759⟩,⟨Z2674,(R (R Z6424 u35 35) u99 99),Z2674,Z2674⟩,⟨Z3839,(R Z7128 u92 92),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z156,Z4308,(R (R Z7272 u35 35) u99 99),Z156⟩,⟨Z1082,(R (R Z5048 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z6751,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4610 u56 56) u120 120),(R (R Z7447 u80 80) u92 92),(R u71 Z370 71)⟩,⟨Z1319,Z5348,Z1319,Z1319⟩,⟨(R u108 Z2271 108),(R (R Z5863 u56 56) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3425,(R Z6891 u92 92),Z3425,Z3425⟩⟩,⟨⟨Z618,(R (R Z4785 u76 76) u93 93),Z7602,Z618⟩,⟨Z1584,Z5471,Z1584,Z1584⟩,⟨(R (R Z2504 u80 80) u128 128),Z6200,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3620,Z7037,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4893 u76 76) u127 127),(R Z7766 u92 92),(R u65 Z854 65)⟩,⟨(R u108 Z1861 108),(R (R Z5586 u93 93) u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2746,Z6500,Z2746,Z2746⟩,⟨(R Z3984 u76 76),(R (R Z7155 u35 35) u99 99),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R (R Z7195 u35 35) u80 80) u99 99),(R u65 Z19 65)⟩,⟨Z908,(R Z4936 u127 127),(R (R Z7821 u35 35) u99 99),Z908⟩,⟨Z1909,Z5636,Z1909,Z1909⟩,⟨(R (R Z2848 u23 23) u56 56),Z6596,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩⟩,⟨⟨Z269,(R Z4404 u93 93),(R (R Z7325 u35 35) u99 99),Z269⟩,⟨Z1126,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1126,Z1126⟩,⟨Z2078,(R (R Z5799 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u126 Z3199 126),(R Z6788 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z459,(R (R Z4684 u56 56) u120 120),(R Z7476 u80 80),Z459⟩,⟨Z1385,(R (R Z5400 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨Z3498,(R Z6932 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z683,(R (R Z4813 u76 76) u93 93),Z7652,Z683⟩,⟨(R u1 Z1666 1),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6284,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3718,Z7065,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4088,Z7225,(R u1 Z36 1)⟩,⟨(R u84 Z1000 84),(R Z4969 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1951,(R (R Z5669 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u121 Z2949 121),Z6688,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4480,Z7375,(R u7 Z315 7)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),(R Z5284 u127 127),(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R u121 Z2125 121),Z5821,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,(R (R Z6832 u35 35) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z7522 u92 92),(R Z492 u76 76)⟩,⟨Z1407,(R Z5422 u93 93),Z1407,Z1407⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨Z3547,Z6968,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R Z4843 u76 76),(R (R Z7698 u35 35) u99 99),(R u7 Z719 7)⟩,⟨Z1741,(R Z5534 u93 93),Z1741,Z1741⟩,⟨Z2613,Z6356,Z2613,Z2613⟩,⟨Z3784,Z7099,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4243 u56 56) u120 120),(R Z7255 u92 92),(R u65 Z69 65)⟩,⟨(R Z1046 u23 23),Z5019,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1974,(R (R Z5702 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6733 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4556,(R Z7417 u80 80),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),Z5319,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,(R (R Z5844 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3373,(R (R Z6863 u35 35) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z552,(R Z4768 u76 76),(R (R Z7571 u35 35) u99 99),Z552⟩,⟨(R u126 Z1544 126),(R (R Z5440 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2449 u79 79),Z6150,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3586,Z7001,Z3586,Z3586⟩⟩,⟨⟨Z783,(R (R Z4875 u76 76) u127 127),(R Z7747 u92 92),Z783⟩,⟨Z1763,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1763,Z1763⟩,⟨Z2700,Z6448,Z2700,Z2700⟩,⟨Z3858,(R Z7132 u92 92),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4320,(R (R Z7277 u35 35) u99 99),(R Z166 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5054 u56 56) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2024 u99 99),(R (R Z5765 u56 56) u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3047 121),Z6756,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4624,(R (R Z7452 u80 80) u92 92),(R u1 Z392 1)⟩,⟨(R Z1337 u92 92),Z5353,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2279 108),(R Z5868 u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3437,Z6901,Z3437,Z3437⟩⟩,⟨⟨Z624,(R Z4794 u76 76),(R (R Z7613 u35 35) u99 99),Z624⟩,⟨(R (R Z1604 u79 79) u127 127),Z5479,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2515 57),Z6216,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3663,Z7044,Z3663,Z3663⟩⟩,⟨⟨Z873,(R (R (R Z4898 u56 56) u76 76) u120 120),(R (R Z7776 u35 35) u99 99),Z873⟩,⟨(R Z1867 u99 99),Z5590,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2766,Z6524,Z2766,Z2766⟩,⟨(R Z3991 u76 76),Z7164,(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u76 76),(R Z7200 u80 80),(R u65 Z23 65)⟩,⟨Z917,(R (R Z4949 u56 56) u120 120),(R (R Z7830 u35 35) u99 99),Z917⟩,⟨Z1920,(R Z5642 u127 127),Z1920,Z1920⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z6632 u35 35) u99 99),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z287,(R Z4416 u93 93),Z7337,Z287⟩,⟨(R u71 Z1161 71),(R Z5246 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),(R Z5806 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3209 126),Z6795,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z472,(R (R Z4700 u56 56) u120 120),Z7492,Z472⟩,⟨(R Z1389 u92 92),(R Z5407 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2346,Z6020,Z2346,Z2346⟩,⟨Z3505,(R Z6938 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z696,(R (R (R Z4825 u76 76) u93 93) u127 127),(R (R Z7672 u35 35) u99 99),Z696⟩,⟨(R u65 Z1695 65),(R Z5511 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,(R Z6300 u80 80),Z2589,Z2589⟩,⟨Z3735,(R (R Z7072 u80 80) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,Z7232,(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1957,(R (R Z5677 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z6715,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4502 u56 56) u120 120),Z7383,(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),(R (R Z5295 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2136,(R (R Z5825 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3322,(R Z6842 u92 92),Z3322,Z3322⟩⟩,⟨⟨Z515,(R Z4735 u76 76),(R Z7526 u92 92),Z515⟩,⟨(R Z1418 u20 20),(R Z5426 u93 93),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2412,Z6104,Z2412,Z2412⟩,⟨Z3564,Z6976,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),(R Z4849 u76 76),Z7724,(R u7 Z725 7)⟩,⟨Z1749,(R (R Z5541 u93 93) u127 127),Z1749,Z1749⟩,⟨Z2661,Z6368,Z2661,Z2661⟩,⟨Z3806,Z7110,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,Z4256,Z7259,Z88⟩,⟨(R Z1070 u93 93),Z5027,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1981 7),Z5715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R (R Z6741 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4576,(R Z7433 u80 80),(R u7 Z342 7)⟩,⟨(R Z1282 u93 93),(R Z5326 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5852 u127 127),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3384,(R (R Z6868 u35 35) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z560,(R Z4776 u76 76),Z7585,Z560⟩,⟨Z1553,(R Z5453 u127 127),Z1553,Z1553⟩,⟨(R (R Z2453 u79 79) u127 127),Z6172,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3594,(R (R Z7016 u35 35) u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),(R Z4881 u76 76),(R (R (R Z7752 u35 35) u92 92) u99 99),(R u1 Z823 1)⟩,⟨Z1831,(R Z5577 u93 93),Z1831,Z1831⟩,⟨(R u84 Z2708 84),(R (R Z6468 u35 35) u99 99),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3866,Z7139,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4360 u56 56) u120 120),(R Z7293 u80 80),(R Z189 u76 76)⟩,⟨Z1107,Z5198,Z1107,Z1107⟩,⟨(R Z2053 u56 56),(R Z5778 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3060 121),Z6761,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4644,(R Z7456 u80 80),(R u65 Z421 65)⟩,⟨Z1341,(R Z5372 u127 127),Z1341,Z1341⟩,⟨(R u108 (R Z2290 u76 76) 108),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3447,Z6909,Z3447,Z3447⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4798 u76 76) u127 127),Z7624,(R Z647 u79 79)⟩,⟨Z1612,(R (R Z5485 u56 56) u120 120),Z1612,Z1612⟩,⟨(R u121 Z2538 121),Z6240,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3689,Z7048,Z3689,Z3689⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4903 u76 76) u127 127),(R (R Z7781 u35 35) u99 99),(R Z887 u20 20)⟩,⟨Z1885,Z5598,Z1885,Z1885⟩,⟨Z2771,(R (R (R Z6542 u35 35) u92 92) u99 99),Z2771,Z2771⟩,⟨(R Z4004 u76 76),Z7176,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R Z7205 u92 92),(R u65 Z28 65)⟩,⟨(R Z943 u23 23),Z4953,Z7841,(R Z943 u23 23)⟩,⟨Z1924,(R (R Z5647 u56 56) u120 120),Z1924,Z1924⟩,⟨(R Z2877 u127 127),(R (R Z6644 u35 35) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z294,Z4455,(R (R (R Z7355 u35 35) u92 92) u99 99),Z294⟩,⟨(R u71 Z1169 71),Z5258,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R (R Z5811 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3221 64),(R Z6808 u92 92),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z484,(R (R Z4712 u56 56) u120 120),Z7503,Z484⟩,⟨Z1393,Z5413,Z1393,Z1393⟩,⟨(R u126 Z2382 126),Z6040,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,(R Z6949 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R Z702 u80 80),(R Z4832 u76 76),(R Z7688 u92 92),(R Z702 u80 80)⟩,⟨Z1712,(R Z5516 u93 93),Z1712,Z1712⟩,⟨Z2599,(R (R Z6312 u80 80) u92 92),Z2599,Z2599⟩,⟨Z3756,(R Z7076 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4120 u127 127),Z7242,(R u1 Z45 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4988 u56 56) u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1963,(R (R Z5690 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z6720,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4510 u127 127),Z7389,(R u71 Z328 71)⟩,⟨(R Z1232 u120 120),(R Z5309 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5831 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3337,(R Z6847 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4741 u76 76),Z7531,(R (R Z540 u76 76) u79 79)⟩,⟨Z1464,Z5431,Z1464,Z1464⟩,⟨Z2420,Z6120,Z2420,Z2420⟩,⟨Z3570,Z6990,Z3570,Z3570⟩⟩,⟨⟨Z774,(R Z4862 u76 76),(R Z7736 u92 92),Z774⟩,⟨Z1755,(R Z5549 u93 93),Z1755,Z1755⟩,⟨(R Z2665 u99 99),Z6404,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3825,Z7120,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4278,Z7264,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u93 93),(R Z5035 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1993 7),(R Z5742 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6746,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4584,(R Z7443 u80 80),(R u71 Z363 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5340,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2225 108),(R Z5859 u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3412,Z6875,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4780 u76 76),(R Z7595 u92 92),Z599⟩,⟨Z1566,(R (R Z5461 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u64 Z2464 64),Z6188,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3609,Z7022,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),(R Z4889 u76 76),(R Z7757 u92 92),(R u65 Z847 65)⟩,⟨Z1857,(R Z5582 u93 93),Z1857,Z1857⟩,⟨Z2735,Z6484,Z2735,Z2735⟩,⟨(R Z3974 u76 76),Z7147,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4369 u93 93),(R Z7298 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,Z5209,Z1115,Z1115⟩,⟨Z2057,(R (R Z5786 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u64 Z3089 64),(R Z6769 u92 92),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4660,(R Z7463 u80 80),(R u65 Z428 65)⟩,⟨Z1350,(R Z5381 u127 127),Z1350,Z1350⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5968,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3469,Z6918,Z3469,Z3469⟩⟩,⟨⟨Z652,(R Z4803 u76 76),Z7637,Z652⟩,⟨(R u64 Z1626 64),(R Z5498 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2547 121),(R Z6256 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7054,Z3696,Z3696⟩⟩,⟨⟨Z897,Z4926,(R (R Z7797 u35 35) u99 99),Z897⟩,⟨Z1895,(R Z5616 u127 127),Z1895,Z1895⟩,⟨(R u126 Z2815 126),(R Z6552 u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4012 u76 76),(R (R Z7181 u35 35) u99 99),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33566 ok33566)
