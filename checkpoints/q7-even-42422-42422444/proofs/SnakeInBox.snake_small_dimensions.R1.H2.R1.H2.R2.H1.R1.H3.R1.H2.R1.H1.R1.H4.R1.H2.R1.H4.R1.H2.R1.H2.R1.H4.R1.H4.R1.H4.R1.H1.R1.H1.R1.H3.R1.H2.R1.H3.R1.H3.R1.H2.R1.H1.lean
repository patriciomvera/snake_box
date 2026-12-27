import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s33783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 15503646887) (lf 1144034160575987756) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 8265105227498765598796) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 107761266884616) (lf 974931) (lf 974931))) (node (node (lf 385041) (lf 1026932871938015243) (lf 385041) (lf 385041)) (node (lf 3691405347) (lf 8265105214304626065460) (lf 3691405347) (lf 3691405347)) (node (lf 123709085556937) (lf 1144037459111002208) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007229) (lf 10738270240) (lf 2007229) (lf 2007229))) (node (node (lf 14429659287) (lf 9150422813661565763608) (lf 14429659287) (lf 14429659287)) (node (lf 34638576115755) (lf 9371909859828724056118) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810651) (lf 16845553686) (lf 1810651) (lf 1810651)) (node (lf 3293463) (lf 15972810856) (lf 3293463) (lf 3293463))) (node (node (lf 1826977) (lf 1026920777309929516) (lf 1826977) (lf 1826977)) (node (lf 5570617411) (lf 1035930175990972474) (lf 5570617411) (lf 5570617411)) (node (lf 125909316706469) (lf 138001058758704) (lf 125909316706469) (lf 125909316706469)) (lf 3293511))) (node (node (node (lf 1597603) (lf 102258474057739) (lf 1597603) (lf 1597603)) (node (lf 101166882275464) (lf 6863008549512073887796) (lf 101166882275464) (lf 101166882275464)) (node (lf 114362699792520) (lf 9371927890719907987540) (lf 114362699792520) (lf 114362699792520)) (node (lf 2056371) (lf 101164465848332) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 123152416636939) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1026919678201331764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 1130494775062216712) (lf 14295916691) (lf 14295916691)) (node (lf 2105593) (lf 11140923430) (lf 2105593) (lf 2105593))) (node (node (lf 84122774184073) (lf 7896161310237346398232) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 7379562422871689527354) (lf 12953559221) (lf 12953559221)) (node (lf 12913153249393756520526) (lf 137999044902938) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3260709)) (node (node (lf 1319065) (lf 900825483422728236) (lf 1319065) (lf 1319065)) (node (lf 97926681079912863791333380) (lf 918839884214009920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 16845832296) (lf 131407143526567) (lf 131407143526567)) (lf 3539285))) (node (node (node (lf 10000375941) (lf 837768490630152203) (lf 10000375941) (lf 10000375941)) (node (lf 12483649698) (lf 837768493851426868) (lf 12483649698) (lf 12483649698)) (node (lf 14631395522) (lf 9371927891819419615318) (lf 14631395522) (lf 14631395522)) (node (lf 8523800631) (lf 87970996813846) (lf 8523800631) (lf 8523800631))) (node (node (lf 29138736029701) (lf 864774695634173976) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107957911) (lf 837769593363054646) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653250196) (lf 1130493675819008012) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326211) (lf 12752191550) (lf 3326211) (lf 3326211))) (node (node (lf 1270064574753816586) (lf 8486511163792654336024) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11732696719620923899950) (lf 900822187169611834) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 193520556818464) (lf 1130496975964553252) (lf 193520556818464) (lf 193520556818464)) (lf 3375413)) (node (node (lf 15235063971) (lf 109958276907052) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 9371927879724791709760) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960523) (lf 138001997692998) (lf 7449960523) (lf 7449960523)) (lf 3490145))) (node (node (node (lf 10268778629) (lf 954865381221548043) (lf 10268778629) (lf 10268778629)) (node (lf 7449468971) (lf 8412616116499787612212) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 9150593986731289870426) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 909828290133966874) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117110136316053) (lf 810731502924365848) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107974297) (lf 9371846809433940754486) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909905947) (lf 1130496974890811412) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 936853183077679166) (lf 3260685) (lf 3260685))) (node (node (lf 12684845197) (lf 963869282075574316) (lf 12684845197) (lf 12684845197)) (node (lf 175926223028256) (lf 963872581952913466) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 1130517866820010022) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 125906229436579) (lf 1035944469373550636) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 954873079279550536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324271) (lf 138004682096744) (lf 69826438324271) (lf 69826438324271)) (lf 3482023)))) (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 12416508069) (lf 1117015860944044076) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 1008918473831350348) (lf 57729796874249) (lf 57729796874249)) (node (lf 1666396739890462770) (lf 82472767504396) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 1026937269984591879) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 9150548929844295155764) (lf 12550840499) (lf 12550840499)) (node (lf 123159329734856) (lf 1117018059967381604) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438225983) (lf 101166076461092) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118209782145171) (lf 7822284261949826400280) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 8412724203990356328502) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832804045) (lf 1130491477735243802) (lf 14832804045) (lf 14832804045)) (lf 3195163)) (node (node (lf 1564823) (lf 1144014369366392876) (lf 1564823) (lf 1564823)) (node (lf 15235326147) (lf 1144016568390074426) (lf 15235326147) (lf 15235326147)) (node (lf 134155788124324) (lf 1130514568956166192) (lf 134155788124324) (lf 134155788124324)) (lf 3195211))) (node (node (node (lf 1409359877) (lf 117653515894795) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 8043600170231632674868) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979623499) (lf 8486529211176512684116) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 122055186694156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570256915) (lf 125351439925255) (lf 5570256915) (lf 5570256915)) (node (lf 9002839869819446395028) (lf 1116991671688314932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 1130507969201946632) (lf 14698569923) (lf 14698569923)) (node (lf 2105537) (lf 12349423658) (lf 2105537) (lf 2105537))) (node (node (lf 101715094462601) (lf 954846691000483864) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244535) (lf 8043645209526441345082) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 1130496975696117792) (lf 15101321435) (lf 15101321435)) (lf 3260711)) (node (node (lf 15101075617) (lf 981890277923356716) (lf 15101075617) (lf 15101075617)) (node (lf 125907571876035) (lf 8486457142587358347328) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846534) (lf 1130514569895690302) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 1026919677798285323) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 7822284277342989189172) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448837) (lf 9150593984532266614870) (lf 5436448837) (lf 5436448837)) (node (lf 17114800375) (lf 104463671476246) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182981044251920580612) (lf 963853888912719896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669479) (lf 7527136373262611120182) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672326) (lf 1130507969470382092) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3514795) (lf 108864000032838) (lf 3514795) (lf 3514795))) (node (node (lf 1532059) (lf 9371972893730832941080) (lf 1532059) (lf 1532059)) (node (lf 140200686117051) (lf 918836585679126586) (lf 140200686117051) (lf 140200686117051)) (node (lf 1013431976714698912) (lf 1130511269615927332) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506485)) (node (node (lf 12013887651) (lf 963882476215304236) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 9371954901322555981888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181262891) (lf 1130525565817438282) (lf 7181262891) (lf 7181262891)) (lf 3457383))) (node (node (node (lf 106507) (lf 102261695397899) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 8265060178308352278580) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 9371972930014716657754) (lf 6375989319) (lf 6375989319)) (node (lf 140754200477940) (lf 122056126218266) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7822230218758660702340) (lf 7084369463003828371480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 918834386655871030) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224209946) (lf 1130488178931875862) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 114362363281476) (lf 3244303) (lf 3244303))) (node (node (lf 12684894349) (lf 1035926877187244076) (lf 12684894349) (lf 12684894349)) (node (lf 106115288670369) (lf 8412697184591615311930) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 1130534359494672422) (lf 15504007331) (lf 15504007331)) (lf 3375425)) (node (node (lf 125906229436549) (lf 981902372551442476) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044291) (lf 9371909869724328706120) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503584176538181550126) (lf 828744803935240200) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 954846689523597323) (lf 548883) (lf 548883)) (node (lf 12416508041) (lf 1117018059967332396) (lf 12416508041) (lf 12416508041)) (node (lf 12101532530700077023240) (lf 1117004865827848268) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2007251) (lf 90169349013516) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 1026938369496236043) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 8486484157588052852788) (lf 12282388643) (lf 12282388643)) (node (lf 5704933443) (lf 9372063008604333998182) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884026638398) (lf 93469628776486) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143619768341) (lf 9150449835259330035736) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150620029098) (lf 8486529194683838267446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 1130500273828397082) (lf 53332690034775) (lf 53332690034775)) (lf 3326235)) (node (node (lf 1318945) (lf 954865381221548076) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 8043681241621995257920) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 1130534360165761072) (lf 61029942616103) (lf 61029942616103)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 125351036813323) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 819754095341912116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 1035944469642133588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007221) (lf 828750302298767380) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 1144039658134208523) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 7379535399074901999670) (lf 30239992635415) (lf 30239992635415)) (node (lf 186922681647172) (lf 1130517864806744072) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195139) (lf 909820590197129258) (lf 3195139) (lf 3195139))) (node (node (lf 720660063086346376) (lf 8412679151501408124952) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956087) (lf 864793390150582330) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612375) (lf 1130511269347491872) (lf 140202699612375) (lf 140202699612375)) (lf 3244331)) (node (node (lf 1335331) (lf 1116998268757737516) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 8412679173491640680512) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 138001460822078) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490139))) (node (node (node (lf 319495) (lf 837769590141796363) (lf 319495) (lf 319495)) (node (lf 3288702989) (lf 8412580087702768582708) (lf 3288702989) (lf 3288702989)) (node (lf 114912724033677) (lf 9371972927815693402198) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783975) (lf 6272613645666841002010) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925139) (lf 1116976278525018136) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 1130517865075179532) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 14899675230) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 1143997876692402200) (lf 14698373275) (lf 14698373275)) (node (lf 12819325111) (lf 8412670162993851039802) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214430625952) (lf 1130534359360454692) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3424567)) (node (node (lf 29140078338083) (lf 1035940071326973996) (lf 29140078338083) (lf 29140078338083)) (node (lf 56629748359235) (lf 1035933474525855808) (lf 56629748359235) (lf 56629748359235)) (node (lf 876621) (lf 138002668781648) (lf 876621) (lf 876621)) (lf 3342697))) (node (node (node (lf 1155085) (lf 963875879145439243) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879504) (lf 9371864822732938641460) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750412361) (lf 9372063002007264231514) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089211) (lf 7010528447911373914144) (lf 2089211) (lf 2089211))) (node (node (lf 10256632912558071889926) (lf 9371765728147973521432) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416622745) (lf 8412670160794827784246) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 1130496975025029142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490065) (lf 13288407110) (lf 3490065) (lf 3490065))) (node (node (lf 990879889287708812) (lf 837769590141796396) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9445602264933595480224) (lf 8412724206189379584058) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139264549) (lf 1130511270018580522) (lf 57731139264549) (lf 57731139264549)) (lf 3522881)) (node (node (lf 56628540203047) (lf 117654858416172) (lf 56628540203047) (lf 56628540203047)) (node (lf 126458200129735) (lf 9150593976835685220424) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040730801) (lf 87970057289736) (lf 16040730801) (lf 16040730801)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 1143997876691730443) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 1144040757645852716) (lf 12416589961) (lf 12416589961)) (node (lf 114912455598217) (lf 8412679184486756958292) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023635) (lf 765688909446594572) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 1117012562409111563) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 8486511179185817124916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586627) (lf 1130485978969063432) (lf 6107586627) (lf 6107586627)) (node (lf 17249067257) (lf 1071957877524906022) (lf 17249067257) (lf 17249067257))) (node (node (lf 1261025489527685140) (lf 900803495471939608) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9224227823600260169882) (lf 9371981917422762115126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701903) (lf 1130512368456482842) (lf 69825498701903) (lf 69825498701903)) (lf 3277089)) (node (node (lf 53330676293649) (lf 1035930175722176556) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505183301) (lf 900825485704495168) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 138002669437008) (lf 61029808136231) (lf 61029808136231)) (lf 3375445))) (node (node (node (lf 9463472261) (lf 7113900043) (lf 9463472261) (lf 9463472261)) (node (lf 12483649698) (lf 7527109350565335220276) (lf 12483649698) (lf 12483649698)) (node (lf 119860459299010) (lf 9372062998708729348180) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147479) (lf 111060607123476) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 1144050653250650123) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8043618185729653817398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098999269653364932) (lf 1130534357481406472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260675) (lf 101166881767472) (lf 3260675) (lf 3260675))) (node (node (lf 828750302635262088) (lf 8412697165899917639704) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 69823216705583) (lf 7896107285733515526202) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621479638) (lf 16845635616) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211569)) (node (node (lf 3422871587) (lf 963880277192015916) (lf 3422871587) (lf 3422871587)) (node (lf 117111478853765) (lf 8265123235300205346880) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755017) (lf 1130534361507938372) (lf 66527500755017) (lf 66527500755017)) (lf 3342687))) (node (node (node (lf 79791760533807327459983364) (lf 1026920777309929483) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 7527172400960118521908) (lf 4228259887) (lf 4228259887)) (node (lf 990906280989720716) (lf 1144031961552863318) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781943) (lf 7453250302382673575962) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147957909) (lf 8043591147639215128600) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 9150449851752004452406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1130485979774369812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 107764890763326) (lf 3326217) (lf 3326217))) (node (node (lf 14832378011) (lf 864790088797028396) (lf 14832378011) (lf 14832378011)) (node (lf 1144019871287689398) (lf 8043744288718243676218) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6778806307) (lf 1130507971215212582) (lf 6778806307) (lf 6778806307)) (lf 3391803)) (node (node (lf 55528894275589) (lf 963886874261880876) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 1144019866924957760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 630829) (lf 2056296) (lf 630829) (lf 630829)) (lf 3244399))) (node (node (node (lf 13758472325) (lf 1026926274868150283) (lf 13758472325) (lf 13758472325)) (node (lf 1466419) (lf 8486457135990288580660) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1035951066711900256) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056413) (lf 12349341728) (lf 2056413) (lf 2056413))) (node (node (lf 10268893331) (lf 7896044216647034552344) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 8265105215404137693238) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956382669815962) (lf 1130511268676403222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 122059347443786) (lf 3162391) (lf 3162391))) (node (node (lf 990895282853150860) (lf 954863182198259756) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4765294659) (lf 9371954898024021098554) (lf 4765294659) (lf 4765294659)) (node (lf 7047258149) (lf 16845717546) (lf 7047258149) (lf 7047258149)) (lf 3162439)) (node (node (lf 10847144912193109417990) (lf 1026940568519524396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 1117002666804592712) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973613744) (lf 936849886690279432) (lf 15973613744) (lf 15973613744)) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 1026943867054456876) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874309) (lf 963882477557563468) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 108860778528776) (lf 974899) (lf 974899))) (node (node (lf 647179) (lf 963886874261880843) (lf 647179) (lf 647179)) (node (lf 3959840803) (lf 8412679166894570913844) (lf 3959840803) (lf 3959840803)) (node (lf 14027432137) (lf 9372063005305799114848) (lf 14027432137) (lf 14027432137)) (node (lf 1810621) (lf 93469494558756) (lf 1810621) (lf 1810621))) (node (node (lf 118209782161559) (lf 9371783742546483036184) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576050203) (lf 8265123229802647207990) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 1130525562327777302) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 1071978764487688286) (lf 3326231) (lf 3326231))) (node (node (lf 1269911) (lf 1035927976698888236) (lf 1269911) (lf 1269911)) (node (lf 13356277955) (lf 9150620990736868098106) (lf 13356277955) (lf 13356277955)) (node (lf 134155788370116) (lf 1130507971886301232) (lf 134155788370116) (lf 134155788370116)) (lf 3342663))) (node (node (node (lf 106663500726404) (lf 112155286667271) (lf 106663500726404) (lf 106663500726404)) (node (lf 101166882259080) (lf 7084369478396991160372) (lf 101166882259080) (lf 101166882259080)) (node (lf 114362699776136) (lf 8412724220483030745172) (lf 114362699776136) (lf 114362699776136)) (node (lf 1859795) (lf 7453340366678639755276) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 1117015860944044043) (lf 5570207763) (lf 5570207763)) (node (lf 169328347742228) (lf 9371972909123995729972) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698602707) (lf 1130496974085505032) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 999890383721447462) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094462613) (lf 8265096191712208519192) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581245) (lf 7527136375461634375738) (lf 1581245) (lf 1581245)) (node (lf 12913288357932669026382) (lf 1130534358689366042) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3162407)) (node (node (lf 1581217) (lf 918839882200645676) (lf 1581217) (lf 1581217)) (node (lf 97926681115943859833552900) (lf 9371864829330008408128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805726941383) (lf 138004682702958) (lf 135805726941383) (lf 135805726941383)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 864790088797028363) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 9371783757939645825076) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 8412724221582542372950) (lf 1679437) (lf 1679437)) (node (lf 7986798679) (lf 90170020102166) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801155093) (lf 900803493190008856) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 9150422830154240180278) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 104465953521726) (lf 3350935) (lf 3350935))) (node (node (lf 1270064576834265098) (lf 9371954879332323426328) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 11732696719070832541742) (lf 9371846811632964010042) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1585320401457250336) (lf 1130500274499485732) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391797)) (node (node (lf 11476983971) (lf 1117002666804314156) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 8412724209487914467392) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960491) (lf 1130534361642156102) (lf 7449960491) (lf 7449960491)) (lf 3514795))) (node (node (node (lf 13490004101) (lf 963872580610506763) (lf 13490004101) (lf 13490004101)) (node (lf 4228243495) (lf 900818888634728500) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 9371954915616207143002) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 12349292570) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12147925125) (lf 9150395792063801491480) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297269) (lf 7896125297933001785398) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232909840411) (lf 1130500273425743892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 122058542137406) (lf 3293453) (lf 3293453))) (node (node (lf 14832328845) (lf 981883680853491756) (lf 14832328845) (lf 14832328845)) (node (lf 1441187619047604256) (lf 9150548933142830039098) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 16845684774) (lf 15369789635) (lf 15369789635)) (lf 3277119)) (node (node (lf 12148056197) (lf 116555346772012) (lf 12148056197) (lf 12148056197)) (node (lf 118210990497987) (lf 9371900862525073948744) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826438291535) (lf 76974940848136) (lf 69826438291535) (lf 69826438291535)) (lf 3359091)))) (node (node (node (node (lf 286727) (lf 3539327) (lf 286727) (lf 286727)) (node (lf 11208532105) (lf 1144037459110920236) (lf 11208532105) (lf 11208532105)) (node (lf 12101532530700077023300) (lf 1026932872340865100) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2023669) (lf 6272586616372495335436) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1026937269984591883) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 9371909858729212428340) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1144039658134257764) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 104464611000356) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14429905047) (lf 8412580072309605793816) (lf 14429905047) (lf 14429905047)) (node (lf 1414164371814563866) (lf 8486511180285328752694) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1810645) (lf 1130493676758532122) (lf 1810645) (lf 1810645)) (lf 3244315)) (node (node (lf 1826967) (lf 864793387331960876) (lf 1826967) (lf 1826967)) (node (lf 13624729795) (lf 9372062984415078187066) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 16845766704) (lf 1892455) (lf 1892455)) (lf 3260747))) (node (node (node (lf 2483101701) (lf 119852807585799) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 8264961099116549947444) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 1026937270387376212) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 9396092940) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 125351439925259) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1144013269855191092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 1130511267736879112) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 999900283755282474) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094446217) (lf 9371900836136794882072) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244527) (lf 8265006138411358617658) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862871) (lf 1130500274231050272) (lf 140202833862871) (lf 140202833862871)) (lf 3309863)) (node (node (lf 12953329817) (lf 1026926274868150316) (lf 12953329817) (lf 12953329817)) (node (lf 117111747289283) (lf 954868681233039424) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 1130517868430622782) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 98963160465415) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 7896071253637961613364) (lf 3020251173) (lf 3020251173)) (node (lf 114912724082885) (lf 9371954913417183887446) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130791) (lf 108861718052886) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876947) (lf 1026904284635430936) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 7822284278442500816950) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248672278) (lf 1130511268005314572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 1071965575314260038) (lf 3547567) (lf 3547567))) (node (node (lf 1794203) (lf 1035911484293300248) (lf 1794203) (lf 1794203)) (node (lf 12953575607) (lf 9371864826031473524794) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564941984) (lf 1130512369127571492) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522869)) (node (node (lf 15235113123) (lf 981896874993221676) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 8486529200181396406336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 138002266128458) (lf 61030076604459) (lf 61030076604459)) (lf 3178857))) (node (node (node (lf 221195) (lf 1116994970222805003) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 8412634130898297126964) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731143) (lf 9371981937213971415130) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284664) (lf 10335617050) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 8412535036313332006936) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9371864823832450269238) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 1130491477466808342) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 13154189380) (lf 3260687) (lf 3260687))) (node (node (lf 14832377997) (lf 98963160465452) (lf 14832377997) (lf 14832377997)) (node (lf 7121298999747529801888) (lf 8486484160886587736122) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1035953273856082082) (lf 1130500274902138922) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408193)) (node (node (lf 1026919682161262724) (lf 1008923970718318636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117661167575234) (lf 8412697192288196706376) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114718439) (lf 7305586267904576503816) (lf 17114718439) (lf 17114718439)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 1026904284635267079) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 1144039658134208556) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 1144026463994724428) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007219) (lf 7453250294686092181516) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 117654858416139) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 981883681927544884) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1144050653250650218) (lf 6107619411) (lf 6107619411)) (node (lf 9445881521099734106334) (lf 891813892429758502) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 13745439023113) (lf 9371810764144247308312) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 1026920777712959542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034767) (lf 138001058578458) (lf 53332690034767) (lf 53332690034767)) (lf 3178785)) (node (node (lf 35736342700049) (lf 981886979388424236) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 8265042170506912530496) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 138001461477438) (lf 57731273252903) (lf 57731273252903)) (lf 3211601))) (node (node (node (lf 2483200005) (lf 126450682658823) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 9371765743541136310324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 9371981933915436531796) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023543) (lf 87970862596116) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 126450951569419) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 7527109351664846848054) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681647124) (lf 16845438984) (lf 186922681647124) (lf 186922681647124)) (node (lf 3219847) (lf 122057199960106) (lf 3219847) (lf 3219847))) (node (node (lf 828750302635278484) (lf 963853890255241240) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823350956079) (lf 9150449853951027707962) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967070935) (lf 1130512368859136032) (lf 14967070935) (lf 14967070935)) (lf 3260715)) (node (node (lf 2617548835) (lf 1144019866924613676) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 8486466149786613104704) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1130534361105285182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539291))) (node (node (node (lf 581639) (lf 864791188308672523) (lf 581639) (lf 581639)) (node (lf 3020201997) (lf 8486367063997741006900) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769924) (lf 1035945569153761366) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114783959) (lf 7010483408616565243930) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295408787) (lf 1143997876691894296) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 8412580088802280210486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 1130525561656688652) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 1507432) (lf 3227913) (lf 3227913))) (node (node (lf 10805797013) (lf 9372062965723380514840) (lf 10805797013) (lf 10805797013)) (node (lf 140200551866551) (lf 8486457139288823463994) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859683) (lf 1130496976098770982) (lf 1859683) (lf 1859683)) (lf 3473719)) (node (node (lf 55528894275619) (lf 112157300195372) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 9150620994035402981440) (lf 47834058006599) (lf 47834058006599)) (node (lf 876589) (lf 1130534362313244752) (lf 876589) (lf 876589)) (lf 3391851))) (node (node (node (lf 9887652990688889487364) (lf 981890277923356683) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1369129474381430800) (lf 7896161325630509187124) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750395977) (lf 8486529217773582450784) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056411) (lf 93469226123296) (lf 2056411) (lf 2056411))) (node (node (lf 10256777027746147745798) (lf 7084387477402337886232) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622837) (lf 8486457137089800208438) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 1130500273559961622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 130855172161606) (lf 3178773) (lf 3178773))) (node (node (lf 990895282853200020) (lf 864791188308672556) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9445602264933327044768) (lf 8486511182484352008250) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806309) (lf 1130512369530224682) (lf 6778806309) (lf 6778806309)) (lf 3547567)) (node (node (lf 10846928735012479320070) (lf 1117010363385823276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126458200121538) (lf 9371954905720602493000) (lf 126458200121538) (lf 126458200121538)) (node (lf 17248690353) (lf 90169080578056) (lf 17248690353) (lf 17248690353)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 98959536521227) (lf 1597573) (lf 1597573)) (node (lf 101166882275492) (lf 136347495776300) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362699792580) (lf 9371909876321398472788) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023603) (lf 96766418878476) (lf 2023603) (lf 2023603))) (node (node (lf 82209907429036952849055752) (lf 1026943867054456839) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1482805) (lf 1008905279691817012) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1130488177992351752) (lf 14430150867) (lf 14430150867)) (node (lf 2105599) (lf 104464745218086) (lf 2105599) (lf 2105599))) (node (node (lf 1261021641035644936) (lf 9371846792941266337816) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559227) (lf 1116992771199942710) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451415) (lf 1130514567479771162) (lf 69825364451415) (lf 69825364451415)) (lf 3326241)) (node (node (lf 1297071879269580816) (lf 102261695397932) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 55531042054213) (lf 9371846814931498893376) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 2007224) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 136347495268363) (lf 10000343173) (lf 10000343173)) (node (lf 1400994) (lf 7896044232040197341236) (lf 1400994) (lf 1400994)) (node (lf 13691871426) (lf 8412697199984778100822) (lf 13691871426) (lf 13691871426)) (node (lf 8121147447) (lf 114359142055956) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 810731499300421656) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 8264979114614571089974) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364884) (lf 1130485979237498892) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3285391) (lf 104465416306736) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 981868288764755992) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 8043681238323460374586) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 1130525562998865952) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 11208532131) (lf 981894675969933356) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 8412697187890150195264) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738633) (lf 1130514570432561222) (lf 66527500738633) (lf 66527500738633)) (lf 3375457))) (node (node (node (lf 9740205138888510980100) (lf 1144014369366392843) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 7822320306140008218676) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 9372062999808240975958) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 7674611231267590848538) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295441557) (lf 8264952076524132401176) (lf 14295441557) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 9371810780636921724982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1130491477332590612) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 108864402407486) (lf 3178765) (lf 3178765))) (node (node (lf 10403094669) (lf 900818886352863276) (lf 10403094669) (lf 10403094669)) (node (lf 1581121) (lf 8265105217603160948794) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1130511269750145062) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 10773348923200854310916) (lf 981901273039798316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 9372062987713613070400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 16846274670) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 13691363460) (lf 105560230330375) (lf 13691363460) (lf 13691363460)) (node (lf 3691421747) (lf 954862084163272756) (lf 3691421747) (lf 3691421747)) (node (lf 12396576851988690042896) (lf 9150621011627589025888) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056381) (lf 7674701306558673305632) (lf 2056381) (lf 2056381))) (node (node (lf 100615582834835) (lf 8264979098121896673304) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622809) (lf 8412679167994082541622) (lf 16711622809) (lf 16711622809)) (node (lf 15101305051) (lf 1130512368188047382) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 13959495760) (lf 3211543) (lf 3211543))) (node (node (lf 1319067) (lf 963870381587218476) (lf 1319067) (lf 1319067)) (node (lf 5033730115) (lf 8486529196882861523002) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 1130525563669954602) (lf 57731139018789) (lf 57731139018789)) (lf 3211591)) (node (node (lf 88859811120685952352403462) (lf 1035947767908483116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1144024264971468872) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753461969072) (lf 12349145096) (lf 140753461969072) (lf 140753461969072)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 126456052375714) (lf 1035951066443415596) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120437257) (lf 8412697194487219961932) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 114358336749576) (lf 811059) (lf 811059))) (node (node (lf 9961593105863934033926) (lf 1008922871206674439) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3959840787) (lf 8486466143189543338036) (lf 3959840787) (lf 3959840787)) (node (lf 15101206733) (lf 1035953265735155812) (lf 15101206733) (lf 15101206733)) (node (lf 1153058959936684220) (lf 96768029491236) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12282159251) (lf 7379562404179991855128) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 981884781439172662) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 137998776467478) (lf 15101305037) (lf 15101305037)) (lf 3408153)) (node (node (lf 1564827) (lf 100062672109612) (lf 1564827) (lf 1564827)) (node (lf 13624713411) (lf 9371981919621785370682) (lf 13624713411) (lf 13624713411)) (node (lf 134155788370084) (lf 1130511270421233712) (lf 134155788370084) (lf 134155788370084)) (lf 3424585))) (node (node (node (lf 1089541) (lf 112155286667275) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 7527091336166825705524) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1008922871877861460) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 108861046964236) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1144037459110920203) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 1035926877456089140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 1130500272620437512) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 8781650069469870669862) (lf 17249018049) (lf 17249018049))) (node (node (lf 88520954929289) (lf 8412670144302153367576) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548469) (lf 7822284280641524072506) (lf 1548469) (lf 1548469)) (node (lf 12913288357382577635406) (lf 1130493677161185312) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3211559)) (node (node (lf 1843361) (lf 954868679756480556) (lf 1843361) (lf 1843361)) (node (lf 112713432342723) (lf 7896161332227578953792) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 1130511271360757822) (lf 135805726941351) (lf 135805726941351)) (lf 3408215))) (node (node (node (lf 13221601413) (lf 918833285130780683) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 7379562419573154644020) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448843) (lf 8486511197877514797142) (lf 5436448843) (lf 5436448843)) (node (lf 7986798647) (lf 96767089967126) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122309) (lf 918817891967926296) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 9371783759039157452854) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470487) (lf 1130496974353940492) (lf 52232641470487) (lf 52232641470487)) (node (lf 3449251) (lf 13154844740) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426299748362) (lf 8486529178191163850776) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106115691405495) (lf 8412634134196832010298) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556703776) (lf 138001058660388) (lf 193520556703776) (lf 193520556703776)) (lf 3424565)) (node (node (lf 12013854883) (lf 1144024264971190316) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 8486511185782886891584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181459531) (lf 1130517869235929162) (lf 7181459531) (lf 7181459531)) (lf 3539297))) (node (node (node (lf 13490135177) (lf 1026922976333217803) (lf 13490135177) (lf 13490135177)) (node (lf 7449468967) (lf 9371846808334429126708) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 8486529214475047567450) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 7453340374375221149722) (lf 25233924214) (lf 25233924214))) (node (node (lf 14295408773) (lf 9371756720948718764056) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 8265060179407863906358) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275530) (lf 1130507970007253012) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 12751536190) (lf 3162383) (lf 3162383))) (node (node (lf 10805747853) (lf 1008905279020367916) (lf 10805747853) (lf 10805747853)) (node (lf 175926222913568) (lf 9371909862027747311674) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 1130525563401519142) (lf 15369789603) (lf 15369789603)) (lf 3309887)) (node (node (lf 15369412773) (lf 1117009263874179116) (lf 15369412773) (lf 15369412773)) (node (lf 127007083520195) (lf 8265105225299742343240) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438291503) (lf 828743704423596040) (lf 69826438291503) (lf 69826438291503)) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 83565836697611) (lf 286731) (lf 286731)) (node (lf 12416589991) (lf 1035953265466703916) (lf 12416589991) (lf 12416589991)) (node (lf 12101424440460528091144) (lf 9371972922318135263308) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2056437) (lf 7010456379322219577356) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 1117009263874179083) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 8265123228703135580212) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1117019159479009382) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640382) (lf 108862657576996) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963870386017198226) (lf 8486367048604578218008) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1414162721943142426) (lf 1008906379203444790) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810637) (lf 1130494776270176282) (lf 1810637) (lf 1810637)) (lf 3277083)) (node (node (lf 1827007) (lf 900822184887795756) (lf 1827007) (lf 1827007)) (node (lf 14161600707) (lf 7822320312737077985344) (lf 14161600707) (lf 14161600707)) (node (lf 57731273482311) (lf 1130525564072607792) (lf 57731273482311) (lf 57731273482311)) (lf 3293515))) (node (node (node (lf 4630585349) (lf 123151745122315) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 8412535051706494795828) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 9150611997831264501844) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 828744804740546580) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 1117018059967332363) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 9372062981116543303732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8043744303020015894674) (lf 1130512367248523272) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162371) (lf 101166479114282) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349897) (lf 8043744270026546003992) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956091) (lf 8412580091001303466042) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321431) (lf 138001058627616) (lf 15101321431) (lf 15101321431)) (lf 3326247)) (node (node (lf 15100813465) (lf 1035933474257109036) (lf 15100813465) (lf 15100813465)) (node (lf 125907840311491) (lf 9371900858127027437632) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 16845881406) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391835))) (node (node (node (lf 73735) (lf 98963160465419) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 8043645206227906461748) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8486529212276024311894) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130775) (lf 122055857782806) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516071190675) (lf 1035911484024389656) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322663) (lf 7896071254737473241142) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419007622332438) (lf 1130512367516958732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3383707) (lf 13557497930) (lf 3383707) (lf 3383707))) (node (node (lf 12550627475) (lf 9371981900930087698456) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117047) (lf 7896161328929044070458) (lf 140200686117047) (lf 140200686117047)) (node (lf 9445746397716005126304) (lf 1130514568150859812) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359031)) (node (node (lf 8338730055520019054755) (lf 1008918473160097836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 1026926275271098432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13355938164155175485482) (lf 1130534361910591562) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3211625))) (node (node (node (lf 352267) (lf 1144016568389681163) (lf 352267) (lf 352267)) (node (lf 35737416605713) (lf 918833287144243252) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862223) (lf 1117012562409242714) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 90170691190816) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 47832447000599) (lf 8486322012608304431128) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 7896161326730020814902) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287405265141786) (lf 1130493676490096662) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293455) (lf 114362497499206) (lf 3293455) (lf 3293455))) (node (node (lf 12684796045) (lf 1116991671687872556) (lf 12684796045) (lf 12684796045)) (node (lf 9445602264933595545776) (lf 981886980462428218) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 138001058709546) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 1368103) (lf 1026938369496236076) (lf 1368103) (lf 1368103)) (node (lf 126457260597442) (lf 8412724213885960978504) (lf 126457260597442) (lf 126457260597442)) (node (lf 17047609574) (lf 82472499068936) (lf 17047609574) (lf 17047609574)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904284635267083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 126450951569452) (lf 11879620745) (lf 11879620745)) (node (lf 110514274869385) (lf 8043744303011894837332) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056439) (lf 93467883945996) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 1026940568519524363) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 9371927873127721943092) (lf 12550824099) (lf 12550824099)) (node (lf 5839151171) (lf 1130480481410842632) (lf 5839151171) (lf 5839151171)) (node (lf 9445881521099734106302) (lf 12349390886) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143619768329) (lf 7896107267041817853976) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150619963546) (lf 9371972910223507357750) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 1130507970409906202) (lf 69825498701915) (lf 69825498701915)) (lf 3211553)) (node (node (lf 53328528744465) (lf 1008908577555300396) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613893) (lf 8412616123096857378880) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 138001998348358) (lf 61029808365607) (lf 61029808365607)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 126450682658827) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 7084387492795500675124) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 1117009263874359380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 90169885884436) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 136347495776267) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 7822257256844736544822) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1531270608053633044) (lf 1130525561388253192) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 11409358890) (lf 3227907) (lf 3227907))) (node (node (lf 828746454143238280) (lf 9371909843336049639448) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576148527) (lf 9371810782835944980538) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587355) (lf 1130514567882424352) (lf 17114587355) (lf 17114587355)) (lf 3309867)) (node (node (lf 2885984291) (lf 918844280247222316) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342661) (lf 963875880487796800) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500755045) (lf 1130512371275055172) (lf 66527500755045) (lf 66527500755045)) (lf 3277151))) (node (node (node (lf 1122313) (lf 954863182198259723) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 864790091615698996) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989769868) (lf 9371981935014948159574) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114783927) (lf 87971265249306) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283283) (lf 7379508360984463310872) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 8486367065097252634678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 137998105378828) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 15973417070) (lf 3260681) (lf 3260681))) (node (node (lf 10805797005) (lf 819754091852234796) (lf 10805797005) (lf 10805797005)) (node (lf 17114325179) (lf 954865382698156090) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 1130500274633703462) (lf 6913040483) (lf 6913040483)) (lf 3522871)) (node (node (lf 29140078338053) (lf 1117004865827602476) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687899719) (lf 9371981922920320254016) (lf 56630687899719) (lf 56630687899719)) (node (lf 827469) (lf 16846143582) (lf 827469) (lf 827469)) (lf 3441003))) (node (node (node (lf 9887797105876965343236) (lf 1008911876090232843) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369129474381414416) (lf 8265096207105371308084) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750363153) (lf 1026943867457142880) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056379) (lf 96767761055776) (lf 2056379) (lf 2056379))) (node (node (lf 10256777044238889312262) (lf 7379535382582227583000) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12953526425) (lf 954863183674900534) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029609626) (lf 138001058545686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 999907975907491910) (lf 3195157) (lf 3195157))) (node (node (lf 990895282853200012) (lf 900819985864507436) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9445602263833815416992) (lf 1008908578226700346) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 55531981545509) (lf 1130514568553513002) (lf 55531981545509) (lf 55531981545509)) (lf 3227973)) (node (node (lf 10847144907794593103878) (lf 1144031961552699436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1026930673317609544) (lf 1646665) (lf 1646665)) (node (lf 17181819088) (lf 828753600028393480) (lf 17181819088) (lf 17181819088)) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 100059182366731) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 139646433312812) (lf 96768164659336) (lf 96768164659336)) (node (lf 936859236700815496) (lf 8265123246295321624660) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056419) (lf 909828289194442764) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 1026943867054456843) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 9371954894725486215220) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698586323) (lf 1130491476527284232) (lf 14698586323) (lf 14698586323)) (node (lf 17249067233) (lf 8191246172719034187814) (lf 17249067233) (lf 17249067233))) (node (node (lf 1261025489527685128) (lf 8412634115505134338072) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12685107381) (lf 1144014369366818870) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451407) (lf 1130517866014703642) (lf 69825364451407) (lf 69825364451407)) (lf 3178789)) (node (node (lf 1297089471455625232) (lf 1116994970222805036) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55531042086981) (lf 8412634137495366893632) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 2056376) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 139646432804875) (lf 11074084997) (lf 11074084997)) (node (lf 1523883) (lf 8412553066105004310580) (lf 1523883) (lf 1523883)) (node (lf 14631403723) (lf 981902373625217110) (lf 14631403723) (lf 14631403723)) (node (lf 8523800679) (lf 9932963860) (lf 8523800679) (lf 8523800679))) (node (node (lf 29138736029715) (lf 819738698689380376) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512784544503480342) (lf 8412553067204515938358) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098995421161226388) (lf 1130488178260787212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293443) (lf 122057602613296) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 9371927857734559154200) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732417495893935570990) (lf 8412616119798322495546) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332689952801) (lf 137999447556128) (lf 53332689952801) (lf 53332689952801)) (lf 3260721)) (node (node (lf 11476967587) (lf 1026930672914726956) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 8486484164185122619456) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621353597059760200) (lf 1130517868967493702) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408225))) (node (node (node (lf 9740205143286557491204) (lf 864793387331960843) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154468903) (lf 7896107282434980642868) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 8412724223781565628506) (lf 5436465223) (lf 5436465223)) (node (lf 9372063017957162926262) (lf 8191120065332397817882) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99516071190661) (lf 8412526029114077249560) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 8265042165009354391606) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1130493676355878932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 111063425695806) (lf 3195149) (lf 3195149))) (node (node (lf 12684845205) (lf 918833285130780716) (lf 12684845205) (lf 12684845205)) (node (lf 35738356162593) (lf 8412679170193105797178) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024067) (lf 1130512369261789222) (lf 6913024067) (lf 6913024067)) (lf 3506491)) (node (node (lf 12148056227) (lf 1008922871206674476) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 918844282260521032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324327) (lf 138003608305758) (lf 69826438324327) (lf 69826438324327)) (lf 3309935))) (node (node (node (lf 139275) (lf 105560230330379) (lf 139275) (lf 139275)) (node (lf 3959857203) (lf 9371900851529957670964) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502292496) (lf 9371981940512506298464) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105565) (lf 104464342564896) (lf 2105565) (lf 2105565))) (node (node (lf 118207768879251) (lf 8412553050711841521688) (lf 118207768879251) (lf 118207768879251)) (node (lf 9150449853405433594008) (lf 8486466144289054965814) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14832853205) (lf 1130514567211335702) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 14899019870) (lf 3227927) (lf 3227927))) (node (node (lf 1319063) (lf 981884780365135916) (lf 1319063) (lf 1319063)) (node (lf 6644342851) (lf 1026922976736215098) (lf 6644342851) (lf 6644342851)) (node (lf 6778560549) (lf 138000118644778) (lf 6778560549) (lf 6778560549)) (lf 3227975)) (node (node (lf 12282290339) (lf 119853881704492) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874311) (lf 9372062992111659581512) (lf 57729796874311) (lf 57729796874311)) (node (lf 17181573296) (lf 999900281473581064) (lf 17181573296) (lf 17181573296)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 11879637157) (lf 123152416636972) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 981896876067078220) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 9127657480) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 1008922871206674443) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 963869283418030132) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 9371981942711529554020) (lf 15101206729) (lf 15101206729)) (node (lf 2089087) (lf 12349374500) (lf 2089087) (lf 2089087))) (node (node (lf 14429642899) (lf 7527136356769936703512) (lf 14429642899) (lf 14429642899)) (node (lf 1414164371814629418) (lf 9371927874227233570870) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843421) (lf 1130534358420930582) (lf 1843421) (lf 1843421)) (lf 3490073)) (node (node (lf 1826971) (lf 1116992771199516716) (lf 1826971) (lf 1826971)) (node (lf 14161584323) (lf 1116994970223198266) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1130512369932877872) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457353))) (node (node (node (lf 872488965) (lf 117653515894791) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 7896026217641687826484) (lf 32438747504683) (lf 32438747504683)) (node (lf 50032947060803) (lf 9371954912317672259668) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 909804097522712588) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 1035953265466703879) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759956) (lf 9371981916323250487348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 138001058430984) (lf 14430134419) (lf 14430134419)) (node (lf 2105569) (lf 96768432144426) (lf 2105569) (lf 2105569))) (node (node (lf 101715631349911) (lf 8486457120597125791768) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564735) (lf 7896071256936496496698) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 1130494776672829472) (lf 123710025195735) (lf 123710025195735)) (lf 3227943)) (node (node (lf 12953329817) (lf 963875879145439276) (lf 12953329817) (lf 12953329817)) (node (lf 117111478853827) (lf 8412670166292385923136) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 1130512370872401982) (lf 131407143297191) (lf 131407143297191)) (lf 3424599))) (node (node (node (lf 11074183301) (lf 1026919677798285319) (lf 11074183301) (lf 11074183301)) (node (lf 3288703019) (lf 7527136372163099492404) (lf 3288703019) (lf 3288703019)) (node (lf 44535388921869) (lf 1008923971389489238) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 12349259798) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 954846689523761176) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 7379562420672666271798) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 1130500272888872972) (lf 52232641372183) (lf 52232641372183)) (node (lf 3457285) (lf 13289062470) (lf 3457285) (lf 3457285))) (node (node (lf 1269907) (lf 1026904285038542872) (lf 1269907) (lf 1269907)) (node (lf 12953575611) (lf 8486421110491804434490) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564942032) (lf 1130507971080994852) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473717)) (node (node (lf 15235080355) (lf 954875276826345516) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 1008911876761583680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181459499) (lf 16845979722) (lf 7181459499) (lf 7181459499)) (lf 3391845))) (node (node (node (lf 109961364447364) (lf 102261695397895) (lf 109961364447364) (lf 109961364447364)) (node (lf 7449600047) (lf 7822338320538517733428) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 1026940568922259546) (lf 7449731147) (lf 7449731147)) (node (lf 25233924200) (lf 108861986488346) (lf 25233924200) (lf 25233924200))) (node (node (lf 14295670933) (lf 6863008534118911098904) (lf 14295670933) (lf 14295670933)) (node (lf 136902151184567) (lf 8412634131997808754742) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275482) (lf 1130517865612050452) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 108864805060676) (lf 3211535) (lf 3211535))) (node (node (lf 12684894357) (lf 1026919677798285356) (lf 12684894357) (lf 12684894357)) (node (lf 106115691389105) (lf 8265123232001670463546) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 137999850209318) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 15369281669) (lf 1144030862041055276) (lf 15369281669) (lf 15369281669)) (node (lf 127008023060679) (lf 8486466154184659615816) (lf 127008023060679) (lf 127008023060679)) (node (lf 13503516619794991923246) (lf 81372987424776) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 837753097467133963) (lf 286739) (lf 286739)) (node (lf 11879637129) (lf 125351439925292) (lf 11879637129) (lf 11879637129)) (node (lf 12101532526851584983048) (lf 1035940071595622476) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2007267) (lf 87970325725196) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 1008923970718318603) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 8412697181293080428596) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 1144040757645885542) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563509310) (lf 11006705700) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1253401) (lf 864774698452910104) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 9371954895824997842998) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (lf 3293467)) (node (node (lf 999903581619568790) (lf 918836583665713196) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15235342531) (lf 7896107289032050409536) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 138000521297968) (lf 61029942616135) (lf 61029942616135)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 125351036813319) (lf 1409392645) (lf 1409392645)) (node (lf 58827831861283) (lf 8486322028001467220020) (lf 58827831861283) (lf 58827831861283)) (node (lf 99739700883462732043010058) (lf 9371972926716181774420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 82473304375316) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 1144039658134208519) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 7084387493895012302902) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1130514566271811592) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7674701312056231444522) (lf 3187075) (lf 3187075))) (node (node (lf 6789122479188201341064) (lf 8265105198911463276568) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356211759) (lf 8486367067296275890234) (lf 35738356211759) (lf 35738356211759)) (node (lf 17114603743) (lf 1130507970812559392) (lf 17114603743) (lf 17114603743)) (lf 3195179)) (node (node (lf 15101075617) (lf 105560230330412) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 8043744292016778559552) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 1130525565012131902) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440987))) (node (node (node (lf 188423) (lf 1116991671687872523) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 8265006135112823734324) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 1026938369899003990) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 10067181590) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235091) (lf 83569997611032) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 8043645207327418089526) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248573974) (lf 1130514566540247052) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3178761) (lf 13960151120) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 1116976278525526040) (lf 14698111123) (lf 14698111123)) (node (lf 17114341567) (lf 8265096210403906191418) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564843680) (lf 1130525563267301412) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408183)) (node (node (lf 1351717) (lf 1026932871938015276) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9371972915721065496640) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1130525566220091472) (lf 876645) (lf 876645)) (lf 3309929))) (node (node (node (lf 614411) (lf 954868679756480523) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 9150503893848021368884) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 1144034160576118874) (lf 1712209) (lf 1712209)) (node (lf 140754200461496) (lf 91270202834976) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 47832446984211) (lf 819738702179123224) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288703129) (lf 8265096208204882935862) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610245001371) (lf 1130494776001740822) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 122059079008326) (lf 3326223) (lf 3326223))) (node (node (lf 846764701211852940) (lf 1144013269854748716) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9445602264933595545760) (lf 9371927876426256826426) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258211) (lf 1130507971483648042) (lf 7047258211) (lf 7047258211)) (lf 3506497)) (node (node (lf 56628540137507) (lf 1035945568885194796) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035945575462789314) (lf 1008916274808094792) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17248936145) (lf 828750301493461000) (lf 17248936145) (lf 17248936145)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 1116976278524854283) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 1117019159478976556) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 8265105231896812109908) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023651) (lf 8191120057635816423436) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 119853881704459) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 8412724202890844700724) (lf 12550824083) (lf 12550824083)) (node (lf 5839151123) (lf 1130484879457419272) (lf 5839151123) (lf 5839151123)) (node (lf 9445881521099733975230) (lf 101166210678822) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143619751945) (lf 8412616101106624823320) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224218816401005428890) (lf 1035927976967716918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 1130511268944838682) (lf 69825498701911) (lf 69825498701911)) (lf 3244321)) (node (node (lf 53330676293657) (lf 1026922976333217836) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412161093) (lf 8486403099391829803072) (lf 46734412161093) (lf 46734412161093)) (node (lf 56631493189671) (lf 138002266783818) (lf 56631493189671) (lf 56631493189671)) (lf 3342673))) (node (node (node (lf 78582687194285503361908741) (lf 7113900039) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 90068884532267569981440010) (lf 7379535397975390371892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410282221763) (lf 1144030862041235540) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 12349243412) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 139646433312779) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 7896044233139708969014) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 186922681532436) (lf 137997836943368) (lf 186922681532436) (lf 186922681532436)) (node (lf 3252619) (lf 12349472816) (lf 3252619) (lf 3252619))) (node (node (lf 828750302635278472) (lf 8265123213309972791320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 69823216705591) (lf 7822320309438543102010) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587351) (lf 1130517866417356832) (lf 17114587351) (lf 17114587351)) (lf 3178801)) (node (node (lf 2886000675) (lf 954873077803057196) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 9371909865326282195008) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 1130525565414785092) (lf 57731273498697) (lf 57731273498697)) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 1008906378532012043) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 9371810779537410097204) (lf 3288719399) (lf 3288719399)) (node (lf 990904631520952460) (lf 1117010363385987158) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 828755800259641370) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876933) (lf 7527082313574408159256) (lf 10268876933) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 864791191127326774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 1130534357749841932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293449) (lf 130854232637544) (lf 3293449) (lf 3293449))) (node (node (lf 12684894363) (lf 837768490630152236) (lf 12684894363) (lf 12684894363)) (node (lf 17114325175) (lf 9371900854828492554298) (lf 17114325175) (lf 17114325175)) (node (lf 7181475939) (lf 138001058676774) (lf 7181475939) (lf 7181475939)) (lf 3359035)) (node (node (lf 55528894341157) (lf 1144026463994478636) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 1116998268758081600) (lf 56630687948871) (lf 56630687948871)) (node (lf 827437) (lf 2007144) (lf 827437) (lf 827437)) (lf 3211631))) (node (node (node (lf 81000834017446539126980612) (lf 1026926274868150279) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1581233) (lf 8412670159695316156468) (lf 1581233) (lf 1581233)) (node (lf 12396644407632502292552) (lf 9371972933313251541088) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2105595) (lf 855785095008075808) (lf 2105595) (lf 2105595))) (node (node (lf 10256777044238822162438) (lf 7527109335172172431384) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 9371900852629469298742) (lf 16711688377) (lf 16711688377)) (node (lf 9224362949183415074970) (lf 1130507970141470742) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 8781650087062056714310) (lf 3277077) (lf 3277077))) (node (node (lf 990895282450497676) (lf 918834384642424876) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1597507) (lf 9150593969139103825978) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1130517867088445482) (lf 7047258181) (lf 7047258181)) (lf 3342661)) (node (node (lf 10847144912192639614982) (lf 1008926169741606956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 9371972920119112007752) (lf 44535120453701) (lf 44535120453701)) (node (lf 17181819056) (lf 96766150443016) (lf 17181819056) (lf 17181819056)) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 102258474057735) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 1144050653250650156) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514207752328) (lf 8412697198885266473044) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056403) (lf 12349177868) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 1035951066443415559) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856916) (lf 8486529193584326639668) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916739) (lf 1130493675550572552) (lf 14295916739) (lf 14295916739)) (node (lf 17249067201) (lf 122056931524646) (lf 17249067201) (lf 17249067201))) (node (node (lf 1261025489527668744) (lf 918817893981454360) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1548475) (lf 9372062982216054931510) (lf 1548475) (lf 1548475)) (node (lf 69825364418639) (lf 1130525562596212762) (lf 69825364418639) (lf 69825364418639)) (lf 3227941)) (node (node (lf 10625756967207516176400) (lf 1144016568389681196) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 97926681115943860034904130) (lf 8486421113790339317824) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 131407143526599) (lf 138003608961118) (lf 131407143526599) (lf 131407143526599)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 819754091852234763) (lf 13221568645) (lf 13221568645)) (node (lf 12483649698) (lf 8486340042399976734772) (lf 12483649698) (lf 12483649698)) (node (lf 119860459299010) (lf 9150566962934502342742) (lf 119860459299010) (lf 119860459299010)) (node (lf 8523800663) (lf 828750302432985110) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801122323) (lf 837753097467297816) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091763) (lf 8486340043499488362550) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 1130491476795719692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 11812012080) (lf 3318163) (lf 3318163))) (node (node (lf 1270046982567772170) (lf 8412724187497681911832) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11732696719620923932718) (lf 8486403096093294919738) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 193520556818512) (lf 1130534359092019232) (lf 193520556818512) (lf 193520556818512)) (lf 3309873)) (node (node (lf 12013838499) (lf 1035937872303685676) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 981890278997311552) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361843598311496) (lf 1130525565549002822) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3440993))) (node (node (node (lf 9740205143287027277830) (lf 900822184887795723) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243499) (lf 8265042163909842763828) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 1008926170412744794) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 855785094605422618) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235077) (lf 8486313005409049673752) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639157) (lf 900819988146356278) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1130494775867523092) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 114361960628286) (lf 3244301) (lf 3244301))) (node (node (lf 14832328853) (lf 954862082686615596) (lf 14832328853) (lf 14832328853)) (node (lf 175926223028272) (lf 8486466146488078221370) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024035) (lf 1130514568285077542) (lf 6913024035) (lf 6913024035)) (lf 3522875)) (node (node (lf 15369281699) (lf 1026937269984591916) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 7896161336625625464904) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324303) (lf 1130534363252768862) (lf 69826438324303) (lf 69826438324303)) (lf 3342703))) (node (node (node (lf 139271) (lf 1144019866924613643) (lf 139271) (lf 139271)) (node (lf 3959873587) (lf 8043744285419708792884) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502259728) (lf 1117015860944126048) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105533) (lf 111061412429856) (lf 2105533) (lf 2105533))) (node (node (lf 12282175639) (lf 837753100688637976) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 963870382929657910) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1130517865746268182) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 130856782774366) (lf 3277079) (lf 3277079))) (node (node (lf 1564833) (lf 1008906378532012076) (lf 1564833) (lf 1564833)) (node (lf 5033746499) (lf 9371972912422530613306) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 1130534359763107882) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3260743)) (node (node (lf 15503515811) (lf 1117012562409111596) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 954875278302806092) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 104462731952136) (lf 974947) (lf 974947)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p33783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420e04290818dca1abe357873704e51f6640187568d6f1c9c35b87d90bcd41fe3398f49087a33342268dbca0fb02540488c9ca0f719d433882f505d20d6283ccfb70cc540d681a86dca0ef1cbc81ad03504e133061218cc0a0eb00a402b4fb99f72198a839c095208941c66af85991b7541be3fe86dca0db19cc6868d1b0b323d2468c506b812a0604693506984b64112833c417024141960368051036e413c11987250ffa1cba831c039082e019a816d02d0e4d4186028904ea0bf021403a905d8dca1fec36d41218cf619e482d8067024a04840b9505b8cf619e401c803b02ed1b0e3c180850d861bba35fc7230e561abc35f86cf0f02409a82cc6e90109415e04286e50dd21abc35b86cf0efa409e813805aa0ab02141ed86e90fd61df2814d02904e1414e02880531ab941460d88240a09f06dc0fa4feb8ce63faa826c37f098e0f82825c59907b54126339846708d636247a48d86a08f172c1bf84e30869411604286e50d5e1cdc13850439e9236fa820c6fd01e140fe05281851a1d40f668c8f491a3540ee052902aa073015c00280f0a06f172c6cb50358ffa1ce2819d02f010940ae8158084a0631fac37e502f8dfa40b63f586e8a0571bac79f80f0a0531afc39f502780120f6a812c5cb19f9408e035806d1a1d40866a282431ad9407e3fd86f88d67013c359501d809e00ac04781151fbb015c0428fdd0d9d406e3ed870ca03319dc2fb4d499a92327c1fd8d4aa02f19d411c50158b160f82809c6750ce20d9c808c2c306b1403e1ad82af06b140363fd8722a0171ff4384500989c60502803c1bd048140163fd8778a007117402980850dca1ba435786b70f221df423c851107b140060428fff8e123ff63fe86e68d771aec6d1478b8e1a1f6c3c54ffb8e26067235dcfed1afe19d4338817f1a7e1aec6c8836706b20abc16282c31a0e35a402781b704ba084c10c81f31aa232e4391802b011e04547fcc6af0d9e015a35dcfed1afe1aec1218d511a7e085c65c804d012a0954036818d031206146ef8d071a463f6c08a86b3814a021437286e70dd21abc35986b70e261c2437e819d028214440794ff783e63fd637f87db0e513fce07880571fdf1be43fd86ce9fd31ff437a46bb9fd219cc4158fed1afe187c30a818d031206140bf8ddf1a0e348c05286bb1b9a3d247f74ff184ee0dd27f7cdc309ba131c4f44fe99fd219cc338861f0c2a06340c481851bbe341c69184e31b9a3d246e184dd098e27d27f6c67504793fae226843c9fd319ec33c86770ce6187c30a818d031206140bf8ddf1a46146c28a84e31b9a3d2421e84dd13d605d4226854c9fcf3d2426e47d38ffe1f4a7f2c72b1fc7021435f86ec9fc306dc0f94fdf84de021439b8fdd8ff61b9235dcd231a7e3f6c035867b0cf219d433984e313fa264c116814102ea05cc384870d008201ec35986bb08861b9c3c5842f010a0dec04b8db908a2374a7edc67308d211947eccdc31e9237327ebc61d0c2a08042d54f198c6a3c627eac6710bd93f4e2f685f69fa31a6c2f586948eab18bc1d8850909711b2e36587549f9f18bc05d850b09753e0e7c18756838f07140e386289f9b19247bb4fcb89663f263cf86650d931b243fb4fc79f221b3636688009f8b09dc7e1c6a90bf93f0608182d69f7f18dc2dc86609f7b1e7c13e86c90e920a7a7ddc6350d1d3dd67ba87569f730a7c7dbc7ef1f6b1ffc3a14fb38fde19927d6c6311f591b163f886c50eda0d7a7bfcf7f0a7d1e8e3d186cd8d9a1fb43324fb18d5e1e4423d4faf8c860f542644fad850e0a9a7d5c6a11f53193c7b94fa781760a7a7d2c6c90f821502173c64f0c561a94173866c8cd718ac350866a9f4718ac35086689f43181c14f4f9f8c6a19927cec62f017612ea7cdc6cd0ed13e662a0848d0f7e3e5e3ce84b29f2b1f04364876f06c13e4e24784e69f2319043474f8f832e0d827c6c7690e9b200c3a64f8b8c560bec3364f898a7e1e6c3ff87bc9f0f18bc24d850b01b612ea3a2c74506c21b143b64f8590023e0e40187409f03142c3424f7f88de17d27bec27b053d3dee07682b89ef319347bbc6a50c560bdc33647e78fce18223cec7f30f391c1e36487068f57200c3d54f7590061fb27b9c62b0cd13dc6362875105713dbe30487af0fe61f9a7b6c7991ed7200c3d143158cea0c4c18a829504753d9e7b386289ed31fcc3a24f67803a007c2b54f65839608ea7b1c6471ec303b42654f1f8c3a183c78f4f5f86461a127aec6611eb714fc7acc7f10fe61efa7abc62d0b053d563208331056d3d4e24684b09ea3005c00f83c69e9f0c5c7a6c1bd04753d2e18d898e9e930e2c2204f478c620bb419082a49e8b38141fe8e028cdf1a8c3374f4384e21c8c3fd8736862f19d418b4f418efe3cfe3ed86fe837f06fc0e08628895b02c42564f3d8d4a19ba79dc1811e613ce628284589e6f18ac3374f358c5619243364f338ce219d45c44f31995e138c65a4f2f8c6207942c44f25870a3c92796c4131e570e0c1f64f29882e0fb2793c41900cd3c9622584389e47105c1f54f2183d207840114f1f86463c7628686848473070c11c47c78ffe1f1a78dc5050d093c663318f178d1a3c563f68f1390062002788c6390cc93c3e31d86649e1b127c25080229e171994301829c9e1309fc19483069e0f144424984e49e0b11cc205c3d50815) (ReplayFast.packedGroup 6 0xa72859d0b103063ccc31086150ce219dc33a90b306622b0416d82011fa542ce136826b1fda060c33a886910ce33dc6b790bd048609146ac8d47199206dc10b815b046e32a46728731216a044c3f586d300ad42c60c18f330cf6188430a86770cea0db416a8b31158223be1988d928ed3344c68882270dea345412c8675044e21a44338f33047a343c12190bb1a16326c10480911a1a06dc11b87310e5e1fac3fe87270e723f8419882728deb19d47f681851a1e344c83d817f031242ec47f8d09060333a408a8c9a844f0c040c282271a25147631f85170d1d089e1808fed216242cc3ab88030e8219cc338907b02fe06240c2818d1a1233a468790231a3e089c85d8c9b022a2544477893b05be1474470901d21890c06858830121661d5c40187690dea360c86482131a8e0d7c86c50c98602364a37ad0b1060234540c18cf71fda35bc11390b30eae200c3a08243048a33240ad8ce5013e1bd4862c27d053942c618090b30eae200c3a0827f216206147f68d6f044e41d46ac8d93217b08241068d470486360a83ac1851fda35bc036818319ee364c83a82430492360c10c8ca9030e05ec6d78d2f203a1194234845f20fe36a285bcda908ce36ca83acd930cea351c14e8217042632a46c19075199209148038d6ea0eb024485a818319ee056c672809f022641d485590b6a16309fc157830121661d5c40187410ce219d468a8fed06b2343c0c4817f19d23424689907b05da0d9c85d8d111936090c08a829d11c10c063388301216209fc19b832917b219c419386210cea432c7a38aab047a183430e867121a23502858c30121661d5c40187410cea432485e832d216208f46b650bd86020c9c85e818321a542c6306861d21620b9416f8a55053a073c2c290d6a163183430e8ad721620a740e790c4a1930c0419386210c2a4322859c6210c2a42cc1938301061a09fc864c27d21a6060c85e832d21aa432410490b105b62b5a86ac6210c2a43548588f4705aa28c286ac67b0c1a188452a8ad705be0a92869c675047a343a180c22706024354869832d21b6344c85d82090426326c6868d11009a02447f086af8d5e1c8a86dcd0b1a264366306861d0b0a435c56b8b1303ae42c286bc2e505be29540eb8bcca1a70c9c306861d0ce22c7485e90d71a16436416f90d2a1b319ec30686210c3a19c415290d2a1af344c338821305ca34445ec835d02fa342286ac301064e19ec3388677066e0ca45ec90d51a2608241098d0d06e20acc0be8ce8a1ab1834310861d0ce2342c7a390d3955643460eb858519150c06193867b0ce219dc180833706522f640bd90cf84ee0dc2866c22506d205546608cc70492350a865c67b0cee431c0e7867105ee0bb46498aab217f0a743a587730ff23c3a180c18306020c9c3108615217a0cb485f81cf2192082416d8ad721620bdc58d829d0c6a4302864c1830cf6188430a8677219142fe0c1867b0c42185433b90bf21930b5456b90c784ee0db285fc621217e0b7c7a38ad6a17f060c85e860d0c3a42fc5188ad705ee2c6c31a90c3218b075c2c28b12a1870a74860c74b0ee61fe433250bf8c1a187417285850bae2f3285ec60d0c42187430a8671163a0b5416d82090b0a175c64550b386120c2c142827f04fa089c37ac6f52166061464d8d132177086410b8d110486342a85cc097010942ce68a8ca9030633dc8598cc902b605546728d2f0222060c67b815b19ca013c07886f90dfe1fec3ed86f30e5242dc7f080331ab2082c6a350b3849209146a382151b051bd68598d150dea05ec69746f5830633dc0478115216a013402b86cf0da21fec3fe87230dea3f846ac90b7199209241228d47040e360a85bc15b018e339285ac027005233240ad8ce4a16701340368185031206340bf8ce91a3e3424047811501e21be437f87fb0fb61b3c375808508d2119422f909b1a3542c617282ed146142be13f8337061142b6228807a9003200c4008fbaa1571bd43fe86d0a13f343c2e58d1a9e633cc464d427584ea09a433d86710cee19d484f906306b1427e13a909f0c421854854c18905ad429e30e86150ce242862d785eca0a7414c6a98d7303f2164c6be509f84d2406433d86771faa418e0bf83749fab19c433a835904023f5213acfed04d219c433b867520c640640bf8189030a06342f690230bfa11bc84f82110402169c83e835906b609d439d87eb0da6429c6788c9919d6340c12a804d21424112853d07d009e428c6948d3b1a6609542349044a147013c8528255208a42846df8cb521463772852c04f194635f46b990a3822a100402f50a188d21194656909b1b75427e339861d0c2a33bc6a98d271aca16bc0278255012a3d2482284651abd421623484652109418e83d90a1213a05fc0f68fed0c3a1854338909f0116026404a85ed197e34dc83185ae99bb33740888ceca14342740bf8fed20fa427e12b81ed00a2187430a8671031a17b40c285af20460f3c84f9045212e11946bd509f84ae014433885ed0b163d0c827509d84d24062846c0510dd61ca404285e303f533068468cc11989426e3398f4920fe33ec0139099822a015a84bc6731aea3d246b950958ce610f483f84432127009c03a50918fd61c9a847c09101163252846c24d048a3502845c71721131fac369507580a241d2843c115033542166af8f491ab9)) (q (ReplayFast.packedGroup 6 0x4144678400d82f6015400690dd2247023c83e8d2aa1bb111c0bd81870306013489182631fe6435c08a8cdb1a76056c65f8069223a1cac3db90dca23b19d47f081f3207341446944ff3809a40e43db872b03e6003c0038ff2801b111c0bd8187009a19d48918263223a003469d811520721edc3958fe103e6449e8288d7aa073013436b8701207144768918263088e05ec026808f010e32fc0ad8fed19b634a4089809f1fc23fd4078400da246098c223804d0ce244743ed86eb0e5207cc0fc800d0b1602142f6912588da3f6a88ed123088e060c0c286210c2a07b416d813b044e05ec892911d224e44a2816d02d03f144a63388675158a3fb44c4822b1a51449e2238183030a188430a81ed05b605ec0c386790c3a19c433b86890a36145469f85ed0be234f42d78d370a9a102457c83e715b94496891844703060614310861503da0b6c339912104ee2b3a891c44703060614310861503da0b6c0bd8187009a19cc33890b51a5e36bc047811500ae1b3c36986d50ff61fac3ed86f90e2e447407a8b070a2e0672890c6730ce219d4583832d1571447e69a8f491a65447638c86ff009a045407a85110339444e04283410dd61f6c3b14447a22605ec0c28183009a19ec33886770cea33ac67b808f04c6111c1b8911106ba446c42e833710fd446e0c1817b19d6061467b835d030e340c88a9082888f060c0c38d03222a061467b826302f633ac047813b044e01343399119010a1b943fd86db223632ec0138075088610f47f68cfd19e2111c2e58cff0be2341a7fccff90dc9446e0c181871a0644540c28cf704c605ec675808f009a446404286e50ff61b3c0ad8cd90052045c02b511980da445e7f68cf0a22b19cc232846919fa3d2467d511382f6061402682b3216a34bc047811500ae1b3c36887fb0ffa1b9437c86dd19ca09747f68d6e99cb06140bd8d2f022a023c0c38daf009a19cc8898ce5013e03cc2638da71e9236a403784650109444e0c2817b1a5e023c0c38daf009a056c6648069010a119422f8469212a36a2888cd83056633ca887c0a500da0c0c159813f21da4436818870aa21723bc5984ffd802a02147fe86b0a2131bb411891078f6e1cd2882c6751a86401c6b55103858a42fa880cd23060635fa87fc4411b111dd63f58774a1fb1bbc1ef87838ece1e0a3b2c7650f6e1c3a82ed05d010943ee1818fff810a3ffc09f50ab8052013404780592156031a87cc08f010e349c0aa8cc2a1ef35ac1818d82a02319c433a9010a1eb43441b250f387523c8286bc11321ad422e845819aa1e30c0c09f50ef809a021c039805921121b7a876c0a501e143ae1818230a1d3124c28884e6a1cf144463b50e580da08c2871c67b0cf2011c02190e182f605e286fc32d06bd437637686e3010a117c2328469212a34d286dc8050eb31ffc3ac50d9809a023c0cd80f120621c5a399c7db0e65435e08b8ceaa1ab1cd43db86e2a1a31fc43b650cd8e6a00543db86bc9a7300e40bc4d019a0234e408a8cb2a197123c7e546c98d921e7a864cf590a8142fe338867506ce0d6285ec6350cc542ee40287ad8ffe1eb23f8c7f30fe142c6376808495af34540c18cf68f371ea43e188088ed31ffc3cd46f582220a7a180c27d053d089e3398675044e0c0437a876903062b5c6c18cf7009e05ec6978095030e36bc8588d6f0482405c0108d590882095c6d4806f08ca4112858c0950ce201b412a90b11b6617b42c5904520ca11a46ac85a71b4d42c623690b0a16711046d450b184aa01b483950758412364a7eac2411add2b5e0c1867b0cee2b5c7ea8f4702f60dc27eac6210c2a0b541728f9a95af0d6c7cd48ef86b619d456b88ef1e653d1e33a8f469f3719c433a899b143a0cb44d747698dea0c041138d150cf619c433b86750ed2266c50e832d135e0b941b647698ed234527a3cad716611da633886751e8e266a3abc0510cea3f840f990511a1d1bd61808227030a09d46884301844e0c040c28227060219c433a86f506b20d9c68946f584ee089c180817f1a12188430a818919d21bd416b907b0432326c08a88ce8deb063468f818919d205fc6848207041e3f5480b8d0b19361aec687902308da098480e43018dea34541808671143a0cb43b446f58602188430a867103061bd410682db0eae3d1e50e833713092b5e3388ad706520cdc5ec4ad78ce22c741968ad68eaf187430686f5042616140c186210c2a083416d8d471b621da43ab857916251d5e180826904fe1d5c184476984ee26ba3abc35f1f361d5a37ac1830602188430a867105aa28744c283371b250c0633a899a844f1da40c287690dea089c689817f1a1219d483d821903120c0447f47698dea089c799860d0c42187433a87691a2a344c1098d0b0b0a2df40eb8a411e8e0b7c59888ef86622b023b4cf330c42185433a81830ed20b54560827711de2cc23b4c18304d23ccc31086150cea083416d8ac10ed209dc59847699fda060c198835f19ee35bc6ac876b04ba0ac47da90748deb089c799860d0c42187430a86750dea1da40c190b12166360c85d8b3106622b0416d82df041229046a1858503ae2df285dcfed1ad6060c6798d83216219ec33b867505ca0dc456090cd056608246aa50b3a1623fb433a867b0cee42cc59882e505ee0bb41b88ac1170e290413d81551982073c85f4fb79f6e) (ReplayFast.packedGroup 6 0x19d433882af06b20acc6d647158ce619c438587090fd61ff437e871501e6352e0ce8d41898614ec29c4cdf8056015a3b1c115011e095c7f943dd8b1617b2114c5ed1b2100a601480f5809a045407a90ed0df21fec36786ff0fb61ca408a808f009a19c47f9805704ba099400381f71fda162c2f68d7e81eb0454047800d1fe6097486940298cf619e40c8800d02ea045404780eb009a19cc686806b014a43b437c86ff0dfa1fec3ed87eb0d9e1bac385813f028200a46af8f49087a3fac2278d5d1ac2356c1ff802d00b100a603586210c2a138c6b2818d05b63564477832b08560212006c187001a03d40148d6481eb1d8c0bd8187030a060c33d86730ce219dc80b8cdf045203d4232846d08be11a47ed90970bda169c6e08d331b4e36f46dd85f1087a41fc22583711b0e120c6da835d048a101c4d042298cf219cc30a86770c3e01b4034806f1a5233146ba90971e923fac26384dd0a9a35dc29e888e81eb337c80b83dd0ec605ec0c381850306013407a8d6f1a52023c08a8d41010a1ba411487eb000a41026a0d0171a5219e430a86710cee19d430f826704b235fc6b585ed0be2169c2a68d7709ba35cc29e84c718960ce45ad42298ec605ec80b8d29022a023c6a040f58ec605ec0c28183009a08a407a90d7022a34b469786df04be009c04286e50ff61b6c03982451a9503d611483dd0ec6061402680f5000a42d4078825f206508a60bd8055011e41f404382291a5503d60bd805501ea448c0c280f51ff201347ee4ff984be09546c140f599be1d8c09d822702f6061c0c28183009a19e430a86710cee19d430f80f504523504042825f04c208b46978db30bda17c42d3854d1b5613746d3853d098e2d6a6a0c04d1ff11b7e65f815b19b508a609d822702f6023c0498d37197e3fac6a08d3481eb04ec113804d010e03d41148fdc81eb021c66f83dd0ec60614026807321de1b7c36e83f50fd61ff437e86e701ea021426184c704be09846d38db30b4e0fc266fd0170ec605ec0c38185009a36bc69d8d7b011e01b412f8cdf010a1b943fd8713210e0d746cf820d1b19337e80b81871af601b43b1817b1a76045433990991b923d242208dbf070a11742358db71b9e377c01683fb1fd6334c2f890ef048a36321eec763001a05ec0c38185009a19cc1578cdf1aca36bc69d9017011e04546bd8d9f00da097c1048d4f005606d480e80570d9e1fec3bc86ad213237247a484411b7e00841bb8385040a00546db858b01de0fec1ee50998ce2118c2338dbf1bbe42162d385ec99cb172c6e44cdf801a3394014c0291fda354a014c00d005235243b1817b1a4e04540c28d5921f20134036825f1fb900a601380291986056c66f4d51809a00b420380589a9319cc8424ce58ec605ec3398671202e3394041846508da117c2348fdb212e17b42d38dbb1b8234cc6de843d20fe045422585f1004e36d46c38407048a43ba672c76302f606140268d490ef21fec3678ce50056354484c8d2e9aa333940158d490ef21fec36790170ec605ec0268d511a5242660479098a147099c6bf4d519a921df43f586e902f6013402a806d04be4464042808f20fa352e1068d2a9a83172c2f88d3e99cb35243be87eb0dd205ec0c2804d19ca08246a08d471a4a01b412f90e299cb35243be87eb0dd2405c0bd81851ada339403691191a8d33960c28763202e35b46a4877f0fb61bfc3be87eb0dd21de43fd86cf0db60abc09d822702f6061c0c180550cee06ec10282071a96365c03785cb1aa2169c2fe846f223234bc6728d83011e08a48515119809a097c69690e3811e0212849d0170cee17dc2d38d731b0e34cc6d3825f012240561ae82729a971d8c09d8227030e060c02a86730c2a19dc30f8f49087a137422185fd1a963fac2638ccd00d2021c8494d4b8cee17f430690e302f6060c33d86790ce6187433a843d1fd6112c2c181eb02f2036468088f9119208ac6b64d49855e1d8c0268673223240546a481bb041208146cb858b1e9211046d08d9506ee10041ed4d49809a01543398d4d1e9211046a58377070a131c6a483d89a83405c6b682091a8140563b1804d030a0abc88c9015202e19cc8958d75212e11042638d7d06ee44a280ac6731b523d242208da700420ddc2639015040944ae03691190ec605ec026867304be407469a8f49088234f46998377098e44a620083d8a233405c3b1813b044e05ec0c2806f2232172c6b78d2904ce35b4104901d1a8144661578763009a4464894858b209a35442d38d4b041236526a8cd510412368a894c671040a17b40dd8d50a23301bc80b876302f6061433891290bda01bc80b804d0b1641342d38da71a6644646b951299b6634fc6bf911984be40723b1c00d0276089c0bd8187030a060c0268cef19d633dc6819017011e4454678806d04be021437286e90ff61fac367877d0ec60abc88c8cfd0b96409c6835119809a19cc7a4844119f600841bb8385040a33e42c590dd87f60f6a3b1c183030e340c88a818519ee0034677901719e2097c0bd8ceb011e013403680850dd61f6c3b186e90fd61df437287fb0d9e409c683868906820d7467a820d19e5409e02686710bda169c2c58cfb1a0a100481344478a7a11fa006c17b030e06140c1804d088e00346758cf71a06023c13191152232021437487eb0e4e414633a8fe103e6))) (q (q (ReplayFast.packedGroup 6 0x1df423c8d271a6e34cc1ff904a88f303d4014817d0cee19e42a68673031211b4026806b010a1b9c3fe872f0f122b6c21e84431e921b943fd87910db619c433a84790d120c0c5c28b790a7a42542cc8d6088f336ac6d3853d07fe11e256dc06b08da2e246ac8fd51b52138c2e58ada971319c433a86890606170c5c4433d8ce619d419e8d2e99d3172c5b64cdf805205f40c480f5001a19cc33a808f010e024c6848d2f1a7634fc65f8d371fda3fac694833d9a6a0c0c2e584e316d900a60018675067a00a21a0cfe503e90cf600180f51a064454677833d001a33a4035804d0ce209741a08d070bda162c0fa872b0f6e1bb40428cd98122024c67985f119fd0d060018cef04ba03d46819115067a0034674806b009a19cc338834119fa138c2e58c6f0d1233dc0bf8ceb011e021437387fd0e5e1e2456dc2330bb210ca1a0c33d001a33a4035804d0ce63d242208cfb06ee0e142cc8cf9005a0fec1ed877b0efa1ff43f586b10dd2005404280a1011e021c66c8ceb02ca32ea19fc5dd158103d6001818b19de0cf40068ce900d6063467b8263030233ac04786210c2a0b6c02686730c3a19c407a835d11de1cf4679833f1a0e17b42c585f103ea16bc67f872b1e921edc67e86ed08b6021219fc33d001a33a40358263011e013419f872b0f6e1bb436b808508561184235909b19f90cfe13181f50b22341207ac003031633bc19e800d19d201ac0c68cf704c60604675808f009a19cc33880f503ea162c2f68d070b3233ec7a48cfd08ce021437387fd0e5e3fb467883030b9608da19ec675036206dc1208cf081eb0134001818b031a33dc0068ce919de0604675808f01ea098c39187fb0e6e0cf41399110867b062c001818119d6023c0068ce900d633bc0c68cf704c6013439587b70dda021439387eb0ec21cc4339861d0c2a19c47f68cf1036e0c0c19f82370bbe341c2f685f10b5e33fc7a4845b19f903d6131867520a21c9c3f58761067a0c0c014c23d19e1000e310861501d600a407a8d631a020c9c15982db0006348482082b3064e03ac006818f211602941598263009a19c433a8cdf060606a40fc81f30b1606c42f682411afe1a240d18ada835319cc39587270f6e1fac380876101ee0d0428b851b07a606a458150b58ce6119c235911ea1170c9c0068675031e367c6c6836921162aba690c02901ea358c68082b301d6188430a832705b6000c02680911a4242d4820c2b32082000a85ac06b04c619cc33886751fda35ec1818ab9158a42d45604d21809a098c15980910d5e000c035800d19be1d5c344846d22251d5e33a823d22011abe33885ed0b161abc0fc400384c600347f387570e561c8c39387b70ff61fac37686d70e6e1d841a086891a46000c688809104e5000e006804d0be23474690809308be1024042800300b5337e339867519be2ae2680cd011b5940e612b86710bda162c35781f49a0300a46b180f5001a05fc6848d0121a6013433886751a5a0d9c695809121de34fc2f6858b04e61cec3f5872703ea413c81c5105848234a2877c5db2031358e014800d1ac643bc68a817f1a1143e60c0818d1a5d43be6b1835b1a0236b2804d0091b51438e1f683f500b51f963ff87e50c11436612e90d7847a35ba680c0f5005219c433a817f06b20abc68090d384ba3fb46944d01809a03ac02a8d00a17f36bc0bf8d3a9ac703d401480eb001a188430a832705b6358c7f390411ba942d633990b503f21cac3db86ed010a10ac2ef8dc91bbe3d2485350b58ce2162c2ee85ed1bbd422e33a8303047a35ea820c2b304c603ac02680550302340668090ed0dfe1f6c394911c9fcf347c0c08d089ac70acc19380eb001a143c0c791210c2a19c430f8cdf065a0694587851109b22c0266fc50f01d6185433886750c3e2b1428d84d9156d03d601480eb001a19cc31086150ce219d430f8d0d1a4e05fc0c082db1ab2359407a873d09c6357c7a484411aba137401084c70482354c1818ab706622d9239ec6730ce219d4890832906622dba07ac67501ea40ca1e9c6730ce219d45678bc1066e2ca207ac0291a4e06046b280eb02fe35640068d0d0ce6185433886750c3e0c0c07a8b351652138c28d8d5f1fce2c9a07ac0290346349a014c3d3005203d46b146f98d9e1b4c3fd87eb0df21c5c0799041033d03d60c68115011e013407a8cdf216a1c5c38c87eb0fb61b4c37e87270e7a015c08a804d000a03cc2618115011e013402f83f5211644146c6825d209e131c2c583f11b0d422e047908aa16b0454047819aa117095c1394cdf822a023c8458cdea08319cc33885110a2e41ec49e40f581ea0abc7f9d0bf1b39337e0268cde87a700a408a800d07a63fcc8208d149fe70f4c85a8115011e098c7f950b587a6003401481151a1a410605290d887a70644075800d031e00a41e990411ab1421e844873aa08300346868115011e013433a8fdd060640ce11e8d529fbb02940358715027d0f4e0c8800d022a023c026867b0cee0acc68a8d931faa01ac0528fdd03360dc438b87191fda1fac3ed8d6f0d6a1b4c37e86eb04ba03cc04284c32066016400a83f507a60ddc1f58da6a06700ac1098d4680530d6c0148fdd1ac540760068d15014a0644075818f022a023c02686790ce619c433b80590d9e1fec37c80f30986154429c4fd58cea06c40db8fd49fbb) (ReplayFast.packedGroup 6 0x162c2c7822887c3131c3448b648053003400190172046013433986710cee00a480c85ed0b16169c2fe846f0d86096466f817d0302263404286e90fd61df466a8d211bba341482684c71b960f841bb84409a4310046614cd5801a000c80b902304b2013404286e70ffa1c2468c8dbf1ae633ec18180a5028a4114271824520fe36ea4c6c6770bfa11bc0019017001a19cc33a8cd51a3236fc6b98dc108ca0c0c6dd843d20fe3c9424182451b6a101c4c64cd58cee17f40019017001a19cc33a846908c63f9c6bd8ddd1b920c0c200843d1fd6120c66a8cd299bf1b0c12c86770ce2406400185fd0bda169c2c58029001a405c81186730cea34246948d3d1a660c0c2008cc308c634d421e8feb090632fc66ac2451319330e02690568d87406400186710bda169c2c58029001a405c811804d21f21b0c6948d2f1a7a34cc69d8255031210042348ceb010a131c87e46c3805243e480c80030ce217b42d3858b001a405c811804d02fa05fc67b82731b62369c6d78401098e11a436183de84eb119c13a46d3809a19cc6e48f49088236fc1bb8385198509d633990b508da11ac0c08d2080eb3d246e440298cee00a42fb405f9b5e062c67b402980ea003400190172046013433886770bda169c2fe827519be095412182450da600a40c68ddd19a6017c7f586cf1b921fec84c8ccd8dca0212369c003199a062c6a782091b3d00a613a8cdf048a19dc00185fd0ce217b42d3800d202e408c02686d300be37040148cd508c63fac6e546d384ea337c12282550cee000c2fe86710bda064400690172046013436786d30ff61fac372873b010a424c80a8463199235267f58da8999b0454676820919e9017e026805f1aa2015c2008db5004a42b46664cdf800619c42f685a700ea405c02a8d7b031a062c1398d6f19e2405484390a484eb000c33885ed00ea064480b867b0cee19d413a837104e6337c1ae898b13660cdc100897299bf000c33885ed0b4e01346d78db11b4e062c2008cf704e2045439f805f0f6e1b5a37cc35d0606262a03ac1910006003433d86790ce219dc03a846d08ca11a47ed85ed0b4e17f46dd80f59fd605d203ac6770bee003400190172046013403a8273010a03d437287fb0e6e405483a42739ff209646b740f5810a411437287fb0e6e40546b782431a8d01d600186710bda169c00690172046013403a901106b603d412a908281eb000c808835b0312405c026805519e240fc08a86f9214901d600186710312064480b867b0cee19d41ba8359055e01d412a8d6c80eb003400190172046013404286e50dd21fec3f586cf0efa1bf4813811521da344a014d0171afa095404286e50ff61cdc80a82731b620d6c8088da08007003402680f5005206240be8cdf000634346938d591aca3524035808f010a1b943fd873700ea40546aa4075805205f40018d27011e0034686806b19be013407a8d651a92021437287fb0f2201d42f88d671ac2356e29e840908fd000e66f867100ea17b42c5802902fa03d4006804d0cea000c6ad8d1f1a7601ac0479003206636341ae9039036206dc7f250338ce217b4339861d0c2a17c42d78dcf1e92116c6e45003810a1ba43f587270cea0d0482791269fcb09046bd4d5b99be19c403a85ed0b1600a40be800d009a19cc33a8d5b1a12023c6dc8fd5048200840d88441068201bc68d4fd5a046343c0db83409b7319cc23284692079356e66f867100ea17b42c5802902fa0134339806b1ab6358c6db834108ca11a488f4db78122024c69585f11a6d358e33a81b1036e44126adc06b0006337c33880750bda162c02686730c3a185433a808f0b5e0f3c7a48d5b0362003c0db8241212e119427180850dce1ff438481409ab70d040fa845f08ca1c8c6e287fb0be21cdc80a8d8895af02141ae90808007337c33880750bda162c014817d031203d4001804d15ae34bc7ea8daf00d6023c1a08d018ce611942348da91e92369a66fc029031219d466f826321b1337e01481890cea356412f903280eb00a40c4807515b72b6c13282671ab12b6e6b482631b6501d666f802902fa062407a800d009a19ec33986770cea01d46b48d231b66377c7ed806b010a1ba43f5872715b635fc1208021036211046e684e303e60abc39e90cf07a52b6e0068d2300d601347ed80850dce1ff43848673060604fc0a18011000a138c6e68f49087a11046e18443070a417c6dc8cd707f63fac8018dd280eb337c014818901ea003433980751aca36bc68f8adb1af60c0c680846708d634868218dc89a032b6c6bd81b7001a347c035804d0ce6021437386e90ffa1fac397877d046e172c6e48f49088236fc1bb83850b32330e86e8db695b7003468f806b009a19cc33a8241004206c40de84411a9e37240158467068202142c585990dca36fc3fd8ada9713138c6c4407588da337c006804d0ce601d41138fed2046343c84f80850b963d2422086e920da34641bb83850fd6345c3be90dc95b71b3c871407580ea3fb46bc44798b8210d203ac46d19be013403580850dd21fac39386e70ffa1e2439786e50ff61b6c01481890ce6187430a8adb1e9210f422085b3088611e41c2846f1fd601d45c4909480eb01ac6ad8cc3005a01d25c4c04d0b32413a23cc673005206240be846d009a01ac04286e70ffa1cbc3c48adb08820ddc7a486e90fd6)) (q (ReplayFast.packedGroup 6 0x1d23bcc6c30be236fc22f8dbc88f319cc7ec444781ea00a400186c30be236fc6998dc11ab636f21ecc6731b4e36bc7a484e31b5108a684b84e31af503d60068003202e408c02680f5088e08a46918d0f19be0984042422988f203d400190170ce619d466a877f07b22db4114818d1ade36cc6be85e18b9636a2114ccd507b2364422380f5001a000c80b9023009a1784114808487b333543bf8d9108f201341ec818d21f20cd467b43d999aa364422380f5001a000c80b9023009a063c35d8779010a09841ec80a519e11de63bc8cd59b2211e407a83cf0006405c33986150c3e06440bf818119aa35bc6d98d7d19ee13742638da90b96138c61e477f9b2211e422380f5001a000c80b9023009a352c11480850efe17861e786730c2a19c430f84dd031e178435d42299b2211e4014800d0006405c81186e70ffa1c240a080a5045233da6a5cd9108f2111c07a800d0006405c811804d027a352c04283d90eff063437fcd6f04c236ca1ecc003202e00340268673031e1aec1308d2919e235ec26384e30a4a35d437f84410fb60ddc1c2877f07b20fec6b84d4b88f219cc33886e50dd21fec3f587130dfa1de4287818d21f2017e02f81151a9614923bcc6e90fd61bf437287fb0e2636440148003001a01343388675031e404c696877919f304540cd900f21d91de66c886731a06138c67e84410ef20e1467c4d9188f2111c07a800d0006405c811804d01d6062402f8d6f1b66098404286e70ffa1e246be90471b5135f60068003202e408c223804d08f203d46d98d6f04c2021433984410ef20e146d245e184c233c46bd84c7187a1784620447981ea11e46a8c6770be9345e04286e50ff61b3c02d4cdf81ea00343398cc308821de41c28d168ef7110c21e4525809a04540794479801a000c80b9023088e013407a8783010a1bac3ed87b50dd21fac37e86e70ffa1e2437287fb0e261dec6618cdf1afe35d41bf85251a521e546bd84e308f1337e07a877b19860c0c001802919be1004682c20d1b41337e0068003202e408c223804d01ea1e0c04286e70ffa1c2437287fb0d9e016c002813e9997187c2878615079e137433986710cea2dbc5b284e3098e33f2661c003202e00344c6c227213e348a21ac5cb08691e560068003202e343c026818b19e204548768fdd0652066a292c17d030233c46bd84c70d12138c292478384be428a3bdc44701ea0034001901720460134339843d08963fac221877b1afe35c4133877901091dee223800d0006405c811804d04be02143bc8ccb004e417a3bcc6e50ff61b3c026802d07f6016a369c67b0cf205d2223c0f50006405c006804d08d611a46918d7f0d76377c6d9818103160c0c69f83351a0d03d60148003202e003402685f101ea11a422e8dcf1aee34740c0818d031634dc6d58cff06060cd608a8fdc81eb00a433885f10bda162c001800d202e408c026867301ea0cd46be8dd104be0ffc04287790dd211ec3f584430efa10f41ed837f1b950cd607a80290ce217c42f6858b001a000c80b9023009a19cc2008779088e1b4c19a83df07b6131c1bb837f088233f40be8d34866b408c33986710cea1df43bf87eb0fb61ba437f808504be34a46878d7702fa11ec6788443014a131c21e80f71aea0cec19a84e316dd1b4e0268003202e003481186710bda162c07a84010ef200a42f8877b030235ec3698dce8ef7111c0268003202e003481186710bda162c07a84010ef200a42f88d291a6e1b4e12f847f010a14ec37787830da5111e0268003202e003481186710bda162c07a84010ef219cc223877b08fe14ec369877d0efe1fac3ed86e90dfe021412f8d0f1af6062c29c8cf10986045405280f28da70134339867107be0f6c261837f0a721b4a3bdc40101ea00a433885f10bda162c0068003202e408c3bd4447809a000c80b800d204619c42f6858b01ea10043bc80290be2111c3bdcd7704be330a3bcc6730f2a1e5c3f587670efa1bbc1ed808506ee0dfc12f84411ae903d60148003001a03d468a90131a2503d601486710be217b42c587791b6237440bf8189031a0ffc69e8d0501ea37723bcc0290ce217c42f6858b001a000c80b9023009a19cc200898d19aa337c6978dab02fa33dc05284c707be1de43bd87fb0ffa1e44384847b088610f48044cdf8052000c809817f1a59335687c90be931b100401486710be217b42c5804d0ce62634287818d00be36ac08a80a519aa0f6c3bc877f0ff61f6c3c886ff08fe35040794cd5801240724c6c029000626346d790131b3d263620080290ce217c42f6858b009a33540c4898d01eb029407a4cd58ce636ac29e847f0f2a1fac3be83db06ee0dfc859498d832200a4001800d031e08a68098cf481eb013408a82288053000c006804d0ce200a468880f51b0605fc0c4818d203234ac6798d8d0bda1b0c08a80a50b16363c6c3840108d208a626380f31e820f7a07ac0030052003433d86790cee08a48248d910d8617f46c3846908c636346c4818101e908a60019017005235ac12f800d1a220c0c811804d0ce6021437387fd0e121cbc3c482291b0e3d246c485a70d8636442e58235846a176421846c38ce242122d3c25f060600440098145085a08da114c00d0006405c81180291ad6097c02680850dd21fac3be86731b1e100411483db06ee0dfc87f42298ce2) (q (ReplayFast.packedGroup 6 0x3d633b85fc8103333c014c2450df1004633a82410042003633984408013187430a8671202e4282001c00d0012024404380930006344465e8d1d1fd617c466140038012024c0438091000619cc33a801102fe0604014907f010203d419e83771b5e37246ef830319d10dde19e80810012021c049802920fe00440bf86730ce219d41bb8b6d16de0dec34485e086f7000c0048091012600a407a8dda86ef0cf4008817f060636b219ec003066b405c6bc40f58d86361c2f88dbc810300240438093005241fc6e38011030201662718dd4805300440c0817f02fa002404980870006405c33986150ce219d430f83cf09ba016401480f5066a0c0c5b68b5916de0ddc2e5868901020cf468143779bbe131c68343358c3e18541e784dd0ce636bc67b8db31b5633242638feb0bc230f207ac61f0c2a0f3c26e86730ce235bc6788d7b1afe131c3448c408053016430f8011030218540be83cf09ba05fc0048093010e0244001901700be03d419a8303067a020427180291b190cf619e837719a63fac6e743778ce219d41f0433d99ae3fac6e940819b9a37243448cca8053000c80b8009010e024c008818100be05fc19a830302fa03d4052805901020034811837f09c6377c2e58029040e353a19acdaf1b5633242718d4881eb1dec65d8feb19fd017e6bd8cc51aee138c7f58d7480b3187c00881810c2a05f41e784dd02fe002404980910006405c339867519b2016402f83350be243dc07a8d8c866b19cc33a8dab1b9e050e18180f5898e2d6202fc003202e0024048809300b200440c0817f010e01d46d5830300bd01d62f88cc71b1a3fac5c4405f802205f40048cd90c3e060430a83cf09ba024c04380550ce619d46e78cd11ba2138c26384011b8a2ce421e844f083901666b585f11aed00460048091011e000c6958011202634b2008c009011e021c65f80931a6e3fac69a8003202e34a40088d3f0b9619cc33a8d2f00b20c0c1bd8b6d1a62109c2288b4880b300240478087197e024c69b8feb1a6a000c80b8d29002234fc2e580911a56020400690231a5e0cf41818d3b031633ac0528029040e3492014c04d005606d48668236802300240478db68013000c006867301ea002468c8f490d86330a004c0f50052003400190172046013402f800902fa05fc0c0878300ea021437387fd0e121cbc3c481430d8619cc0a18f49066a004402c80a5028a0c0c6d485cb086a10cc00985d90465004668380111b650cd633986711ade425c6bd8d7f0d121704637414399f635cc6d38011814a0c0c0a2400980be03d40068003202e408c02686730ce219d4004818d03161e0c00887151e920ddc0a187090ffa1b9c042877f216e0c0c5b78b6d066a177c69f41438282050c052830319ed0dde00180f5031a1e0c00690172046013437f87950109016667b8cfd0b4e10d2008c00300121b0c38a40098006405c00483d901ea1e0c35d82610052404c6b6400987b2000c01480f500ea017c00690172046013404284472026062435d800d0006405c811804d010a1b9c3fe878900be19cc2f486ef1e92002400880a5086a33f2004c6ef0bd234b43398f49001a000c80b9023009a021437487eb0dfa1b9c3fe87890dca1fec367805f19ea149408a84c3001210d46cb4009809a0ddc00483eb07ea0162377c0f51b2917a600190171ad9111e37387fd0f121c248118673028605040088d790606369c6d98f49086a36a21ecc003005203d403a800d202e408c02684470ef21e5c0c487670f0609d6377808480bf03d4014800d0006405c811804d0ce6017c0bf818107b21e0c1148075010a1b9c3fe87090e5e1e2413a85e91e9211e41818cd51b921a242e18f3299ab0c0c11ac5cb0b4e08d23bdcd0309c633f223ccddf09c611e22f4c20d1b2909d60068003202e408c07a805f02fe1e0c0268029030201d404286e50ff61e4433986c30be237046df8dbd0812138c23d877b1b75017e07a80030ce617a40c6818b0f06017c66a87151e921b0c85b83030efe0cd413a477f9a0e119c67e4335809a0cd238ac18b031a03d40068003202e408c0268d3319f61dfc05281150e29335680b8d730d861bfa3c1c78304be09846d386c31b651e0e80b8d6f1ae61b0c3c1405f8bd2062c0c680f5001a000c80b9023009a19cc04286e70ffa1c24397877f1e921b0c3ca805f027e003c0528237204a341a02fc5e90f2a1ba43f586fd0dca1fec389818d0a1e19cc338813d0606017c69747958dd21fac37e86e50ff61c4c0c68003202e35bc3ca8d288eff33ec6b98da7014a43c213ac2751a7d1bfe84b84671afd1ace3c186fe8bd303d4014800d0006405c811804d0ce219d411480750bd2063c3bc86bb04c2021437286e90ff61fac38986fd0d66340c67c8d3a8d67000c80b80f5045200342f4818f0ef21aec130802900ea408c33984e30efe3d2469a86b319f91dfe07a800d0006405c8118d3319f61ace08a86b28ef300a4001800d031e404c07a86c31b2917a6001802901ea01d480b8229001a408c026867303120f64181825f010a1b9437387fb0ffa1e44384872f088e04fc002800f046e17a46df8ddf1e9233922f4c00d0006405c811804d010a1bb43db87dd0dca1fec36780f50052183430e86710cea138c23c8689040e341402d85850bd216dc5bf40758ce61de48928dbf2132) (ReplayFast.packedGroup 6 0x19e433b8dc90a2a152c59540819aea362433a80808d770c0c114842700d619cc33a87090d7609140458993103e266c271842b1aca02140db91088e13000c33986751e6230f464a4029800619d464e802919291bae3758084828b014433b867b04520dc4213806b0cea1c54369877b06061e0c09484e31a760d7404a8b310856021437387fd0e121cbc0a282431a9e085c6cf4129807219dc33d83710c1a19cc310861d0c2a19d41bb83d316520b6c1ae81291e4e085c2c38d311a4a1dfc69e47838072183433986210c3a185433a8d8d09c60ddc1e982db02523c9c10b8d850b0e350c6c7877f8af62da23bdc03900e219dc33d837108de109c03586210c2a35ac6948d7b00be02545c4846506ee021415782db0dd204a43f580670e4e105c8294715800619cc33a8ca3194a3274798830318811aee3398675198e334c27189931982085c1bbc67b0c42185433b82d306da0f4a1b4c6770cf215343398d6b1a5235ec6bb835d09c614f45dc4231814204fa114c67504523454118823d131908c67f68d1b0be2347422d86710bda162c8538d0d0006326c310861d0c3e0da40468097197a342401c817d04610da613180511fa908a61148376846306840b28067042a02e41f281cd004508a61148003195e08646cb42299fda0da40c086210c2a1c5416d8229046219ec33b86750d76354420b86d30072019c087821906de35b4181877b0b96442a3bdcd691a0e11e6028910e86d3188430a871505b608a411883cf0c3a19d40c78369048200846a884790b563ca223cc0030ce619c46508c9919723cc465a82b31a090da63bd830306d211e23bdcd7f1aa633c41598d188e2b08a4118818b0e2a419c3bc44798ce619d45608ab90b9611e23bcc00319723cc465a877f0eaf3fb46514715831605f41148adb04620f3c3ab87791fda01ac33a871506061dec6ef8d3b1b9e119c2e58235012e1ff4373886701091dee271877f19f11de6310861519ed1d5e33b86790a9a000c339867119723cc465a8cb1193a1a2429e8c62845308a46e346ff8f6e1c3c09f43e18566029413180510ce619c433a8303036e2ae456281fb0a36348439542298cea08f4310861507c20b6c33885ed0b1617c4118806b198608a40c086d30dfe0c0c3ab8cef1ac2349c02780a508b633fa3abc18100061d5c159877919311d5e0db80510ce217b42c585f10cf21834339861d0cea16cc5608ab903f6114c215872b070601143db86ed010a337c20a8067042a0fac7c3858507951bfe0c0806b1aee34a46a98cf108b6025c02882b30dfd08a6310861507c20b6c2f88231079e000c33c861f031e068c1e98f3104521dec18185b308a610541c184d907d50f8633a823d031617c40be8231079e01ac66183e10e2a0c0c2f487831aca06dc3ab478382fa19ec33b84e307a608641b7475780a2062c0be86710bda162c2f890331a7633a46e747158cee19e42a686730ce219d46bb8d29045235ec29e8b0318c60cdc5b345e98cee19e42a680030ce619d47988cb51962327429e8b668b6719cc33a8ac1157210a455943e1831617c433b867902fa1534310861502160b4c10c80031e6232d465183030e2908c611883778006340a118c615214e18742d986210cea08c46af8dcd20e233448538dcd03163724344837706060f667f68d748463429c30a862104620b6c3ab8fed0c2a18742d986750bd20f646ae8d531ace0c0c2e583e08eaf185430e85b30cea35a46838dc3056637842c98757157d08c630a90a70cf6188433b817d03161e0c10c82d306de08c41e94cd185b633f41598abf060608f46ba43d985660f641818cf08bd319d466883030bd11aee0018ca306061aea3c1c6150c3a16cc00186730ce2328465c8cad1e621e0c65a4077a0ba01da690c7b70e0203da3bcc21919e90da63bd877907a61dfc1b48da28ef7138c3bd82b31ac9340e6818ca887b319d41598cfb1a0e33541ec46bb800619d46508c990d7632e268cc6730ce235ec1148d058d122c1a668cd7f0c3a18546b985b319a2170458b4d038432364a67fc0971ffd1e26310861505b6000c3398675194232646548f310f1133e66ef86790cee15346e986730cea0c0c3bf8b670a7a34fa67bc21905a533a604b834099cb371404b8d3499bf000c64e80971961330e661825f04ba3562661ccc31add08c62718d9e828b08c400781b7028a357c2718d6499b3031c37bc7db0ded335666a8d0699af121c2fe42739ff209cc6b54ccb8c2a18741e785b31af633446654cd58b9633c2668cd7f0b32354a665c6711afe354c678868905662c62664c6210c2a081410682d49987098c6a94cbba00a1b3a635c0851f621b92620c35d165130f6122899287a71cf41e94b8986ba0f4a3cac2e905a51e2618182b315711e0e344859918d51dfe33986710cea0c0c3448b6e8ef319cc33a8dbf1af6377c7a4830319d2372238ac6730ce219d45b78b670a2e2d6237fd02d01091be612e8fe08ddf021481780f28d770acc2f4c5cb158108d6384872f0f1208d22f0c46f0bf9169e193867b0cee19d46c381811a660dc4223c35d166110d624285fc846b0c0c12f806b046910ce21980091ae510ce1e78463001235d2213c25904c635521f0c58f17010f662cc8b8086f71aec6d943779b9a187430a86710cea16cc8388b84867b024423485931a41))))) (q (q (q (ReplayFast.packedGroup 6 0x13c01781a900e61b743fe86e7010a11940c08cb48353000c1228756833f405c029887b19f61b0c66a412d80de060c0018ca520fa326464e804f06ba04b464b809f0222061c65a8465010a1b9437487fb0fd61c4c37e819f01e203cc157851107a504b60018ca3194a056c64a82450b923e6a090c09f022203c202cc00300b208341078ca681eb00cc00a4059801205ec02c407580ea33d2040c003194d01660018d031fda0162038c08107a5016630686770012060c310861505b6016410c81210cf60854152836f01ea04a409980708253185430e85ab025a04ec11381830c3e02b40c381a900ca13641f88129206e368a0d4c6790c1a187c1f084b901d101c6096813b044e060c30a861f00ce105c26d8d970ce619c403884810a7204a42e58da2825b00ec33d86791a7104a66658d7280e30f4c66a842900e20acc6a985cb1ad1048600480590be2086410a8fed01eb19ec33b836f0012060c310861505b6330c6cb861d0c4207341e9818300be04ec113867900de10ac21684291ada33d403a807108aa114c0ad80391aae06dc7f0872b0f6e1bb435e80f5021e019c1d28023013a00540908cdb00663492090d0b91b3103d63768701010a03c404f8cdb012e339a040c42919ea01c403ac2b31aad01c61b48ac880bf013c0288cee80b304ec1138183000632846578c9904c60acc0148cb90b961d5a014c06f00a2000c33a85f11962337c22d80850dd21fac393802903f606c40db8241194500a633883dc8013000c00480291936084468940298012000c02c80290012017c03880750422082c6cb8181060619cc33a8d811b3e138c4c982431a8901d6038830300be00a4004800300ea02041048ca68103000c65286730cea06a464f407580063cea038c3350011017e004820f000608346534029805200240018059995208446c940298cee19ec02c83710012405c0018029195e362469a8d7501020d7418187090bee00e4361812101e900a602c90190012016433b867b06e200a480b8273204619c436181290bda017c038830320b60804108820b07a604b40fa812100ea0224695808b197d022604a8089198d048603d8483024107d6231842b0b4d04b60298d94824319cc30a86710c3e01ec090848506ed01d604286e50ff61b6c03a8d43198e00c4124807280eb330482240719ad634a42198d73012a014c56b405f8ce217b423786770cf60dc480b86750da601c40c7820107a6138c02f80751a760c0c1ae8b3108522c8c24181208253016407a4029a02e000c33986751946329464e8029060604a41ae86c316622ca407a8cad08522c8c65b848308a22c841fc8caa80b3002400181f50012000c096822900b2002480b9023041e08d21bbc4db0a7108d680b86b30006183430e86751972328c23385cb0606219c11a87fd0dce1f5c0428cdf03160ddc65685e7196e162c6648f2d037632ac2c18c9f0af62df21bbc4670006179c2c78cb68453002400181f5001219c402c85ed0b161b0c2f89017204619cc1148d751b8a33946dd8dcb04be014c22e83fd010a1b9437487fb0fd61e443be847f1a820f7a114c0090ce217b42c586c30be2405c811820f0006328c66f8cb1195a32dc12f845b00a60dfc1fe905480b30024001805903eb083c654412d841e32ba02cc00900b2083c3bc40598012405c2f8820f0006328c18185e8801301640c080590012346c03782292032345407a8d131a1a344468f8db90006326c213812d042e342c0fa808b197a00e40338417214d07d60d9837680b3002468680511a3601bc1148d15084e344433d867706e2342404a80591a46119c56b4059812a34541ae8d0d00a2089c02c842b17120abc357405980de02540288ad6801308a402c8da903ea40640c0800886ef01441bb40099b5e138c6c980031952183430e8675025a085c07a83e11b4a161c22380090482105c00c8066888f351c6c186731ade090c4fc857b1b610f8601f8f2683eb016411490191b26360c69780951ab2095c0288003195219c433a82171a8e06cc2f6858b03ea1c8c3fd873704e2090c86b43778ce20f741a043698ce216cc1968aea8353090c4c940598452016480c414580a207d2094c0030cea32e46518c9d0b960c0c22340599fda08a431086150ce217b42c580591abe35d4094817d03020b6c67e83e11b9104a66ba81b700a2362469a835d012a40e202cc6710bda08a4310861d0c2a19dc094817d03020b6c0a281a90f1200e42fe85af082e019c0d3805907a506a60c0817d0b16109c6a98d7b19e2014427180a505661cf40d481f8828b08a40a286bb1b150516310861505b6000c3398ca31ad6354c6bd8cf109c60acc1bb897d042e3302094c6710bda162c114842700d619ec310861d0c2a19dc33a83710252062c16d83d30da605141818369007217f42d7841700ce043c38a872f1a4e41ac677835d202a013c598873f08563f8a397c30300d601440db904f0e561c9c3db87eb0dda1cc411b842b010a02548878cea8e2b109c6aa8cf3222201448278ff521d90da600186751942329464e8c9906ba0acc55741458316109c6b58d531a5233c4028835d012a0acc35740298006328c0148ca4825319dc33d822906e21c543698369060617f40a287831aca138c09443698cee19ec11483711aa605141b447098ce619d45948671166a) (ReplayFast.packedGroup 6 0x123c7cb87ae8f6b1aa47f847b18f7a1efc3b487f10966180433247a9832e15123cbc797053d1e9e07282a68f3f15942b180228f2f180c33247918c5a1a123c7c1910a951e2686883608f0f12142a3478581ce0aaa3c1c0db06e51dfe0f282368efb0edc156477b864e0d823bcc8350ba622ca3bbc27d06191dce18f87718a021a123b3d0e90ec31ebc3afc7f10cc91d5e073837289d7123c275475189fe0da21a1c30306851d2e1ed8cbb00b51d0e28381788a9f128c1b345498a9e19f42a4473f8c5206fc011856303d51cf625184fb0a4e0d9a2d1c1690d09167e2cf85a30c511cde3188684871f0e3c1c686288e6b01b412f90fa8e670c9411b472f8a0a114a219c2b3013e10cc7fa80f08e570e241e347278c2e08d2391c287046d1c7e329869d0a560dda38ccf8d06bd1ade35b90608be717cc34247158a121a12389c303027d1af60da82330d7a076a386c49b0ea90176012805c8e1309f41834701853a3ed43b5835e8dff03cc79f847e8dfb0e0c1e346d580420f2225ec6d5097a067237cc67f0bf91bc606881dd00451bb63348ffa8dd303cc88681408dcf0e0c1f946e589721d02044c66901111b8e1bc83da8dbf120c2fe46dd87663c7c7ab442d88663fd421646d7a0521b5a36dc60d06c10e261c483870c511b4e02b8fef08591b1e34c8f348d871d343a046c184aa090c0da907704651afe3508f368d7b19b439846bb8b9214fa16cc08b05b11ae6837807285b340d403942d185a2186c16c434180a20d0235ac26521190cf612b833c8d67014c35f407580a201d2358c06d21d51abe05090aa8d5b0974832405b809a016a02bc04d00ad0176026805c827f01ac09f41f380a207ca119c06d04650506035814087b7014c1ed407380d201ca218c06f086107de02881f683f301440fc40f7809e03da079c04f01e510be037842e825b18ac09646978fe61f9a34ac7f30f4d1a4e3f987848cdf1fcc3a8447d8fd611f2336c7eb0e3d19a63fd8ccc888f1fec223460d8ee61dc2304c7730ebd17a63b9874a81371f0c04d45c98f861f022d9c7c30f61169e3e187a88b131f0c3cf40378fc200da2c3c7e10f9116163f087868973200c25c45838ece1f7a27cc7670fa113de3b387b889eb1d9c3cb44f38ece1dda278c7b70fb913063db87ce897f1f6c3da44bd8fb61c6222ac7fd08a912ee3f4860889731f8c304409b8de2026a01bc6c7006d0056360801488ff1ae400a447d8d6a005222ac6b10029111e35680148867014437c442d814a03c602780f0885723bc7a344278c963dca1fec6711fa10f7e315866e87bb18ac79e43d98c5a1612154c63105510aae31882aa87a719c434a43138cea0c4a1bdc6710d250dde338869686e718bc25d436d8ce613ca1b5c67309e90da633984f686cf19cc27843358c5a162218cc62d0b0d0c4631784c0860b18bc25e42ad8c5e12e2153c62f097d0a9631882a684e718c415642378c620a9211ac62b0cd908c633a8318845319d418842278ce613e2014c425005107ee3258fa283eb0e2c1f541a9800632ca0cfc003195d066e0018cb682e301ac118416f82e21a0c0b7412d8c9a19a2094c06b0606029413181b7046e1bfc39a40898f2211f2042c7330e1901de33e868306d901d613183031fc20d0c39387eb0ec101c61b9867f06d500a60048185001200a47f9405f8a2e27a202cc7670f1d00a600486150c4242a47f68219005100be241845280530abc0148227005e002433a8367031a05fc1348327000619cc64e8f3119462efc5b6830506be1dac3ff874320f60b7c49d86f5152500a67f6800902fe08640018ca1194609742e58029197100be00491030006086464c4009805e365c004817b005e364c0048059005e0204037813b0c4218540c182d5044e19dc33d836d07a610ac02f9017041609cc03882731b0234b4027809506ba40847ef407180de060c6758cf3025a0d740cf405f801204ec3108615030600bc16a82270cee016433d836d07a610ac040806f0cea017c03a842700e201dc0c380891b0204a469690070cea02541ae8fdf010a2abc374822b0fd6338437e81208253188430a8009030600bc16a86790c3e056c7f6845508ae0f8406c812909b2429c1c18f228113060c6758cf3012a446a017c0590012060c001802f195e36a46c48cfd0422085c213804f1abe353415981b303e61cac3db86e30112055466780f580d2022c126803100e502260048059005e000c65782111abe085c6a681b31b52109c0c18cfd009e0acc0f987230ff61cdc310861505b6362409d82270cf619dc33a83711a6a02541ae8aaf04de08ac1ec402f805e084410b817b0306017c037867100ee35646978d831b62351c12b80950366061c6d78d010682162c2c885ed06f501de33b867b06e2060c02f86210c2a0b6c037813b044e109c1e9842b085a10a409680771a56349c69282b31ac6447439587b70dda1af4042808b0dbe027c07a4077884e060c02f807702b6066a03bc0891fda01dc1ae8cc11fbd01de6638d431ad609240188076833706a404a835d010a3f7c37287fb1fda1c4c0cd811119ba090c67041a980be35546718d43222206cc7fb8120825b060c6758cf319da02541ae8fdf0486445a017c0030cf619dc6548ca5005e09641b88fed025900be037815302aa060c0018ca51932423c64a8c9704b2)) (q (ReplayFast.packedGroup 6 0x33e634e8cf89997029466544ed892613b266bc6a719ad1abe08b86ae9a3713f47934ca7864a329a652c3211949343e1988f908faf14043eb4121809e0482008c06b00de346c03680111a1d3c2e34f8f0a9b3f0a246cf42e181b20b826a0c69b1a8133ce17c8cf29e6b010c0f54f33887a10ec24e8385054d3cc64328f2980d601b43bb489780de224c78388969e4f05447184f25851e0b4a791c6191ee53c2e1a683d29b3f0c7411443cb8156005c00f83cb1b3e0f22781c6250b5d3bde14e860709611ace144831d0625001e00386b29deb14c464f4ea58d3a0dda751c48d09993a7628183729cff190c31c863f192138fe32d865907dd0d061a08f449b5f381c1a0c3411b5d1ae601386b89c6312741b64e2f8c520e24716c56900451ae604386b89bd306ec1024de19b56198a3c5c42f0f1605026efc509054d377624784b09bb7123c4f446cd8d9a1a2a6eac0950ddd37162478dc49ba7084c1ec47a38c721e8c2644057811e015a6e8c65b05b5373e28587fc9b9b3d5c25ec623054d015e08a84bd00ad1c0e29084f70e0507ce0d981f29b9708ac7844dc98d92199a6e3c7a10bd20a8a6e2c6c90961370e0bf80089b6b36d47734dbf87f61004775434187fe100477d41b7836e0d026dec25d20c136ee40090bc833f41e47be40298052067a6dcc151051e0c4a6dbd0c1060136d62038ef09b671fbc7da8f7c9b5f3bb42048ef09b5712e43f64da98d9219826d3c56107b13696311861709b535a63188d689b471aa46a145b19f6a0a8a2d6c5b10c2e16b26cfc5090ff9366634d86849b2b1a6c3c84d93822a38ba459c49b0a1222ca6c8c6350d15363e3548f5e9b1b0cb47dd4d1d86fe10ba3a5c32b060d004e68e8666800f004c003874a9b1706440974d71863e35c26c4c0c3096d361e17d86be8e0309ec3804d85864e0b6a2d1c6490b45360e0888de89b03360408a81171c59360671881131c7d35fe6bf8ea31d3a163c7524d7f9afe3bd42c88ef69aff164c2cc8f029afb1a3c35dc6bb101135e61988f911aef0d7c6b9c60d101535c6280815102e535be7da829e9adb073c134821c9ad70c743424d69864a3c726b3c2fb0d8d359619782b69ac315842d74d5f9ed61eea6aec48d1ab63db47b14d5b818632ca359c6b3028935667c683609aaf188c31381cc999f06cc13281448f1b1f0c07446e18072019a21cc38508711ac6050814087a719541e9407384b6022c82c400f8862179c278878c800b0c0c1228073027e00140078cce80e71c3c80d91070dc21ac400380729aab0c7c78e4ccf84aa333a6a9c0a501ed354602790b09a9f0e4c31441c3838608ea6a6c0a502221ba235bc5990b961ada689cd130bcd352e0cb87898f12199a6a4c3930875351e0d28d349a8b04ec1844d438cea0c6c3424d418bd619441bd4d3f8c6e198269ec49b1a77196c3144d3987e6107a69bc65b09b1341630086031a0934d6283854c85c30b8465e4cff8caa0d3467f43cd89460d9c1e684dc9a6715847ab4bb987b23d5c0258bb89a63196c26b40d5851a03541554d2f80463c3406983729a5b14542724d2b87520eec0114d2986620d82692cead1c42091475c4d239ed6132a1fec65107f912062408550897712ec2c484b09a43176c3464d1f83ca0f6268ec7ef1f6a0c0268cc0c31a2b430414f4d1389e242c2688c3371e3134363f78fb52189342e24784b29a0f191c7bd4d058966340e14f8d018bd21e8267fc69f06ed33ee31d8cfa99fb3dc440346cb8d960ae267dc2b90cca1b2e36587f899f314ac2a54cf78a2a139a67ac697100d33ce32682358d4a08d2678c04500f533be7da8253054507260e481cb0c5133b628887ad0f7a1502674c43b088213fc64f4ce784c64162672cef90a7a39fa671c63d0d1933861b08cdf8ed61db47da87f11e15337601e8066900320043f64cdb8b723c0475085991de133561f180228faf128c3eb4cd38a0e126c3ab42bd8f123c3a15ac2b50c060af2667c245199d334602380e8999f01cc86a90e4999b1a8c34245a38d323dca0b5c16b0b451ae602b86b90da11bbe02786ee999704fc88680f29993012c0114cc78c9a330e3518f729983159c65fc6590c5132f61438325054932ee7b4876c99730cdc7e34cb7900a156c3f24cb58f323c4c3454cb3891a12ca656c48d195932c628b851d195f15042e48808995b1474259879d100d32ae283854a99530bdc1ee4ca781b20a92652c0e105de0a92651c5030559328631a90ca993f128c1b64c9d87663d5a64dcf57072a12c264cc3b7192f0ab464ac6231ead1d5624e8754988318ac62043cd87160fb21e2c3c500360f32620c6a10d0930f6022844f17730e141e34b899ee6185c1ec4b359eae185c7b94b038a2a150256dc4fd093a0dca56bc1ad103d13b628d84ec958b12344f4c7690961263624e82a692770cb418548ef85de09ca459c3bd054d21ee32d82d490cf1aa413b85f6906b0edc188481f8d4e121c2a8480384f60cc415c43878c460f647ab804b070e0f1a3ffc5030ffb126c1b947fb877a0c623f9c75b1ed20c023f5c65b02060b523f4c50f06d91f9e35386848fc70c9c18947e18a021f5a3efc7690a2e1f763de853e8fb7196c08184d88faf05441b647d19eb219923e7c56500451f2633f85f48f87142c15647c18a2a13a23dcc06508451ede035806f09d6) (ReplayFast.packedGroup 6 0x410488a843ca083324488a9040a28b313c2eb89f0a287036c1885141974217644d7513f98121764503513d877a3d5a89dc5d7135d34f633a8d3ca27315947ab4c3b8a2a30ea820c5092082110289bc3310a3944d628a8d0ea26719642b48628a263146c28a8c48952318d45298a991522237c897c515032e4462896c1c3045144ae2848079077e11620adc15b054d44a611d8316a24f09ec68a51258c5e14246d1512388e614fa820c02100364102890c69b1aa9373606d8dcc9f4b065c7d2511f8a120ef464b511d8176410a69ec28f1a79446e28d8c42a233432433251159a363242889c56503be0f626d7c665039e36ba883c3611ae63e4283bc5d115cd38be32c8e2e9a07011c1534c9199223ffc68147e39f7604ec3f14d039a0641dc61585d713c541de6488fff20ed3e867d0823aa0ef340c83b51058926276287dc6c50cc53f662e989e49a5b3fec21f45fb8bb609a42fd470186621c02681cd031a5a0c7c7ec4d2d992210f2681cc91222632447ff90fb1a5a324468150bf818612ca681c6a7220e340c4e950658186410a696d0fb19223ffc6964fa18aca3e82696c425217e440c88a910520ca18d469685150b661eb440487bd222f1a2c847853ea22b27f42eb8c66a17f42fc880911520c2175c7fc8a1aa22b175c4fe50bf8cfa319c64590bf1ff231d287dd0fb1922444e350862b087a355633a8d54a1f732447ff8c9121f6441c3538d0320cd43ee6488fff21f544462868da2a21f174c4b14ce183223382885c5dd0c7a1a2a87ec27b0fca3eca605c201181543ee648842521f6442c87e8ff90b9e428a886c5d313fd442e2e785d313f144260618d04a20f121421e51059436175c6445103991644062eb8a1ca1ff175455050fd8b9e429287dc5cf21f3174c5094d038a0a151a3c0cd03096d13062608780a1ef145c34550f187aa16e487850f58ba625e2878c6650fea161c2cd477b83221dea859c5cf2165438e13d8645097141d62eb896a992341d48718c909f97156c2ee8fca986f174c61b50ef975643b62e989a48f9f0cd41ec83c10f9d324664890eba1d641dc2eb8c2aa1d7277c836c5cf13c5407680e8c36992341d4871906c8b4f17242d385890c7e3242872d087049e0d7a648c48d0a2e3242871c31f09fe05441b686230c4e3d3c1898319089e43760bf8174a1b318947a750d79926174c50f50d59552174c4b650d38aa6073c1ec4f6d9eda32ca866c5d317ad430e3268fa2a18325bc2e98aaaa17318947ab506da0da41d427f8675217242fc18f8c410bae286a85fc67519120c7c62050b9a0da41d427f85cf0cea0c7c62090a4a16f075c825d04b1e1d42d613d90c2a167174c4d5506da14241b483a507b8cea41ea836c4ff02a20db4313831f062605fc8368172a0f70c7c0a8907aa157340c6ad50a7890a1532852c5d31421428e2e98a02a143425484fc96b2137175c550509983220d9284bc4830be942562e790938ba6259a4afc95f0ba629ea847c46f0bb617d2846c2690bf1422e0eb908784f60a726a7c61b1eed0e461c88d4ea10b17644b550838ba2174c4ea5081839e369a83fc1d7054541f62e985d112b941ee1b686110d0941de2e785d313bd178613485e0a0eb4174838d06713a5302e32c8f2493a7302c2eb85d513a5302e50785d9181541b605d8d04a0d7286c2ec8c10a0cf17442e785d3139d419663a90618bae281a7f3c96b0bb229b269fc5b51a7d34166828fe69fc30cc47f0505f8ba229c282ecffb0875416e2ee868c9f33145c7cc5057873a3d4a829c675051e33027f8cff1155541462ea8a6c8db71b6c405504f960e3c3c638504d891e3782825c27b1f6d412678682aca08f0c0414f827b1579410e6d78664a0833c341568373070a40fe0698022a05b1424816503d819e008a7acc5411eb2198261dc517187540e60a5836ca06f14241df87a6a06b1d6c819c6350ebd40be19482bc9e831a647a0502d877a0ab2814c33105791f763d687dca04f02ec18042a184f60a82666c62b199940962528022a04743d433250218186432a80ec5cf185d406632083310d19405e31d8662a02b08042d650139eae0e4e1c98440a0231214807c6a70be93f662868fd89bc3156c31b8de09f073e0c38447878a0a1a9c3c35009865a42f47ba8708a007072c1204fff88823fee1c983851ead072e0e581bd07b13fe631a87611a593fde7c2868c9fe70ecc6994ff1866228c27b7c55b1edd3fbe0e783189fcf19943f78fb51e771da479d4fe5839e0e5418c4fe39f6e199a7f0c7451ef93f7e2e78aa29abb14446ae4c158a2a145c60a4daf8b621fba696c48f1a59324625884c907ee14fa1a0c3411b5d2ff66388c9117fa316c1ea85111ddd3f6633a83551fb13f762e78bc29fb71eac3dd4fd98d360ddc30586849fab12347b84fd18eee3e0c8624801900219927e5c3d50b353f1e2ad85dd0b993ec613e855b09713e860de83189f370e6c7a94f9781d6132a7bdcda909613dc631c8fca9b6736cc7874f6d8f4217a47be4f5f878211627a3c5b918e5371e6e384b69e8b01940984f418c920dda79ec337215e436c3464f3b9f4212ca793cf0f1465003e233800e8d6f095435b400584b2001265cc64119711bc60f186f09d47128c3ed407380d201ca673c05119cd0d0e12f83429b7f18e47514db59b7e36d269ec62f1a79))) (q (q (ReplayFast.packedGroup 6 0x12c41ca84e8888b0c7c33a8a7f08891a964ad85d314c511160ac8fe7063e0a240ad81491f410be607181e9055508d63ef8f5282b3056c18f829b14de32dc352915502b2054428082352252459400c801d1ede03a211ac50102a20c7c313861b052e0da411a82f90876006c074908282b30a6c5378cb71f9a0562173c39708e63e246ee415985ce0a6c5378cb70d4a45548bc862d063e301c0968539208217647bd8d4313e2353c0ac813b0fba11146724c078ba20b9a5ffc63f0a2e445a48fc2f70f690b9e0ad829b14de32dc8bc8fcd0d4a4554173862d063e3d8c5ff8ae9180e350c6a7815f02b204b448f818305f204ca7b7c2f907b93d8e3529155063e353c09d81fb05ce30247bd90d9227e174c67b848f0c8209ec7b789d09abb124c2888f62996f32dc2d18a6e923f300c6ae891e996f29bc18f8675196e46062808c40a2ff34ac7ab4cb794de07ec33a831f14de3104286917f22f2056c7d58c091ef6436489f85d10ba61454247827b0c82268c4e88cb71a1d45fe8bc8a6f02b60c7c33a8c410a1a3eac6048f7b21b2450489f848f0a2a09ec3208d0f100a3ed43f290d3210d45f61dd8318a157030c8554d4f9a9e072a8bdc26d04d61baa8bccf5f14de45de18f867514ff14346204a6f8ec2056c53781510a020c7c53f8fa10c4e41741b44fa19f420c5a84cc6651a2a1fe405d860d213205ca8bac3971ea529fe53f8f5703960ea431390b988760da23b0ca6f0ec23f9a14ac1cb21720a5414b8d2a8ec329bc3b0906aa2d307fc2d74f6582063d923b0ca6f0ec23dea7f2c20b083d1d8653791691ebe1d848ab8fe48ec33f94247831f051e1d846048515039604ec67b87af0f5a1e743de84b1089214fa3b0c28f063e1d8460485151ff217040e58d9102762014609c7ad19ed1d861478c130c6a072c09d8760a2e7143c1bb51718cb20f9c2d7516f85ea04e28b6c19706c93f9689f863b1fc93f2631d8fc8a2d7143c6a0516982b6436289fd13f22bf17642e889849fcb123c13d86650fde3ed43b487e5053a37742a98fe4a27f2ba4886c5d312ed3f267e48ddc9eb73d6c33250d9a1b217642e889e2a1b32ffc2e989c69fcf41f47f3508380f605da82fc9c50b7228627d0cfa10476006401083c69fb300fc10e4ddb9bb63dea65fc62d0ac232fa3b0c76119ed3dee86c85d10ba6272a67bc48f19ed3d7e8af913e8d6f079c19a44679d9a3b5423386b69e4f14c43eb4ef38a1a3652301c6070c063dea64bc50d00f23d7a63dc50d003601e41e08348989344346364bf19b9212d2548c27b0c760ada537c31f1452052453f83d91e9e189c30d83c1075a29ba53fc6250aca44a2538c5330fad29be3168675221618a2534cfd9186928a618f8149217128965f88c8318fe312463d83d50bba3bca46ccefb1d0214f477e46b79daa3b1c74a8eb71d521adc76648d78c6a18ec31b8b1889d33d5c214c5650ac645720adc675063e142c6208c9707860ebc18f815b0512039c15581e122b9056e64b8675063e142c2148d9502b510a6285849d02a2420c1b4415b82b6325c1e183b7075e0ef4285862d1b4613a4214849b1f0e289453488d711b245b2512c62d0cea369c32b81bf22b9236646b847320d6236429f87bf0fe23c9c7df8a9091b3289482f85151452236444b8a4c944b2aac28a8a9291af29bc53888d7144a291c44bc197205110a664b83af0786442c21444e9992e0f0c1d7828f0852126c32d889722b910a618f815b192e0edc1de8a69085204ec0e5d12903960c5a214d16722d245b4239916b14fe2a1c21484e8a2db17644ad516b8fba17644b15169a0fa29b23eed0e90a221f727edc1e5055513a629f8fdb09d1459e8b38a950a222a2a8b3c5170a2a29fa534ca690ba22a6a8b2c31f225205dc00c807aa2c70c7c189817f02e5457618f910b004605348945157863e05248a6415b8cea0c7c2858d9502b53b7e73e8edf0a7a3b8a885c295052e008a22bc63b0c722b321a4c44108ad0c561a483149ecb0a3c1a98655225a0b6a114c2291eca18a20adc50b02b612740a88369055a420e1de8385087540ee31a8d14912f18b433a82950aca18a20add157112e30241de815a981330242e885d313ad302650e85d91825225e604850b063e19d464b83bd075e0edc1e18897188241aa44bc50b0c5a18d444b85d10ba6272c28a8da3134619943f68f132216343c4e8915d12ed225e31a850b1b46450433287ef0fda1fdc3d68f131ed6172486c86350a2a1a2c29f8d0f1f7615041338461012e065c44b903b0bb211cc4e0503b923e3e1c60148978986124c87488970996013c81d506ba10641aa35dc5170d7636428a1c50b2285458632c82010ac216aa64bc50b192d43664fe85d9180d3e9e24586071f4d2ebe28b8bae82b7142c18f84571eae0cd4311862502b63d3a6bbcd770d1942e67ab90d9066930268ab90b91812457e2e985d113994576147862d0cea158432c8d3d0c523c34101915b87d616ba85cc29b2171302614d8a07181242e61de90b90a160c7c3168675077a115c03c8f57066a188c30b8f4f029a1cfa8abc31f22ae061c8acc18d0629455e14d9040a2ab18b46aa5153a0320cc46bb5151876e34ca7d3cfa7054d453e05d819102e5453614783530625452e3b58364a2933ed48a3c24f210d30262ec8c08a22b18d431d8b1ca083) (ReplayFast.packedGroup 6 0x27e42478ff8a1270a3c14486272126142c8338897206e036c8ac910aa127424c2e989df1302284c4f689f9091a3fe67fc85c520f9367e6cf85210966113c0a690a520c23e1c85985d3142627e44658635225d225e85985d31302284c44b88caa14b367c29084b3089e053418f8a710ba6277c50989f9091e18d4793c5152291367e29084b3089e053418f8d9f20c2174c50989ed13f2017c31a914c9b3f1484259844f029a0c7c6cf85d313be284c4f689f9091a18d402f91489b3f05342278521063e05442808313064e174c4ef8a1313da32b48a78cb08a43053418a862f2242419a259c14d089e304c852444f8a4212cc2e78d9f22ee43e4227850b051e184c0a68f271b4644543328ce50bae1fb44fe89af130a44d678991349e4f12cc2e78613029a43f2227c50b051e09e4313831f02a20da422780bb1a2a18e431d91151e4e2bfa6cfd17709660a3c6cf85cf062a445413c84dd0cca1fbc7da87691f9a0a74836857d1bb945de259828920e945ae2ea89d69e6716ec522496f92de279a227c50b054e05dc2278f32a2d3195c3148e2d8ace38b2017c3b1005d45962b491689b0b3dac78984930a36132c34780eb1b0912ce2598520a2c732844ee515987560a9a880c63f01da343c779c79b099512ce2598d9f063e173c779910122b145760d58572a203145431a91010cc945668ac85150c6a0c7c2eb89af0cca1fdc3f185c9091e15047e681971f0e233a8acc5150c6a0c7c2eb89f1229b124c8a44ef38b9e0534779862f0bae43f450e51498fc61992896c48f0fc71fbc3f687ad1e261f8c2735103812e31aa880c6a90fda1fdc78985c91f7615041938191219d431e3b4877ea0eb173c83a48018c6a200285dc50b1b4542662418fc4a0671aa48634d238a3a40cc4034c919a461fb2259c4b320c241b2259c4b320da0dae18f81510a024564648836a8dcb075c13d86e4a0c3127451444b3a0c2367c77984b31f99418618f80e70556142c0f181dd1f433c341b94f4f83ba078c01144b386fa1acc83643e58cb208042b383e50b5d0df631a831f02a20c4c7a78327055602ec33287ef0fda1da478984b306fa3eea7c9cf4f02a60a924b7ca01091e25bc83e89889f13173c8804ef3862a05346724d9f9826053487c8a1099ef09ec32086968ae70bd43da44dd8c4e28a2252c51519ee42ec7c8437d8a1e122c3f04315829a15cc78b831f06fa052418a437da20615cc0a6912d06fa283c25289671f4227e424784dd22ae260226ecf0f20fa1fbc2ad85c50f5a28348b584e4894b053418f8ef305120c7c4c08f0f0fde1da43d68d9f13f2123c83084b313da02ec32982ab1e9e04ec7c984dd0a1e12926cfc289063e05447938f4f1f1227b21bed103029a15cc896831f1b3e44fc8a485d3154222a44558c67065e455c589432f891e341405f80c50c763c3c13d907d0fde1fe48388fb50ed21eb4306850d210e377412781d106fa0d941af909908fa0664197813b20b2144c7c95149863e05442808f27229a174c5508c4f162618e4787827b0fde452484c513f8ba62f326cfc14d0c62174c87e44dd9e9a367a252c2890c6219d40c481dd03c64574252838f09b944b64ef85d318553bce1a986551de5440e2b98c13029a284650885d3191141861448cb321d202ec09d8f4f05553e261558f65817632ca2b9cf891e4e0c7c7e6910321f2175c2b9912d1a0a030c830848f0b9e0ff44678a151eca155483e89848ae70d4c8969061091e173c4c2827b20fa15cc2b78fe2a25b173c4b55117831a3502881c631029a173c87ec69b13a543ce2eb90f2a1f3175c60990f38b9e286a834c09920d13bce16f8ef2a147173c586507d8c7643f2836c5d720c3173c4fe4f899f9a3e2460985d70b9e25ac50d89f122ae18e424689850cca09ec3f78fb50fca15cc8434fa1a0e21a6c6aa86131f413f362eb906c9f43054418f835506253e26318814d0d363dee6aa90709edf3dac3f64f638c82191c6254f218d860a7a78bd0a318e914862e79060897f1bac25f85209de70a3c8968f248dcb191c37290869a9f09ec061829e99cb173c8814cb792ce174c5504cafa1f2322a4e9cd5513a5329e657868e98270534603d17720e12ffe17d866a80bf145402f4baf9a1e3e14843492d8a2a145c4964a6f8a2a2eba514c151063e45643f047df9f1e32ec14f47dd872211023d7c19711951eae0a891628ecf02ec25b46c785e61b1a3b0c5110a8113a60b98175008203a2114c21507b1072e33a8228829b19d418f814d0a0213a40a68151063e0a240e544e9988229ba0accf170cc9053618f8675029a3bcc0ac415f8c721d9a0acc15f02b23f9a0afc675063e05346ca82890396057c7ed444587aa3bc20adc0b7021905360ad865f0ec20534222442985120a561788ca682b711140ac842902b6053454d415b888a13a4214906b1ef611140ad8159063e1a84096814d155629ec54382950276304c3bfc7bd100a2ffa214c445085213a61d98a28885341ac0ac907d063e0a24274414d863e0a2417c8429052a3d5c0a683d889d30bcc3bf414d829a43ca222c4450ec213a418f82890396053417c84291eae0f641d68f208d67145431a875f0f5e201c67b8fbb02760c9c35944e99ebe056c86c831f02b611143b082891f4204ec7bd848f09d21e643d58cf7181113a618f828905f2)) (q (ReplayFast.packedGroup 6 0x3ed455790af218a288a557ca3520962aba5cbcb971725469e19a87cf0896053c3e48174a34b0ca451951a38b5a3d840fa50f9829e43e269dc4a31a7539360258f5688f33b8c7268e9f1cd211e475951a185120a928cfc16f030604c2832c901129e238c4688c1d84563f4249bca8d183a419449b4a8982ea05e454480ad030a01240048ea1870a008a3e8c6350fa139062868e33891217d26c9cdf11c66364c6f340f3813e03ca6f8cdf11bda045c7204df18222044c6f84b6387da136a544c021030a003600680088e8b1d1414e4a25891e12ea3b2c76b0eda3ed43f88f9f16c62894862851715110d0e05087130eca0d0a3b1ce811c0e3afc72787631d412e2e3208802963f2e2c1948b1ea33b0cb41b0519b886e114a866d0cd136142e67718eb31d3e39a472682b300e9413e1fc8e0298731404255814f21711b0e84386c310052ff629c8bfc91b33bc446c8e4f098e2f923cec7f10f3a19948278ddd1871466624485fc8d9718d43658f9e96731b347cf8edd1a1a2ce26e3c65922ce18a256ccac315b135fe532904b15c12ab65568dc718712dde0aa813095630cb45584b6396ee145c5b14b9794de35fc5cb400f8b96003a61fcc3f065a2ce28cbc5d317f537161c1919096df0ca41158b1c960f235c33187ef232e2f043038b0704963712567cb6f159d465e8cb85d31925465e33387ef0ed212c461b505f85ae02dc3144a1fa0be287a8cac3d90c4a158c2b282ab23270344011519185160a340114b33864a0ebc59951678522459a856c0452159463e0c5813699970c0c665518d84fa12ea4b7ca1f143a28642ad896ea31703f40975189894644124faca0b140214444fa46899e023b943448efca2cf0a4c01151598bda17e20acc63502b13b768b38a5e987f29bc5c9433d9dba37fc75d8e9b067a3b6a5e9ceb51dca0c0c735414b82960da219ec06f06792e0e3f787ed1f6a1da47898ab90d1a29148a790c51bba2ca2348c68b0d2218f45c1832d17a51b3631a86cc8c0318042584b3381ce035256ccb33066e2b62610c517187d305660a91588c07199430187ef0ed212dc61085111835461e85482d2a30b008c0d0814702e5318e196868f21b60c2a06ac0d505560a2c01146039902309c63e8c631906180c8265183828e032c0d0816ea29b0ea431683f31a56424e32d84a7052618a255cc68d15721a2a830c50b1a5d1f9e28387e69fc706840bc4dd1831a14e40c58dd097fb2ff46414ab9a0320cb455d851515713f0632d8fc09b8b199c8498dc51fc5344608182d0967703641394b399676146c59c4ab7865a0cc455b4b6fa17a418478c4b078eb21da45838ddd15ee3c245ab4b07960e3c245b74acfa29a42f43f787691bba2b3c6888b2897832f6c5ea8b9b175a2f046e28fbea2f30cb418351778652240a8accc170a363072496c92d126e146c497493d927a144449a514f964a0cdc5654ac386620cb4561514d95963444592512f8cce1fbc7da8769225e12dc1808a7ca29306340c582d0a26b12345ac512f96ca3d4c5ab51158cde201a830d0610fde0cb43b48ab51bba2ae2666c5071999444605780b10c513e660618f98a20b14041b350fd963e2b842dc8b1885cf2c845948b2305ce2c92523cd0d217929165278a45149a291c524851505cd43e6255836ca17718dc62a50a594460cdc51a4fe39fc629f2849cfe3152941861988f189f270c7c7c982369ff305347bdc5071ee31a9c2428f268a9306942a44f618cae16aa672c15106d10cbe197862f19ca0532793c1a50aa13c5e1c183ee9b0b088466e821a99cb1a9c7bd4c898c7e3612514c2170261274e28d8a288d670bb43da432f8b9e0cbc309814d0d4e274a1aac0ed1c8d0cbe8388355065e173c7e687370d660534353831f090a339431a85d712d627f4810848f0cca233c3f181ad1911367e2878d0e9913143c69a4737829a1a9c18f85070cea1cda609cf4f046d301e198835e94e3023c02d4a2989263d8248fc6c51e1d14ae2958d40912f201c80c46db835e247a359c14d0d4e141c294907a8a4335cc34644dd86621b6c80c44b38c96330a1aac31f06aa0524189437d863e141c33a8ccc86d7123c882432f980e43ca18ac50b06e50536227814d1e2e0534609844f0966322418a862f0a164184633832f051e2c4c31d866521fa368c3f68c8b226a2f32197c14d089e12cc18a906118ce142c3178c1319120dac6278f87128e0cbc64586350a2a19946d187f71f4a2f321b5c14d089e12cc18a906118ce304c644831f0c721444249832f2292322a197c14d09660c5431790fc862b0534609844f0966322418f83151856322c31a836b065e2c4c1478a7118ce123c793432f829a304c22784b319120c5464586351856283c45488ab063e0cba1b5c14d1826113c2598c89062a322c31a8c2b063e313c246851706d60a3c1be914918cd0df61b5828f0966113c0a68c2b189e123418a8c8b1826322418f81510a020c4c1938cb1229e3dc21b5c14d1826113c2598c89062a322c31a8c2b141e22a4455831f16260cbe1b58c670d662a84810832f128e45745e6436b8966113c0a68315191630ac6098c891452189c1be836a8967053425985210c261372290d0a50c5e42ec25944dda222419a259c4b3089e05342908d9f05120a3c26e90931ff23e1c44b4ff98ba642544ef89811426) (q (ReplayFast.packedGroup 6 0x8c1ec8125024e12ac0a78751187a2e5a093c67f013a110c22081270a7204cc0b48ed11d9a398c23284e302821c4402c842f06fe0fac7634169842634bc2fe4133819602cc0ab8026824f19fc065918308a205a42fe82150426462a092c0071772444c1d680230196143409284ab029e1d4461e8176824b001c5dc9113075a008c06583d9029a08fc3c18d2d1ffe049417480fb151204d41f7820b042a17b423341258a72032c04e850d06b204cc0bb817308a210cc09381251bf63b047548ed11d9a398c767804d012611e6232873488670d640878b7708f204d47608ea91c8e38dc10584331d2911e61ac8539039e084c10482170bf211e42ed83eb0682456c59c8c619afe2ff259ccb3918412dde30c861b017104ce06580b316ee04cc0aa8c6096ef085c5bb8c609a5b001c5dc9113075a0f6469680229a5f11448c14d2d9a5a068407e80cb026534b610b81a101fa032c0984c618a1a3f8a5dcc3c10d6d2e5e8c18ea08f07143431683230d5209dc78f86850bfa3d5c228844b0f052a2632c820122b51cfe2b183af1ead10f619181af0f6900167148eb31d7a39a4771808b00090e1e76e8d05182908d65cb8cdb17522f1411a8bb284530cd41ec8563078d001e1c3800683770ebc1e18087a2264182003c0070376021a003d1130c5a001c28581bb233219dc1e18f0d04520cd47ab82a70c4a185c069873e87870f0c35b41bb83760e1e6d381df1a6608a61148006837746ec11e81bb070e15940ef81fd052207321c3c1bb087a001c1e183af207e0e1a3c1cdc315110e1e0dd843d070e1a9c6788d80887b0cd47ab8207042646d21c3c1bb237608f400383af078610f41c380d322ce1e0c0114a2985a2081c1ec89038c4a185c16a43878786142c1c347838aca077c0fe81cc8453142c1e183af1a5d06ee0dd81df03ce001c28582290da33d5c3118563207e0a9a21ec5ed1c650e1e03d90e1210508a600383af0376077c0f39060837709dc003833507b20f0c3118565040a03a40a5c2fd00ce087a074c50b0f05001e0a58d33000e021c074413f96923a12074c14b1a66001c89840a18196008a043c6a71fa5009e5148132800f052c7ab86170c4a0cd41038213230e052c7ab861d0c5a46ec89c86b71a660cd40e7856304d209dc0dd87e7045201ec1098207042a08fc01380e9187234b41f68006804f0d641c381571d8a37ec7698ea91c3e3b0471b8e63010e009c203805b0606028409f900b0da10e1e0b7818312050b9e07f82d68453052c35b83350426085413b8f570ac6073c8dd9139177206ee8d582e68297052c35382290bee06ec37e85ec8377052c35382290bfa42b42fb91bb20ba3d441c3862d087a31841f08c1d06b20bf40048221044606ec2c082990bda16943144c1d864606bc3a1443d82961a9c11485fd215a17dc2ed91bb0a0e3d441c3862d087a06b433d854b0a1e307405d8049078e00842b1829907b218a40e7863318121a2c4028fb505463f9a60ec1ad0d4e3072395c50f0a9508a60a58f510e5633c41148c610d4e3602114c2e91bca0f1c2b18229177137960d6803f009203fc097472b99e2052c3538f510e5608541098bb918c236060d28c1d8a0e37925dcc6a70a0e06b409b8aaf8316152a481c16f1b0204ec8328aaf120625444698c1d11c92abe7cf87ef0ff22abc306835f180e239e19688e68e5733c413b814b0c5a369c1ec861d0c4a185c2b2872b040a00fc024821f17720bf26edc7ef1bb643625dcc1ad233d19e632d810309b5052e0a586790dfa44c233cc14b0dfa19e48dd8cf1047a2ee237ecda70ac208045c181e70df92ee672081e70b0208541038213078e2ee41c180079da63b1c7548e1f1bf63b3474a84630802164c043825d000d390631683d90c3a189430b872b009217b424487c921c205da0a5ce41237619e48e0858117720e1c8df81cf029547063168da707b2187431286170aca1cac01f8205043946fe35491989c8319e41c391bb04ee39040e785811772052e0a582e692c7061c1b442e7981241ac7cf82e712c61fbc5a48fb5218a3f9a720c67919e209dc3168da707b2187431286170aca1cac102803f0092087c2f682fd1fc638ce24487c88cf319f48cc86790cfa39040f38581040e0f1c1c18e330bda2e0e32c85ae8cf346ec8df85010cf219f431691c1078e158c1ec81cf18122e0c2ed8e3297073d441e3802105321cac319839520d62e0c7cf51c183ce39066d385ed0cfa39028dfc67d237b09dc8cc51bb8c5a46e68d8814ca36f040409b4b3387862cca8dac6250c2e461a898c48922b1318602480e8984344c46108c60a35730e40114bdb8bda17d258fcb1f17b542ee0bf816e887b06b43f381750ce6061421e4b298aca0f62522c0fd01710b9e5228f9f0fde3ed48628b2b165214541734e7f9cfe42ea7fbc0db035a37968d5854a9b070cb47fb90c48a4f149c64f4d819b0237bc6c18de4a36717444d1443d887a00228d8c675063e1f9a8d7c0db15b546b65c285b9168546ae0c3816e9d4f090c1af4b498bb2174c5a449639f3e1fb478987ef1f6a3a1419690c51f76259428a89629d0b266c2e8898e9d07090c3844e1b8bb2174c5d041798cfe05e270ac18d0625384633f85f6849b09347538e1b04923a12126ce110486093470a4e119c22091474151a986620cb44b84aaf8eb2) (ReplayFast.packedGroup 6 0x1ef41b2896f8bc2151249bcb71066e2c2246cc1a7069601c23c5c3210f151eae13b86a91b4e3f4a3cec1d521890b7616e8fac8f170b743914387870e3e7a361c6410d851e0e2cc85911d911d963208cfd1f211d8e0268d168ea313f471847358d3e1c4e19187118c5e3e02385c1151c851b4619391728d8b1a6c1bb46b38c7236da32ec63f19fa1472189c627062512b625682da8c0735cc8ce452784fe351204cc7f90c1a1fdc2e481990a8602641b244e3813e125c26544d58a021eaa269c151098f0c7c18944ad864e200223cc27d061111a609d90ae88cf1d6418344658a120ab2221c191223110ce28a912c885f09f425c43ed89fa1a121d0c69b07a50e4e13f8329056d0e1e56287ee867b189416d4303897a0c6217cc11101e50b361928b3a858f0c8435942c38a023392017c509005d0ace19282f884bf19c46ca423589f6149a0c7c50121f1059618e91a08297013c8154143890a10ea094c25119de452a07cc5030aa103de34e80f9034a03da07cd15f01f100ee01d8066824f445c1fe41259eae444c69540f9890a2ba207bc5070aa102de34e86710d0902ce2b08d1e813b01940818134811b38dc6fd81131c8d009e28a8f90800b0014007c32503ca0f6431282f923290016003850d1ee2001c5dc850d222600141de86d0800b009c003814d0f062ee42869113000a34cc19a8f570c4a185c2b1823f07da003c01190f9029e062c2f6808d031a05a2046c2fd06b23b147698ea91d8e3b041fc8e63060604a459f8b430bba3b52007c0070a1a00146998f570ac60fb40a69113047e185c3128623066a009c3c18bb9088615b41a48023011a051c80986e1016e073c0598539013a003c7628dfb1d8e3b447668e63005a0de42718141074213cc388400f820a003a05bcdb51c02413c703400f8412084c15785390dc2073c0b480b9064e17b405d8165001e1d8c07b892d182a30843b28635219624dc7c78a6e816714e417e83591d8a3b4c7608dfb1da2101c61f8c60811b444c7ab856300460fb40838da4800b009c003814d0f062ee42869113075a008c04686230ac2160400290f9029e0da461e81810bda469a02fc1091b490016059823f0c2e18943118023016e0fbc0a383930a72027422180051d8e3b447668e6308d20dfc271878a800b041429c8395088602e405d8005064e0b0c033821d04d205fc2f6800f00be11bc07c8bfd024e44ba07ccc210c6a1994362823480bf0d0402f400f9d663a7c12e800e80bf14e446c80f7070e3082002c0bb0a720b6c106915908a2093400289f51842017c8b189f681ef049c5fe40b7816604245b140b3840a052a046d113029a009c059823f000e14348898bb90f060eb401184ab029e0da42258c3d21f2027405b80f7151207d404640f78a6643e205bc3d9013a0fb4046818d020a17b409285f8811b0bf41ac8ecf1cc63aa470f8ec71d821174035871304be02340299000816b042416b40b3829a444c11f842f07b2001c5dc8783004e0eb4011809d0c5a02dc2c580b30a722a2417e83591cc63aa47688ec10e261c2c8488dbd1d2a081c1058fff1d6e37ec766804d012211e2059c4a70cae03dc08480b505fa02ca07bc4a70986110426c818d0302002466e86292222459c6c982fd1cc63aa47238ccb1d8102de889800717721e0c01383ad004618b415980f7016e02d408280f881ef001c1d682b307de14e40a69113085e0f645dc8783004e008c04e83950a1a18b407b91670286186430f84ad02d2063c109820720bd063e0bf85ed1c2205ca0b4c2d504120b6a0a1c53907b218b405c80bb028633740d48629059a0b1c74a8ed31c8e3b447638dfb0b26131c2008be6828714e4889823f07b2073c3168fff001218a43198143041205a485c8aad024e180a0b4d113047e14e47ff81690287398c7548e471da23b1c7608ecd09c6050a0b4c5ed042e08240928539039e110c34485f902d2063c19e846f187e1d9460a8c21032208d42dc8ca1233a2daa07bc2fd01ee391c76884c71d8d0ace0a69113047e10bc0038bb90f06009c1d68023013a110c31684a70566042405a844105fa0d640048ecd1cc63aa476086290e26134c26a87111da23b1c02c846509c63472159c4a70986027407b865b16c503de889823f05fa0d647318ea91c8e3b04389870b206203dc15982051d2904a617e8359040a398c7548ec11c8e04a474a442fa226001c5dc83ad028e008a093ca1f232e174c2dc8c8e824b084c51440f985fa1974059cd9d0c51009e003850d004e0ef46e64027800e2ee488981251eae188c3128563085e04947ab85630c4a188c88980071772008c06580f901963d5c2b1850d06920cd40598155004d04960038bb922260eb409286230c4a049c217c0230196053c07cc0f90171049e00381250b020eb43e78d2f024d05de07d82d6824f001c0928581075a1f3c06585610c4a188c1ca814d0f0605dc05c80eb01f603f41f7842f0f92176c093896f17fa2f0473f8b070f3a43f48d6875b04fe33ec5b78f08824f14e41ac812711ae3e7c3668159159e1fbc3f68c15187e16e43b48f131bba2ae45de442f8f9e032c5dc850d222646120bbc007024a16041d681470f9d05a60078eb304be3b8a099c20b05ad049e61090cd15863b8a007ceb31dde3bfc77e8e9f1df2164c1bf800e824b001c5dc9113075a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c0298dea8cf3126c33c43ed8c5e19cc1f64acf8a2a3642562c6390a223d724ebc63f1de61a3a4eac48d0c7e147428b8ef2939f142c8244039807201ea4e6c04300f5271e006838500111cbe3ff8503009301241564307866e09fc18342718e7609c2391c2df0e45098e242872e83f3098c0fc49a38cae45941f4802292ef2f54597833715a9236604b8274904b0b94100821a90471a7c1a783768623142418848038cde1a5415c860709991e366b98d288e4f37ec08a8e468e4b37dc08a8e448e171c2c6f9426f864605d2122c24504aa09ba36bc0170dad0c2613f83088dfb01b40358e0a8daf007c1e446c9821a005c033458187160fca2b9c46d08c214fa27ac04f00a20aea24bd03108fa125407941238246110e055810c85c7030c6b741cb820604da050c72713aa02844e4863905c625740e589b50b7616e44e789d11a6615846d381cf216a25dc544873f0df9072e39389d5014227240e589a31e221fe43068443139a125c13483650322141c40f44978886335c4e64443888613d40e584970e4e275405089c9118a268c78887f90c1a1fdc2e487070fde1da4171895d07ea065c6ad8f8f06ca271c12c85730ec2272c27e82a70176047c01580910dae016a2b9c4f50886125c3118f570af2273a24bc72713aa02844e488c505c6257431c90430176030c4e383458a160c420e5c2e312ba1c9c4ea8443014227241a289cf0c5a3d5c19a86230c4a185c0e78f110fde3ed4862898f1e960d1c0e5434584ee0b8c4ae872713aa13d446280a1139216d44e88f110fde3ed424b897705ca080432c83e50442086c01e81cf22ce43141698345131d125e39389d50b6a0b8c4ae857303b2074c2b880a1139203b4171895d04f61c9c4ea8639104a208c7888cfb0fda1d3415d8263028a1c9483e8495092e11522b9c2e312ba1c9c82589d489eb110c39389d505c6257403284f5134609dc17a82210446073c2b989cf0b6a200c4e8457384ee019417a8223044234cc26d8de889eb1c9c4ea844305c6257427a89772096073c2b98335139d15ce05089c90e4e27542218065158a273478884f512ee1fb4789913713ae16d409389d089eb0b8c4ae80a113921c9c4ea844300ca3c443fc860d0fde3ed431c82e909ea273c2da89d10cb2080410f8221039e09a4862835f131e0c9c79244f585d201947ab86b722260cd431286170ac6008c0e780fb20860b5405d832719c204ba26dc2e904ee2362221c72713aa110c4e885b5139e0edc4e383950142272423dcf5308b71b24788444385c62574221872713aa116c4bb83b7139e15e4825445b88860e9c1dc86590402459c22d89cb08f6049c4eb447b8142272439389d519121fb4788445b874e0ee48b386590c5e19cc24e84fd1c5e18a41b480ad15b5110e1ca89c70142272439389d5024e0e1c4eb43e383560c8c2b940a18e4e2754050865713a216d44e7861707b2073c32d89770c660b8c85a895c815f0fa48b38fc081430284171872713aa26d42dd89cf0b722744093800681431c9c4ea8b3f13a216d431b89cf2226136c1f1845b00ca02bc4e680a108f634ac253844288f701947ab86b70c46008c221c0fd09b204c428784428143116c26d83e30e4e275459f89d10b6a273c88980a1138e0f0c81e40af80ca444c5628d2b094e03f429684d88143116c26d83e30e4e275459f89d10b6a273c88980af0d6e0282057c45b0e4e275459f89d10b6a273c05d911305c625741ca8d2b094e03f405784d9096e1e842f48f7d12ee0ba40c687ea88b7136c1f1872713aa2cfc4e886370b6a273c316911305c62574462878d138e030c5678395077634ac20a81a908b644442a991ab2372272c4c7848f2319116e20a81a91e5a444c71b8de71c76116c71a8581042645342fe86a905f9116e04983f50056016c82e86d91c7213d422d847a959f0b8c4ae88c50f1a271c061872713aa36bc19a478d85c6257439389d509360edc19a8305039e447226dc72713aa2cfc4e885b5139e444c1718acf118a2dac4e3849b076e0f0c26d830501561e32567c065083e34ac2538ace96d70b8c4ae80c30e4e34144ea4b3f87ce2cfc8384b63809607aa59fc72713aa0b8c4ae85611b4e16bc0e788038402412c4bb47278e4e272466389cd0d7e0b8c4ae82fb05d60bdc4628977134609ec2d189d706621f7c05d80c31b9e271a393c6bf05c6257439389c7091a0bec17588c512ee030c076827b0c8e200c14f89d70e82192434c874d1ed60ae436884ca8e4f1afc171895d0e4e27343518f730b461864319864f13ae3a744bb80bb100709ec17d82f7118a268c0768f2110051c9e35f82e312ba168c4eb8fab12ee09ec17d82f7118a268c07683310cb90b8e17189d50d420b8c4ea82f31e6d159e17981e50ace08dc33f872707b1159e31283d885c70b8c4bb856713a216d42dc89cf136a3cbc889839507760ea41db89c71e1e1fbc3b48ddd2356272a066d191004603341524b3b890e403a59cc2891f252c1e18e82aa959f03f426d42e3959e275432782e2959f0a1c16f8567159e27422b3c0b320e10b8e171866a87d3159c1f485ae959f18dc2da85b9139e26d40f2823705520f6419a91130d0602ec69583b7015a271c1b490cb13952b1624384229587038418243698c4635241b44aad99ea1a3a537c6732301287e3d087690c1a) (ReplayFast.packedGroup 6 0x29ec54983971b52377270ac65f0a92001c00281af15422e5c8284549890e001c2a44b978d4e141485340079c2a2e5c243848514da14bc00390fe972f141c3538b969c670ef46994e159c2a38c62d18aaa9c2b1a9c3438e15154238be5c486bf1c5e084c2fb4e2f83f617b2714c6a7090e2f6a70ac6a70baa29b42828485172d097612e8eec9c23173c89d4e0b8caa0d5c16943eb80360faa3dac17f0f691dc6339877097ff19345ff42bb81da0aea6fbc5cf13810dbe1b783769be73e3415b4deb84fe1f926f3c5311d4537966868f9e9bc72a1c52a8a411b2b0cb428e4cd5822a378a64ac62505260a448bf4c83869e339262fc3b30669311e69b8d31021233521b7c69f03020dba600c38f07d52966530839d94b20e7452d46018c02199259fc6ab1a8505d61948337173501060ba804102e502c6058902485530bc428180e106e6189c24f84a1055127de7ab856306910436146810c93d70e3c1f74937956e2b32496cc21190523ee2c784c8859b0bc416648ef8d4e3c6a46dc0e3160d1fa624d849f1511049609291130f3e34ac35b47e1a10e3e1480c4785864223ba3bec56122f91d5e1f390148e4f08048c346cb8c32189c16a425d87fe101470141b784ba06da319c7271cf1172e24d902c8b630a3c2ab455987620c4211cc3b7192a0c12042c559010a16c459f86190c3608e42ab8a8d0a36124c18f87e31f3d0216042850b0c321d5a2d8c6190cae021428585cb0ab316c40428633224e142c30c8f9c8473021459f86570c66186c30c82390ab22d6a328cc010baa310a2acc50b0ab23e7c3f78fb5218a172e3ab8a808ab3142c0e7844f15020dcc05d8db6889f0c943c24239810a186411c87c316ea08e404286510c96365422744698c3203a2227c5cf16e108e604285b1167e195c3288619184e08e407483370a1624b47c888051f6a0dcc05d80e70602236a11cc0850c32142c59f844f0b6102162d88b3f0c36186411c85010aae02145a7844f9f3e1fbc3ac87e8810b08e430c8b3f089e186c32c85b1010a155c23486170ef911a62808b71126e3e7c40087ef0a1e1d64234836c84732cfc7cf87ed1ed63c4c3f787ad0cae194429c844f0b6218cc2ac84930a36274c6c88fbb1a1e13242ed8337079e16b40a68b2b11f608e417a84e51d56172c5ba455993ee15640a68b668ab31fbc3ac83070456317a2abc31f0fc1113e32b80ef988e174c4f540858c663ecc2d88b3f0c661d642eb89dd089e09fc19b8de5091a3e7c365880102b21f943f680ef0a36155c2ac874d056e099418390af046602140a04de58cae175c4f5444f8bae113c4ca4dcd8b9e2dd2613c33704fe03b436547e9a15e0cdc09d87e910012bbe115830695cb3e7c19887f902b218342ed908d06bd2b7619381588b6319642d88de48efb3d5c1ca83868b6319443258005167e16c485e87ef0ed2196432b8af90c2e18647f98ae5184e2bbc285877c8b631964328864b0c32379c28585b116121df400245b18cb216c44bfc5d515c916c66f386590cae2be430c8dcd161216ec56e83b1060a3c4405d80e70fde28ac4bf85b09bcf196432b8af9167e185c5778f9f0fde1da46138ae51b9a37968518b089b9b19443258db59fe60012613c48d09620e541ce8f5716112cfe3288b3f153a0c946da8657189618cc30d86650fde1da47ed80bb01ce32cc6134b3f8ca21964587827b0c6636d433287ef1f6a420414e47e1967e1f826e1c27b05c61fbc7884db58ca236be63b8c818b9e32026cac3b7000934761d583048e230c7c33a871091e7189430b82d28dc7025437148e791ce3474198833711e50dc6191837082f319f40bc4d93830a42ea226c44d00f6006c21d42dd86420b72583c289160d1b8e12d9058859711741fb86e2838b071416582049993110421d84ff06d909060e182308393072412047638812117c3b1409381261d8a260c38919910f6e26083da9b03164c0a244c1898216f26bfc0ff05a906de03681b69ae71fcc23c43ff9ae638041ff8ee89ae70fdc1fd8e049a93352446585d9123935be2eb916a9a93175c462c5d51189351624d84d89a5f2e9c1968b509a3f25cc68f85d71a5925de4bb8b8506522c62696cb15179e0ca45bf4d1f8bae2afe55f8ad3066e2cb255fc331065a2af24d9c97706620cb455f4973933e25cc4c583371365267e8d489890652267a68ec8e722ee244a473c8e711e12c7e3938e7695b32b6458f4d179e1e2c52568cad1066e2caa67ec53319dd33d60858d3699df140481c4ce58d362daa670c50d08a51c8604a86c08def1bdc3904ccb8316323e0c380b891cf239c474497f945625fc0eb8b0895770cb41988aba95630cc45584b5795ee2d5c1948bac96cb2d945808329176d0aa67a782a898c3123486384b0987f104c7ab4ad78a0e2b5a61ec20104412ff67878f751e111e363c68d0e8b53186c31285a897cf08746d382048ff7186c781472d89f21cb22d7c2010b5e189416942998042007c14c44bd8a120ef425e87fa8a430cb4290919c978318fc076833106be200c3b641b9836606e414e4bbd8c7641e48434b97830215420d5c1ab22dd0276174809c92870cc43b2493d82021362496c92d127a250a5b7c65905b51b5613e822b06190bb617690328033006436a4b6b8ca614dc1bb4b3f830e385256dc9ad17a208ac597404d809a)) (q (ReplayFast.packedGroup 6 0x44ca209c6a1212d0ffe38180f2875f104c24442cf834e01c2095c2cf071d00ee095803a8597011c0118cd103d60ebc4e7425d9e2209f46d5423987fe0974773415d8c2e189430e89ea819f03940698e2c818f0ecc2294097928e175c4674035819e08e2003c0970d3600d40ae8aa9000e2a6c0638a5505962a1c31c8f110fee17244b790228597057455480071536025c01a82cb0a1e15043df87f10cca18dc36542cb800e2a6c04b8653018e29540ae8aa90d3600d46a08377154a0c9c31b86650fee1fe42e4860d0a8a17841b14097800e2a6c55582cb0a2a2a4c28080071536031c52a815d1552025c55582cb0a2e2a1c28a8a93006a128c1b39041148211768ce90d11f3d0b2e5558035000e2a6c2a0815d0fa22aa201ad09f018e29540038a9b032e23840ae803514f6142c06d8835000a001c54d80c714aa065c470803514f6142c06d883514c60b2c543815d1552049c552845d0fea1fb42c28f6b0dce149c1828395077a3c145364527800e2a6c245849d1f5e1444549403585962a1c06380071536057455484af006a143c2888a93031e04941658a870a4e1da40038a9b1ea60e546998aa508ba1fb47b587f50b0a031c0ae8aa9095e00d428b8aab0a7a32cc05d848d0c7229540cb88e10322298c37383d5099a10440758055026112c629f84e508de109467042cb8596001c54d80c714aa065c4708f8714f6149c3b4860b0a6e194c49e42cb89622a9422e87ed1e26001c54d80c714aa065c4708f8714f6149c3b4875902ba2aa455580970c161f6c5188ff1004e2a4c28087d70595182e2458623193512c60038a9b018e29540cb88e11f0e29ec293876902ba2aa40938d330cae025c002839507ce12c424584d68a4f057455487ef08ba2a94093860a88bb057455486370cc90576350815d1fcd0f3628b8d7c86fb0ca42a441bf865a32c20aed09f02ba0ecc59a415da2aa290431580071536031c52a845d11c2065c50f837d0c9a0574555832d06c21dbc2e486db0a8a143c28a846f1526325c33984a3220a063c7fd8023037e1f3a0aed11f14f6143409383cd152631ec6ee83950a1a097c7ab86230c4a05744fb879f02c2041c05c43cd8c9a14c47a0818907990576286816d02ba3bd44fb437d800e2a6c0638a5511c2065c1be8e3088bb001c54d845d17fe29ec5438527072a3d4c3b48d670efe2aaa293cf570c2e3e2a22ec3bd22850fb633782b686df0b9413342cb86da149c52042678d3e0dba063c6a9000e2a6c19182670a1e031c54385170a222aac5498d4119fe14045528a3104be2a842aa86450a0229bc1f6907b155229ec520848d04fe36ac69f426784ce2a1c063c0c712d60c8c165845d2135138e2f58f0a88bb197c22e80048597421484c8a6c84cf0c8c140832704ce2aa4165845d92d63f9c2eb850d04be2a82165c8011555099e003814d14820c8c54d8f771f5645743248a3111c22aac076826685030c8c35481a3219d04868648f10818f3de4554403594f62a1c2468639000e2a6c425884d14aa199488c87ef0fda1fdc0cb81990ed21d347b585c919663d4c26584c909c614fc01a8379018e11743799005203e111c33482cb024207bc1408d648dcf16e4365c1271549025e2878aab0c6a025a301c6711b31108621186e7084111a62458f970d950df652a8007153629043018de2813f0c8c35483ec812f1e2400384c30a72025c54d88e11556027c5548fa30c32186c3278a3101da099c2ab8a4084cf0cdc13f865c813f001c54d8aab013e0df452a409f800e2a6c55586a91045025e08780070f12130c29c8a9b1556212c42684691f462aa46918f110d9a1fbc3f687f704ce1da47b585c9235e29ec2468387223232cc29f85730996027c01a809719b21baa234c7891556185c2348a7b1782361c5544bc1800e2a6c425884d1a460e1c78886cd22320e543f787f704ce3d5c3b485c90b4e2a8482b853f0ae6440a3c4c78911c22a1c5ff8bc11551037e06f83b906092f065e08a550f1223845438aab12d6175c7f38aa11a263fc41748c909a27197c0038a9b155635f4237800519e70ecc3dc4c91864e0cb43f5828f14812f063c488e1150e001c54d8aab0d5233cc5e04789950e1e243548aab000e2a6c7bc8bc19552208e7cf86cd0fee176c2e48f7e8f13001c54d8aab14aa065c1be882315510df60cb837d0f11208e5558fab14623fc48834789832e3e7c36687f70bb617242fc846f0a85033e1db80cf01be1c7e3cf8f568db7065c2a04203840607322a4c27f1a0d11166488660816f0bec1ef4007816e001c2d18aa8800f001c05b8d41154a152453186a7104616e42a586db150e0fc422246db82fe1c7a1bec269204502de05b8e15155102de05b8d8711c102de6d48a6d0a92344c1be8a410f12295405b8aa906461b6a3c4caab065a1e245528e1515522aac31e854914c61a9c6638a871f560f5451880ed1782200c13488071a4217da70acda914da152432f8d13800a43fa3c4c58b0a921e242598aa88f132aac1968a631096213432f863510020564002866508da2a843fc85bb0c1a1e2486f819304b6344a6d4c0070f0d208e2a48a63000e140c28284fb14f629b454983971bba16243fb8fbf154a3504305cf9f155502de70a80071b520c8c05b860b104536a600385490f0e29b45318d41154a16e431b850309f6) (ReplayFast.packedGroup 6 0x19640bf80ff05ae04bc06b91668db31b645e4814d1bca2caa36cc9f704021e6c0a68de5164d13e6174820101fe0b4202ec52700ba442454b8a8314a2065c090850f0a2e3504551437988b62ec202ec58b07ea017449f8931102a242c7888639091a1fbc3f687691ed63d4c09389491b72145c6d28333099202641bc405d8b160fd42de84f90db21f2c806820105d2019461e821f04d2073c0938d7100ba1e565518a970f362a0a02ec06505d20f941fa82010cb2162c1578cdf064e07e43ca8df500ba459a6b8cbc317621e6c5e7457b8af237922b8c48d1e2207143f742e7850e0b9a23ec51b1b1902f605e845c838b3ed413e90c50ae21f92060c48d018618e478887ef0ed215ea05ecf110ff218343f68f130fde3ed431c8db7218a363419690df038a030405e81d30a3e1a34371849508f91dee3bd8d708af715ec821441f9e221fbc3b488f2838b43142b8842e825707f40e28023074e04ac20f49d58b0210723cdc48d0a2e19643cd48f38aee3d4a3d3c50b0c4e459c1dc87a68f371e6c31288f305ae0c9c07589d48f3718d432c8b830b560f3c2ed84c90f3636422b7c27d091a15ba70ac51717e937e628582010cb216ac6fbc623019e0dca2bdc57b096920d628d86391e263dac6c8858f106932ee5518c2f129234345bf4c718cb2122c311862717060b6c1e780eb099905de14981768e4f431465d90de8b1b0a3c263818305b5157e0a78c708a4f196414382df0e4d11fe3178673093a149c18283b907620e9c8d544498c6e1b347ad9119070e17942f18449220503c62c6855f0aba36fc23f8f3f01e137ce1938c9a823b3c443fb87070c720f941008197204609a410e805500c604748b380eb16dd37be49891091831337e66f835e9bc744fc4d54797832e1e5c1b080bb01861db461787f10a163c443fe8c508fd70a3c64d84c70fd6319409d815f189936e64a48d2302b224c42ed87569b57176c0ac478b8bc631aa16ec28705ba1e2c05582d69b5308048b84da58a2e1b323c5cf4f0f15367e80c85fb180d1e3e12d85d7208909be0d6826e85db0c8417645518f1e40a2137c6a7090a14142a8404184de010403d4bfb835a1d0c47789cc9643140464f4ae18b9e2fea55fc50f172d2ac6076865c8fd3039c28587e886e31aac0d78370836f0cdc13f863517b23c3c81787ef0fda1fe465c87590e9a18342368307056e437c04a81b682eb2ac40ba8ac680af00ac02b4175956205d45904ab1957e0ca45588ae09b3339246ff81151cf93566147818b030e090612082da8fd32e441b9470b8e1639b2365c1870d951cd633887348d9706141bb436f86460dba2a5c329032e35642a4417982f2364c1bb445181ce2f021a2c6230fd10bbe28586cb01b606b41a285510a960114228818705dd068e0d1837088b7116c6ad40e18c6203820a4c0bb029205ca6c0c6390ebd1a7634e8f269afb19541ab8ea48adf15bc2bb84ba86df19541b74bf98ba62fe26b3c48f1e2214443f787f70ed21eb42e48ddd072a12c26b2c4ab1a7f175c6fb43d38d3619c46b4436f869a0dba1bdc65507a606341bd4d3b827a3ff24e2cae1216e2712696cf950a89348607191929a27073c6f24d0d818636da680c48d1bd5113e073844f0c4e0c1267fcdef1bfa14f46fc4cd981ce0c124c6c4fd131932f666186191d39329631691b099370c7c6dc4c9184f619041989019100a201c26e8fb50cde1bd415c4bf5832e04824dec1970a8519f613d90aa863b0ca47538f0885df01ec0b740e1863a23ba06fc0e1194a189c1b985090cfa0bbc74e83211922037c8de44ab97ea174c4de40df81be03341d384aa99230a2c65240918326408c048811e945709fc13e8a2a95870d5c6724a5984fa3ed486290d30fc91bc600f8bc10de21c8a1cbca5914ee0e5c53547898c721e22235cf0d054d0de61bc805308d64152254c673095112ae7868ac2895318a425584a9004531ee2888ed098e312ac05c41b3836636025ffd11b18ed2fbe68686608e2b18bc38a4bd99e1e3c5480c47839dae1e0c74b4bc783020dda5e0c2df19792e46313849f09423d3c2274b6b8c3618942d54a11a1e628425a1c5d70baa028259acdf306c12c066808d0a8cf3126c1568f2b0cf12afe5588b42955705fc5b54a93865a2a4a368c7bd0ed6065c3688f8e9553111c38e81da954b14544b546d18da21502550c55306312a6e7f08f7d03221d042a58f131b3d2a4e1b090d121792a1e5c885bb177529ee0da81b31d2129be24d8ca280b70fd402d4a6d83221caa3cbc3610ed61db47da87f10f2d298e7de8d0a94430cc41968a2094ab46945214a418eb20c32184c329061128c649285cf1251238681a88e0943f2f3c4fbc5cf17b127ae7ee8bc693a71c1c2e4811f0812151235ec2550d7925be7968da492d70cb4400493d957e34b2470c32d08f1212e30d86131095213630d884b8c42189c0e448358926146c2644823866e14723edc3371f211f4631c84930a2219847b784c88f1318ec31a8b008eff173c5f7472f984231c232bc19708b9091631f90f68117022c122432f8ada0cba0aec60f02b90fa632b83e88bc3197c2f046fd80d21bf2381c49b0e5d1bce19291948d233644348446188c241a2373c63921e11b2e2838ff68cd318fc4e9461d89fe466a305c6731a75178631a8e7e8903141424045278522))) (q (q (ReplayFast.packedGroup 6 0x188c67a4075800608042ed807502b20c9c057810382162dba057c0030bb61b342878159064e189c08182c11a6d01d60308003008e08041d780632212065c05e812f015e18bc10082af051e21340c68181030e39547378e7d00ea39ca097c58b0402000c1f48061075e011c031819703ee442405e812f043d07de26182af001a042c0bf818519d6349c6848d631aa63fd40fb421f893618bc32c859f09ad04be0018061008e018c88480bd093608041f4812f22cd012e0258fd8825f40dc83841038402042c1684061800608041f387570ff617ac03080af8a5a14cc6e840619b52188c1f38d30808f080432c810305d202bc6888061043e05fc023812e86973ccc528411d946e16ec51e405d922a16ec498400387fa01740018507023a1a9c1a585db034a0f3c1fe811d07cb32bc2dd8ae0879f1cac366434b840219647eb8b6b08590b761348434823b0ff402e80030183141c0d2881e80bb0b9413b8825187a017426d8cdc80bb00f417282010cb20f9416e80c103d5000e1008659000601741e7811d058a0d2c1bc43cf8a4e033a1bcca5f0b762a5a162ca5d0b762a0a06bca5b0b7629da067ca650b762a8a02ec00300ba033c29380d7149d047614382df230d035e100834b1495033e02e80030a4e295a02ec00301ae01742938a8080bb000c06780d707ca017432c82010a4e2a5c53a8f9f1bf21e9c3f685db1912056408e8df31519035e02e8003019e0b1406b852714e637e41bc85db15b9035e06b80ce858b0f94001865904020ba40bb8065043e3d3c85040cf80060b14067852715150b162938a9c819f000c162805d1e221fdc2e483e50cb2149c53e88e50c5e1e9c0cb8761152a19cc24e847f019e18a2162c3e50cb20804174817700ca087c7a78fdf000d00965e185bb1725000e00180251762173c5da4025804a000c4f580d784020d2a012ca1f0007035c02e8025058a0f3c0018c430b762f92001cf9f0fee1c1c31a847d0b7624540018bde88fb3e7c3fb87070c6a30640018930879f08041a583cf0b761dfa1e7c05d18460d14317850b06e602ec06786b31512414c5b8434b9f3e1fb47b58f130c6a348c1228517064e0d2a162c025075e0b1462885bb17d10ebe63b85bb17e50b1606b80251e221fdc383863900ba02f40318003832e0d14317850b06e602ec0678d15023e2a2413c8003198102f65f185bb185d018e4a485bb1235009601280d700ba196410080630c6a3e7c3fc860d017a0c9c162815906c20d7c2ed819104d240542d585f90c46120c1d78417043a073c82180bb1be20c14518411d82b20cb46e640bd80ba080432c858d023a02f41bc8c1716b637e41968daa86f3080432c858d1f3e1fb478983e506f237e43d385db16de05643668acf03060cb4287875116b10de64908657169902f610086590b1a3e7c3f68f6b1e2618d41f28379017a37e43d385db16de32240ac86cd03060cb4287875116cd02f64428b4f1246221c05e43798402091428b834b8bb640545b583cf16de03ac267411d80ba04745ae8c4305cf195c498411d8b160fd42de87cd20163e7c3f68f13023a2dc447086b308fa1ac208ecd23048a34bc2ed8df880c7035c031832703f232041738f110ff218347c7811c83f331dc3cb8948823b173c4a8406380c60f9406b865904021e9c2c6800d023a07e4173c5cf18b107e6285862f0cb218e478887ed1ed631c431480cf054e0ec45a1411d98ee25246288b7f023a3c4413e81cf1f6d018e02e901c804b0f9432c8201004a0c9c03181f881af035c0dc42bf973616ec5e741b99c22378a06bc0d70d9d0176100865900ba0b9413b8825187a00f4060852703d50306148807386960b4a02ec12700ba01cc06081b905be3ccc15f40c180e6017417380c11f3e1fbc3b483790b7624146ad8b8e86f30de448540c181822f3a039c05d00e606e416f80070b9e0afe5518a9714c22a0c7cf85a70fed06e602e82010cb206e4143918683731f2c2dd879480e7017417382010cb203fc7cf87f90c1a01cc0dc8327057e05641af85db213a10b62d585ad0c1e30020dcc0ff0c6a15dc0dc858d083d06e625781b91bdd107e49f8d0d16e106e67cf87f72212169c48b407385ce03fc7cf87f90c1a1fbc7da82010b160abc74a8051037207dc848841f064e07e40ac880106be1b8423680731c3d107e17380ff1f3e1fb47b582010cb216bc1688c0b1d820f3c0758601065a36fc5ae40ff883e44244a440c1922603045db405d80ba0b9c07f82df0aee41d220fd109083e24d2173c4f90696049c06b82e709f20ba410086d90b761f2c2168b93171e1e6c5cd47cb94be29943cd8a5c8db3035c17382e9040235c4367879485cf0ba4100865905cd1b3e27c842d85d2366c1008e951b3a19640bb810f055e0c9c0fc80611c5a2a245c1838f03120a3c42581851c8e3aa42168e628c03442420f89350af623e22bbd109083e175c46440ff81fe0ff61ab83fc81ff149c02e80d7040203fc2bb86d903ae230422d89a681ff01741f282010cb2009419380ff187a018e0319167215103fe13480fe83f3080461e821f04d2073c66f402584023a541f283f50cb2162c1578ec105a60b440fc9167201a0094031817d0d9e37ec5388e7881af0f9410082e900ca035c27c45779496293c3cd8a5681ff0d7c3b5876d0ed21fc42bb860081af) (ReplayFast.packedGroup 6 0x4be31b85b90206000c32f890b10f221dc5d38bb108b6145c52882df06ea26ac5968bc10ebe02ec3df8807195a150429f86910bb20ce40ca878a812703a408581390c6e16e408182af021e0ba40a1809317ee2f3c6178c5100ca12341708aa30cca34143f687f9017603147b5860d077214e4634851102be026426586d31bf9024e0a180e9021604e41d7809318323c4469187ed064e20d41694093851e0ba409c86370b7203a4170809314c22a0c0328379064e131c64d813b02be2a3a049c31f051e0ba431b8d050cca02ec06287f70ff2172430683b90a7230ec09788010d9a3d6c8968beb112a064419985e308de024c0328cfe87731dec64d43af851e0ba431b85b902062e545d38bb100ca0de419384c7193604ec0af8bba86eb123428b863702ca02ec6c08cb3100e1e641228f6b11f5050e08780e9021604e41578375075e050c1708aa2875f0abc07481390216043c1ba8143075e0b8453b43af85d204e431b85b901d20b8451e8a6115060cb403283798a2e12344eb8cad194e02ec0758d8a828718dc0a18b7f116222bc6178c5104fa34142468f1101e3031405f87ef0fda1f947b580f082870afc5a88b5d0a2e12340a18da486eb042c09c85b901d2040c43c8bcf10ee2e9c5d885170891071614786650fee1fe42e4860d038a24940cb8f8f16060c9c169cc9b183d071618f91091a0a02ec26a84331271042e0a684c3027218dc2dc80e90206042c5b88c77113622745e18bed18460cb40e5893f1a1a11744b58159152e064c2f285e3097e2f0405d8ca0821704e431b85b901d2040c08581c512922f3c45888af032e4464332902314261fdc2ec826d04d617242a2845f18d5071631b85b9038a0b4c1a581970cae3e7c4328b51147a1fbc3fb87f922322f043b487070b92183428c80bb096e047c2a28361005a0ccc049434b9196174c4a342d3857e2d4488488fc857f3e7c3fc860d0fde1d641968de508ba437c3848159033209862e186c0838b040c6f1410b827216e4074810303962fdc59e8b9502160b84530410b91c22a944b5813b02162faa09cc0e9000604e45bd8c8718e6040c5e581c5189a145c1308bf5128909861748d23064e1faa0e2c1c501d2000c09c8b7b190e31cc7c389450206000c5e581971f3e1fdc3fc85c90c1a3e3c5818327193631920e2c0e9000604e45bd8c8718e6040c61481c5153e0b7c0b280bb141a0b845e58635114e1de44a281971f3e1ec481191190bb21fdc2a2826d04d614644e98c6a838b44244a282e90fd60c9c6918801189a143c28a87d718c904e6074800302062f2c6438c730cae251409c82e1153d04e65e5832d11c22a94691880102763194626810b8a1e2c82074c0030b6a087c2da800301d2173c63c40e9838a03a42da80030272098408581970c6a44642eb851713dd098608581971f3e1fdc2e48b030c6a446428785d70fae27ea0e2c0e90b6a040c00181c516e62f1463e894103ef18d4196889f0ef211744b581590cca064c23687f90c1a1e3c86f41c581d216d4001821f027216d4001810b0cae175c4cc41398b6a040c00182be81d305340fb85b50006072c09c85e118aa2e141708aa70ae23c4461987ef01d2122c0e2421f8bae286209cc1f705d2072c00185b50ef2087c09c8f9f0fde1fe43ac860d05a62dcc44f8c45065a11744b58de50e12437c0ac851f03ae098483942d39f3e1fb47b587ef0ed218d42da857b16be145c69188f3064e2d4c23480e88273087c31a81f705d201940e585b500060b8454c8a3f150a365428b8805100e1da434a88f314f2036c074813902fe11a210fc635020607dc0e585b50006087c5d942bf8bae26b210fcb2f00ca0ba41708a530ade2ea4317812b81b6450c07481a9026a04e41dc86190c4e1284095817f05a5072e03282e90342072a0fbc5bb0b6a000c2eb89be8287163c3d1412f98761502085c5d71199040e08182e504ee1aa40bf832306e9040e17280af864640ca03acbff18b901ce62789ed16ba1b545414061894633f2024c3951ea5011e2858df6804b01241b940038cb2080400183e9004a0b9413b821b187a00f48b38072804b000c023820100c20094293834b00ea02bc1bc810b0bb617ac067865702b204741938102821708042d68b6b0006018429380250cb2042c0978127019d02be03080250006149c1a582010a56033c31a8f9f0fda3c4c10f85db0d1a0c9c1968103023901d646a85bb11b90096093800300c2080432c8075057e02bc03a80250006011c03081f7057e3e7c3f68f130c6a08041f486590bb61a3436683270a1e00340a18a87204205ec317849b0e0629bc8b39169079613620bdcb8d0b762e9a0a1c6a709f608d439e814302f61532012c061057e19641008003004a02be5b585ad025e02ba168c6350a2a3d6a0fbc90b0b762412012c061004a000c7cf87ed1e26176c3668acf0a1e2a1c2518cf480eb01d40fb821e858309a42fb421f800614b408541f780ea1a9c001804700c208041f485db03ee05643668327065a143c160843502060b44884821f1a5e16ec59b4103851e040a168c8f50b7623f2160c6a70be2351a0fbc0630a5a07da10fc703043d07de0fb87030f0e087e1e48a6e83ef442405e412f8a1e1344256410b8216000a03ac003040201d42d68b6b0cb2042c268818d05b5042e10080af9ec2)) (q (ReplayFast.packedGroup 6 0xc7cf87ef0fda3ed43a6800d127a056405580ad010e0472056d04b152209ec8238ccf19f61ca479f80f281572af45698a2d02be2602006c2f50019021e0db8a50801b09dc1674003800600341e1873f010d003600682df000607941438732801b00340c9800d06ae003400180ad0d3619541bb81350006003407d80ad1e9a02d4055869b04264662055c00d0d3619541bb80030ce21a1c31682af01563aa47608e370686061c7314135992a062c0b440ab99a244440558902816b077c0f38655041e0d5c149810502d102b60068357001a000c1ec86250c4602b409280b5020a049434d8655191e0dda05ac003015a317c05d8fe71a0a4362056c00d0d3619541bb80ad0316003400183d9016a189434d865505b608348cc40b58d36195409a8376815b003434d865506ee000c1ec86250c46444c5dc820f1996000c5dc9113041e00341ec869b0caa0ddc09b850f0c4a188c07d82e70ce218b405d80ad016a02ac28681c905aa097c106816d049a05dc68287b11176259436d895882ef26dc2dc89e0826f0b9409ac18b120503ee006819305d200340018135026e079c0ef8655192a0dd407d835705a904de0068379000504d6006800305d219541bc81e7026a1e7c07d81771206082c0bf8136826b0de40f391130d360ba432a862d026a083c1bd835722920dda09ac29302690dee103919886f30ba432a83d90c4a0ce61ab8d7e85cf049c00642d78ac235841c1915a85a71a6c1bd424183160b6a050ce1b014217444d741478a62153a065c0fb0196157a099c1e50e4504267a4841a816b189430b879f01560b6a006c003001a0b4c66b8487192a02d43538bda816b049432c8da70402084c05a40298052034e60785d9142902b605580ad048102d608282d6805317442e980a0801b000c1699113024a005c00683b71e1a034c182400d80060b4c092810500060b4c05a8029024a007c64a800d02660e5419c80bb002e01ec0a38d9301722ddc311816907b1003600182d30052049400f801722263254316865b0212129c1738c47031a17b4006816905b6424c19a820d12de17e219cc3330fde3e7c60442e7992a0494084887b002e129c889818d188d04ce19a8d39042e04ca0d4c1cf067104ce7ab83351a72185c099402985a6000c0928017222602d464a862d1a6619646d38561040245846d48395095206a421c8d610bb630fc0148cbf09160b9c60443759a561c7a19cc3391fce43646f280c3169222fa19cc63520863f9a199c769096e4362014c677005217f20d4c4150416358209ac0fb05ae082c0d4911102690bbe7cf87ef13d24362173cf9f0d9a1fbc4f48c14816b32541d98ff3193a317c2418617024a3384211841b042e082c05a858085c3053c05c42d380060a9e32f800484bb37ec71b81171cf1083e011879f03f30eb47ab41c5866a0eb43e741938a5e35f20afcf9f0ff218343f78759065a379474190de82731a9c1774003800641c207fca130bb23032078c9ab0bb22e72001cf7b000502465e585b91729000e001809101e204e46b281930122000c07881391aca03fc6398c75184618dc2ad815f1886455c0e2848d16e2097454b41398b763d1a078c091000604e40788193829a2b0c0a1d0710ce21a6c2858483005e0ec438a86df225608f42c08459083a05b410a820f054e355c23540f18272024415780ff028618dc0af9157038a064c6278c2b115222ac5be8007091a3c447ea845b04fa03c20e2c6550ce218c416f8287064a1bc43918c131c160774260838f1fc9064e0c99066832b123421741938122057c07f86550d360d5c1bb85350ba627b44ef8d6713f1057e5618090828703fc001812a8273000c6b2812f8b7616e4095cc850ba62832085c5db074103fe2da8003012503a62ea85cf181d024e2eb85cf1429024608180e9027218dc049809118ee2f0c2288a9701fe24fc0858c431e221fbc3f687f90eb220d43068c5d093a16c45b8832d1bca117486f81590e12064c2ee86c08217142c0a687fd16e202ec19683010e8231d4789905a81ff03a40488093027216e45f6862f00060ba4032812a8123024c09c863701d2040c0488bcf01fe25240cb86650fde1fdc7da85c90a16114455181f9064e042c628876118d2127464d8b7f1f3a0c02085c50b029a1ff48138b7e81ff03a4048809305d23e1c62891af0a7231ec6344091829a03fc04980e9021602440a1815f08a204ba0afc5171e220afc3fb8fa511f9024608580ff012604e431b80e90a161ff40738091025f237432b8a3c81230afc332886511fa1fdc3fc87fd032e1c1c2e4860d01763e3c08f809120860ccc2a0854500561d8a085c0ff012604e431b80e902062cb40858bb1025e1144528412f8a2e242c31b827d1f3e36943f787ed0b1e04847da8f6b0dea133a085c50b0ffa02ec0738db714a103fe0498f8705d203a48d7853918763b42049c1390c6e03a4081810b012631dc5e18c431e221fb4789883518ba04bc64d832701fd04be31b8b71065a03fe34685dd18e9024e08580e9012604bc61780ff18a23c4455187ef17821da47b2412f812603a40858139025e057c4928e151831057e07481390216024c097863702be07140ca851705a62fd446e42d385be0dd20cac9311506065c16f8b391cf1057e0a185170ebe1efc40386db1b2a23f20a1c2e716b9) (q (ReplayFast.packedGroup 6 0xf8c24182ee8743000c49e85b513650e3e58585b516110dee19890190bba1644548800686f30de42da8cae86f3024c64340bd817a2c52177c00305dd0d0e03282f505490b66006909920e10a9613b82231bd2088208ec00d023a45440f04273a096293a0eec62d1b1d05ee5d183291695038e07181e303ba0a9208ec11d0182003208ec12702f609cc6998da7072a073c0f2811d181109ce0bd9070806300c416c40e3864a1ccc13980e323210a961928d2123220a92199c0bb066505ee1a18127001a120c7f9814d000604bc177817b143d0bbe17781b88687426400640ad8cea02b2177cae5025d042608489a483c30244838417b9e1e41c43f684831e2605e413485f90bb640647c480bc82f33c3c3fc860d180e0d7c05e85d712e505de001812f825e26042e78984825f174c2eb8b1282132c945778baa80ef418c03b409189060ec40178755021100360068091064a0a54069c65f0a1a07146b24091801a003c048404b8c7218ec57e400d801a0a54069911f0095034e0068d648053078406985d113a22e7c0558b46801b012c048800d0b720f0c8898f0d005240b402540918b7216ec006812a809702440258675029a0c7c28386a70f223592048c5b90b76012c33a800d01221a9c283831f0f2204aa048c14d0097012c0488f7b0529024604885b9001a05ea048c04b025e197c0bb809102f2001212fc6a7090a14bc6a341798d4e36cc82580bb039e0cd41ec8617034a14bc69a90ad02f102462dc85bb001a28346428b7b015602420e2c25f000904be2dc800d00060782025c12f0d4a04bc177904b039e000c32f8d65001a001419a83d922261a6c1ca8553040a41f402581c5136e2cdc5f080ab1719071631d86650fde1da482581cf1aca37742468295038a0d0c4dd89b90a62063a1a1c5d304962d045fe8b9885df000c166cadf0ba625d2097c5b9001a04bc0bd91130006003432f8005040a1a6c2dc81e12096073c025863b0cca1fe430687ef0eb20af41668a151332038450242cd8ba60c745c042bd97a2174c4d6404b87b20cd413b8f1f009608a20f0cb170ba6260a0bdc0070ba625a202ec1e11e1900360bd800d00ba38cc14ac295136a17444e042958ba617645ee417b801a35920a4c1e50599038678787f90c1a1fb43a6863b06522ff4817839306be08b46de81991e85003632f80e1001a05ec0a485bb001a000c043863b0cca1fe43068de3195e1a9c5ec8c0700c7176c160400d8292049c0a685bb0b16000c49e800d00c618ec05e86650fde1d6406781b7836e0a02067c9ab179a2bbc596406395a62c2458a88eb0cae2af2006c14d00ba00342dd8003127a3e1c03180bd019e2f642ed8b91059a0a543e181e31b8a16a2067c9ab179a2f0c5d88b2d0a3a436c5774063829a000c49e898116262c2458a8afb157a0a5428e822b04f2119c402400d80060d642dd893d0cbe162c031863b017a19943f68f130502147400682fd019d06de15e81b705db065c47e42c593562f341158b2c85032f0c0db8b7082f714bc6a04149839205220bbc6a904ee10d431d86650fda1d341b88327152207b48259127039e02ec10e8039183905261408277214218ec35485bb00ba412c33287ef0eb241c409385f7224a176c0a485d30496322c1838b7c8293284c4cb833702b104de3a0874d1ea904d653e904b15ed047608e860705dd04767cf8fb71fcd03ee2e9800680bb017432f80e1824e001202ec12700b9035e353843480bb04dc25581370b1601740ef80d7195e053435385071bc60cc4400850f0aa1035e0ef8135017902b60709070810b18c414a832501b20b343108bfa80bb072409b8003015a197c02e808505fa033c06b814d1d8a3dec1e240d7880e0fe46fd8ec707d6019a067c359127a3b02042c13700ba02b404280030f12021c65786650fda3c4c3f78769029a06b406782c501ae29448ba8d0f157e29aa067c14d0a0e0c7c0a49126810b04dc02e800300c6021405ecbcf1916284c5bf80ab84562ff2042c003015a1e2402e83590cca1fb43a687ef0ed21d6409b8063127a162c00681591002348c0bd848d22ea176c287851b010a05dc0034085952241f40f685530b56468c30c8085220a4044602406381562c5202ec137015a0f8c02e8277068e03ea02ec06300063e7c3f78fb5017a033c13b86a90f120474850907110ce17f40618f7b0bb611bc02e86bb083d033e4928c19184e2d4205eca2d11d62bc4061904680c7000c62880bd019e018c6e18b14823b000c3c48cbb0cca1fbc7da9047058a28b408e8c2711b902b609380ac85cf3c3c3fc860d17b211b48149073180d0b3e31d827b1a310a1e2e785e6815b0f9405681370e6e162c09a81c985da05fc16341358006021c09a81c8834f0d640d382c6850316ec0efc003010d07264d581b7132d04d62e9813482f735942dd8b51036e05ea09acbcd036e2df2056c0ad0269068e6d98b14826b033c65780030b762712056c0ad0b16068c09b813483470c9c0ac85db10cd05de4b38aef023904de2dd8d3e815b04dc2c58d3f14c20a0405641378b1616ec1408135a14202b60018635010e09ec68a8de3015a40a4198811119f503ee1b8814c816b09dc0d140ad9f3e1fb43a68f130fde3ed4261827b20960a7c6f1901917163d540798ff5199d021e4c085d3162500362dd810f0b16) (ReplayFast.packedGroup 6 0x30ac6a789468093033402480d301ba02b4158800d009619843f787691e5e0e5478b8ef1059a0acc2e98f5312f50ace57683d515e50ac6069812e8353123431d82b081a7033432f804901ba034c0f283d90c4a050e19281c50566143411440d381ba02b4318814303523c3c3f68f6b0e9a1fd42c387ef0eb218ec024800d064a41c406991b90b9e0bbc1aa83208287037405680cd009200340a18f2f1e2e3bc42e989b713b20f544f04143819a43aa024c14301ba0124097817783ca317a024c143009217445714049801a050c06e80ad02ee012c33087ef0ed2012409741778286033487a414381ba07dc318814303523c3c3f787590b9e46e41904143819a03740bb8f0f0fde1da40a180490b9e174c465414383ee28c2024c0491e5d04360768143021a393a0a1c0ed1da60a6c1928e4f0306048c0be82ab042e050a0bbc0ed01ba0a6c0d483f5001a3b4c72781830312048c0be81770286086475f42ed8ba622ea0d4c00d0cbe06a417e82ed158e2b3422b86610fea161c56a855b07aa43c42ce85db03da0fc466d42fd8cbe003417e82ed815a0bb217ec2f1019a115c006866103521fb47b587f50b0e0bf4484890d120a0d5624682b18ab637841ea859d056236fa17ec00d03520976076825d1c9e048c364817d1c7a381c08b8e8084bb097436483548353115c00686610fde1da406682fd159623a456681a9015a356c51141a9801a0bf456680cd1596123456a8de104f203742e781a915a509761aa844302fa09721a1c90b0bae230217ec457001a19843f78769019a197c76982fd03723cbc1ca83431c9e0bc40768f5312110d0e0f283d90c4a3cbc14d83f50306048c0be81430556106410c86f8867f0f54205908f0b350c864f68dcb16b906860d08a0e86332e4466c43058652352a066c65f0fd20332181c50b06320c0c89c856301ca40fa178c5d3134d07a60f281e885df2514626837d16f50bb617e8ed285bb1fbc7da87ed1f4e438a16cc5d122190b1e2ec8984858b1e7c1ec42bf9692266a146c3d50fa10a261f7838d0559097e1a88d5883f319d43b941e9966601720f3c4851e71007e00f8c3883c7158c0fc41df893e34720dbc0a7092d069e323880283430c745be41659626175c4c241539b9628e206ec65f019b0bf4059c00d1da502b60598527015a0bc40db832101ba0b1c066802103420a240b281532251068616382f1064240cc0d081a6836f02b421480ad05e2049c1ac800d1a3e3b0a056c1c9015906860c08d40815b068405681a1024e1a9c0dc812f20e20b740bc41a18b16049c0a6800d037204bc0d085cf0bae233c50389731a95068605e893d036d05de740835d1dc9050e7358e3d1d021abc7034135866e1522066c2f12322033400e8c1280bb039c227830503d20172098c5dd17b103760f180dd0f0904260848bac8257079c3be411d84fe0c32083c94911d60cc44854101876e0cd2063d061074e273a050c3e7134501d661d807480f7156c6804017936625da006c00d0142005c080807b018d040628584870d39031e00680170516028408e814d028501ee24d8ce50ca601ea058c007149628ec4b08dcb144d01ee0c4812a802f028400680b10ada1a6c08e83f50006197c08081252226005c00f8205018e04c421d807b020e460c1f982fd1d2a3b34763837f0b26118c1ed41078162003409280a1094e194c08341318906317c1d986df042a108a083c107025714dc26c4101814202d634d834f016902c605880a104be41c2058d071023a02c416c80030262012c33287f90c1a0534050869b001a1b7c080823d04d2085410c8ea91d0e15e416281df06be0d94095832905d904c6838813101421a6c00680030dbe09a467283270372247c097413199060282058c00d016205dc03290710203000c08e804b029a028434d8671001a120c36f83a51ad209a41f9841d072a0402095c38f065204aa080c6650ff218343f78769000606e409790eb21420d7c7a9904b065215e45ae40b1829a0284006813520e20194329869b09061b7c3dc823d042608340d083b50a6e040409884d91aae02c209ac0650d362aac8db412b96e216d45b9404b8c6e012a050c00d02560a2c0508c09001a04ac14580a1023a000c2418c5f0766073c3dc81e511ae04d486090432096030c478428b8a163262050c11d001a38a4095800d014207de14581a98566031e0f286f2814307dc063812b0c5a46e405081a90f5507de095814903ed0a2e312828b051a45fa0fbc177014304ac31691b9018e000c08e88d7001a049400f8c390cca1fb40508f5f00523c4c3a68fe715720dec15f833e82ef047400680030685031e095800d0906327464b879f0906317c1d9850d018e108c20d82151e9217e40c785db0a1e1b32095c11d06f2003406082ef0006047446b814d05b20d641d08177075e3e7c0ac87ef0fda1fdc3ac874d0b920d8c23781f7019e04ac2c885dd07262df20fbc11d0b6a07dc2a2819705790d8e7cf87f90c1a1fbc3ac81590bb617e4134836306be033a1b1c1590bb617e41348f9f0ff21834400811d0b6a07dc1dc819106c60af21dcc23d07720f0a0fbcb7303ee2f121dcc53d07710f0e11e82691ce20d8c56d43b99d5e39ec0cb8ada875f0ebc2da834a875f23342e9894a871f000c1c743a589060e94670861d1e921072177d071001a))))) (q (q (q (ReplayFast.packedGroup 6 0x123c52c40d5a1da00342e982bd209a26a2066c50d019e071204bc0970052012432f81ad0a0e2b5c67c800520e102f656b8004812f012404b814920e1025e02480291f0e05340fb8f0f0fde1d647da84c30ba2025c13d8f7d1e1e1fbc3ac85d321b2263c1948309205e017467d80b1891e353201ac3270ca61b12014c03500520c9402481ad01b2141c0b980cd0179017631d80b0806b00a40248149001a017401480bd029a18ec33187ef0eb2173c19083d3006902f68388177005102c65fe85c71bd502ae19281c4806b18ec00686630fda3c4c05e8131021900a6014803501aa012403dc65f035a2b5c03d4035806a0354316863b001a198c3f787590092197c01480ab019e00140939121016218ec00686630fda3dac3fa85870ba6257c4b481a912b502ae01480d5001a2ef40e7814d18be03540068bbd0c76198c3f6874d04f613d43f78fb51efa174c05540a5814a2642055c1cf1b4e00cc2b6800d07b2444c2a9815d047e081483e8ef11d6a29ec051838100da2aa2014cfe701aa00d40068bbd005214042e985d1039e0f642a980e120f900a606a8035001a2ef40e78b2900520f642a9907d0156174c2e880e186d6272a055c01f015500a60068bbd039e369c32f81c5063e18ec00686630fda3dac3fa85870ba6174486c89b5005206a44e440ab9a560cd201ac0d5223e3f9c01a80d4814b2ef431d86630fde3ed47be803304f61fb43a6875901560ca41848bfd057202940da81db0dee032201ac50b009200d432f81c5063e001434d800d177a073c6d3863b0cc61fbc7da8f7d017612f43fa85870b0a00a42e985d1052a156c4e4814305b9035684a85d30092038431d805d001a198c3f78fb51efa02ec08485cf01aa1fe430687ed1ed63c4c3fa85870d4e41c42428d9f21d635944f68a130352049c50640e1a12a173c06a805d001a09ec2e990eb029a280c4f6848d132e378407040d580ba012409c800d0c76035433187ef0eb205340738d64821b44dc14040e78b9e174c1908a03132e2ff407085c30b8e1b9a06ac04901b6156483840cf890633ca03dc0d500090176024807b0292017402481ad00f60034067865f000a07dc06ac52f172d033e067863b0212198c05d87ef1f6a1da47be80e6819f052431d80cf0c5a197c09c86a7000a049c5d28a49171a46c45d48661164a156c3fa8bef0b0a161c0e782b1067d033e31d80350212035452440cd830e2e5a03dc07b001a012402e81ad019a042431d86610fde1da408682f1091a1fb47b58759172e143c0a9831f1aca173c7d780cf1796049c5e74153809201740d6800d00f60334084863b0cc21fbc3b4810d172e141c0c38172821b12bc2e78152819b02ec06c863b001a198c3f78fb5019901ee02e8507009206b431d800d00f60434192817302760aa45d3832f0cc22c940b287ef04fe2902086c00d0092017431d86610fde3ed409c810c8213141c0d68f45030605cc33f8aae80f718ec05d80db01b2067c524405d80f642cc006805d21da174c4d385d30c7619843f68f6b0fea161c32f89a1000a049c0d489ac80f742cc006863b00ba19843f7875903ee3fcc08485d3057a05344d3807b1315042662f81cf209629240a683d3021105de0a4804882a72e9c5d88b9522ea2e72073ccb31495017602490b301b6039c0fb83bd097a01740e7827282870e5419f40e7801a18ec33087f70b921fbc3d680db03ee0ef425e87c300ba26340e7848b209629345258511096103760a6893c81ab02ec0cf40d38b9e41da066c5cf1efa2942056c27b02a5012606e800f025e08ac06980ad001a18ec06686610fde1f1c024865f064a035407381e507b23cbc312839502860aac0bb833281cf0124066800d0c7619843f787c70eb2034c056822b01aa1fb43a6876901ce07a461589470e6e2df413f8329061240bc15c813b022208d46858c6683d30c94318800d065e41c41e988ef06b210ac6d840e7801a0534073814d001a41c41e985d7140e233c4cf8d4a81ab003424d81e919a6053406a80e7928e31d41828b7c81ab0c641ca80e703d20c948389037075603540e7857f0aaa024a115c0d3001e06e2069c00d0c76033433087f90c1a1fbc3ac8fb50092001c13d8f7d053a02ec1158dcf04ba422c18e80d30c5a46e447f8d4f16a909764678d4f13c508ae0038f7d0176243c4d78d4f21162eac5e688b31c3507de2e991b2819b03340fb8f0f0fde1da406e832503ca3cbc1ec83950c4a1d9c15541f7819a197c06e81e503d20f64312814302ee43620b2cb25045626920a9c27f1469033606680ad02a6173c0dc85d3141a04c4509415387a641c2066c00d0c7619843f78fb5019a173c2e990951a9e232a066d0eb01ba06e478787ef0eb201240068cd3029a173c06680d101560ca46a58a02821b2e9c4d2908b149103462e98996819b232c6e588fc812f054c4ae40498cbe033402480dd012e2bd457f8f110fde1da419280d103ee2b7c8ba810d15d1034604b804902c9025e06e80490cbe025c06889f10566176412e8c028567012406889f1012e03740bb85d91805034606e809703ca0034056804b009219843f6874d019a034423d82b1872a0cd212ec325021b14340e240d183ca24a45d5837d16aa2c1c06888db0589025e0249145021a025c006825d228904360248097001a03741fa810c81a7) (ReplayFast.packedGroup 6 0x13c0db41018c7e0f32071c299072101161918770807f369c00fc03f02020cd401f83bb072a00341ec8b290c4a185c0d0862d003e053a01fc03f060606ec01fc00d007e06a419a403f866a0a9c0cf803f0c5a1a6c3b88501029a08f4006822907b2038c0228e8f1d6a0da4715818302ae0924052811483530e540d0cddb0ccd00fe01f800d02f1067e0cf8193007d067e32f8e29000905e61748ed2808306bc2838323008105de148820282eb0d3432a826682cb186436541438a0219cc0ee403f8052050c19a83d9165209dc7e1856317ce00fc20c83c6828700a419a8da704ee0404889820502860bd410d415d81ee05d41ea80168267195409941538c7211120a7c79f095104ce1ab810505b5045670386b91c5502f62479134801f02f47d580bd0d8e003a05ec115064a02f40078133142102f61e980bc828f195419c414381c60872098c7a5099902f619281430262051c05e4149830a4372098c6c70261051e099907082870bcc098d06b022b04c400181151da503fe6b780fe82630724014411583920b7c014400f801e0452086c10d15762b4208ac1c9005202f41798a108213065c69640bd864a02f2071c03f00cd0386070833706622c8a070cab3065a2b2205ec0e11ef602f40708631046e18843f340e1829a038c08a8143021204c4070414387523cba070c1c901c104c62099070822b072435f800501c104260e48359022a04c400481090a1a038c1c18d690bde114a098c38b01c504560e483590212143408a80091882038c0f180e0822b042408a8a7f0c2a19aa08ac1c90212038c014838515b20454241841a822b0d640028d651db236b476d8d6907ee0fe42f78ee0821304242b39070821b2de45e48329161d04260e4802920d503de07b8b6481fb190434683ed100d03de49b8337156e2c9a073cb57229e0cb41988ab481c300a450840d99992089a069c5d3129d033e8738c68819b09dc66b40b18a7202c205ec1e520e102c67688c21125a1cbc2888c5a80ef1aa403b40ad8ab62892055ce0919aa383a04bc0970156100c2028e06815738142038efa815302a42c885931d9502a6749858f1d3102967408e07022a393a04bceeb1dd2102470040858c7e3f2a03dcd5f1ab901760a38ef5086e053c011404b845a1d2a024c6550d8900a6014804b0cbe012402e80f7017a01ea02ec02900960124006865f010a3e1c57a809715d2143402e807b019a02ac0028ac1000e049c3338061162e1fbc582863701b1025e014804b058d0216025802915fe18e40068b0d0cc21fbc3b487f70fda017456f808515ea3e6c24691751ea6169c5898ae9072a2c7431683d32242001c560842f17de154c7f74085809600a457f805d15be2c3402480db010a2ba44c285d7223e2c4a042c639001a19843fb85c90fea16142399123158a143c28b8b05163a26346a083951e0a2c5a02ec0290096012402e89850bae033c589405d8052012c1638ae88097197c0248097014a012c0d6850715ae33e4002404b812e012402e8085014a00a40548789024e012a054c1ad001a197c33187ed0ba63dac4bc897b15ae2e5c2468005059a143c0938faf130502960248029012e09bc06940978092025c0a4807a812f025c042807b00ba00a4024800d0cbe174c4bc8955029a033c4b8800504fa049c0308983209a25f204bc00d0cce1fbc3f687690ba600a4042807b12f225544bd848d1ea618e41ca814d1a6625c47d88982810b017488f807b805204ba02ec2d900530214024814900ba0214024807b0052001c042856d001a025c05282bf010a329402e40978052450202ec05d02ee021202ec14d0052001c31d800d0cc61fbc7da9087039e1da43ac827b1f7202ec042856d009202a405282bf097a2d545dc83d9012e017431186250f3e2db45b080fd05c1029631d86630fde3ed484387f90c1a1d6418e80a48153421c0e7827b135e2cc470d824b097a0c345d5813b17720f6402e879f0c4618945228bb4810b02a402480850c7606e400686630ff218343f78759005205340568b7d141e0ca4784824706bd02b601481b9015241c40a6863b001a198c3f787590bae20e441b899b07a60ca47848a1d02f236ec12a82e6815306e40148049000e043c0548ff920e102a60068bbd0c76198c3fc860d0fde1d640d0863b001a198c3f787590fda1d3413d8fb9177a00cc27a85d703a620e44cd83291e120e4c87d82b904aa08cc35687310aaa06dc21740a58c76198c3fc860d0fde1d645de827b1f7200cc1948f090d7a0d7a02ec48d00ba3d4a04bc48f1f92017683e8395154100a607080490052025c05880ad001a130c087865f0292033c052800500c2049c31d86630fda1d343f785d300ba255c13d80a880bb0ca402e40a9933241344c940a581c2012401480970162172c056800d0ada043c2e980a512bd01763ac863b04fe0c2402e82b90152123c37440e18cbe012404b80b1019b0c7c06640b18092025c05680e70c76003433187ed1e261fbc3ac80b107a6173c2e9899701c2284a058c0490052025c7c380ad01ce18ec00686630fda1d343f787591f6a130c2e785d3214243ac4cb827b1efa0ca4184902f00ba02c415c40e784de0532070cf090b864062056c1b902ee02b206ac49b08c902b60248029012e06e42e5862d0cbe033c8dc8005024e018405680d481b3)) (q (ReplayFast.packedGroup 6 0x3eac041807d06b2061c035808b05862144198878d1cbe065c17d880e811701ac0368c631fa218f432081cf03ae1de46d38858810701ac036808b1041004603e8047030e22947d5886d10fe0044315806b00d20d6442d83291c1a1a840b58e53032e206403582fb1cbd011e0368047010602840348e1702c635ec054408380fa02c4041882d0a2e430c4144083810601f405885170d42174c0968892816320f42e988b6815f058c054c16118810286023806b00da3974350862b0dfa0044035806d089a396c050853d02d63942050c82d0107174c450407d8c5601f4041806b00da1a1c338800f0c9202a405080af1e8208f437e8e5d06ae038c0bf8e511992113467484411cb6137c24e853d0a460b1416d8857111e13dc33e82b8815f028405486490c5601ac036823d015e19c400785350fba0a6422040af85d6395a050c187014102a6035806f00da02a411e8e58815302a434c86710c5605840b18684815301bc034806d047a384a050c1851e81023645885cf116d01de351806f00d201b403b80111fda33146ba81551fd6061c69a4077807a003c0608077103617647bd884480ef333405b807681172074040c64118c501de18f808d00ee331c18f86a301160204259831f10be218c03580690ef20fc41ea8e2502c2399a040c081017632f203bc0c3010220840668076811b20342eb80cd1029022e437881111062184794875b0cde0df47d4885480ef030c2eb808110c900f665488b5007a173c456403d819a00f2038c5d3116900f665480a100de01ac03b8ca9113200f444684eb0f6618247948070807b32a40458077007a32a4046881701be213c44c806b00de02a2046c03d00ee32a444c806b00de003c427808d111a1cd445c80a98f821ecc3048f2901430534435408d81861eda045c735117102063f98f2880ef32a43398501116a173c0ee88ac80e3003c427403d9952228a01cc48f0961007600e831b068e40ca00ec039024e09dc03b807107ba1aa408785fd07c234cc040821b1b0a00f400d9099090e105c0f5843b003a45940508619057a0d9c0584081816601c601c8277021e088c110808103fe219c2d285a1011640cc038868102fa023488882ca811706240bf8632807309dc35485f700720a940ba85ec807309dc07a835b04ee0f7411e8145213200e404580a9069e02ba054c20b04ee1aa42fe84170bda02a20a2c10f19ba09dc07ac0b30435022e159800d1d7238847568d2504aa022c4cc8a150e761ce4117909120de051474a820b01ea3a22182c30505b5002633a80088337368410b819a861b000c33340b386460844819832304221ed2058c0b301610a46010829105e5025e1a08f17012d0c260bf8bc6860b0c041614303801e0b6a17eccd7090e0f7c259821908410bd6001866285e722fc2e988fe85e314ec0a685d30b9e0bc4007865f0d0e008446588bf04ba344c19a42f18ba2173c006891d11ee003c01f8021039e291a16bc2f105e61a8c66388c903f623341f885b707aa37047648c411f560bdc16b85a311a50b5e46088bd1192190c19882d7090a2312179c50511890bc648c85d311850bbe0cb81be85db2c047be401f9b4e007a02ec4ff00b90b365588607220105266b2814905990b9e00190bc85af1f2416b85fc85c317746c142df8ab607da16ec28b00090b6e07d8964858726542e98b7480f701ec3b04215997223f2103c5d7034b173c467418d801e0082095c34706a200a2067ce4d07b1033606686a7034a32aa066c1a5001e444c1618b3b19ae0334134823b0a5e17b46d38d33096604ac0e78207042a084c1d48187031a062c8a480cf00522b6458f918f12a62444471872712010b0e29786a71c5e00120fcc63d1aed036606c86a7029902a6054878281b303640a891b90d02184c18b40d989fe07e406c8673061e13bc3428631208103660fc843709fe0364294814c81b319cc06c90410c2235aa0fcc1f90c220b0a16cc13b1275008617680068037008400d81ea85af09a42ed8d76858f170c11bc32d046d0b164ee85d3184902e60c380b900450afe27885e6857b258c29c413784f604dc7be42b98e360672022c6a900890ace64685d3142d0ac600780068173188c31280b88557294c46f819715310aa626f8538854f0b9421e4297864618b4338869f1e390a4e8b0802885233e0c18042818c820adc88a8f9084ff09ec19887de84e7065c7cc426781861b44118cfb50ed20a7c30390be82933eac00240cfa21608c2017c00d036e19640174047829a08f2017c19f036e011c285862f005e0ec41df83ab15120d147c38dc70cf6066c4e386e1029100be31784650c3e189c24e83450fba00ba03ac0cf00ea314212ec3b3000900261ac8008819f01d4067424985263d9a11fc9ab0f5e280a00fcc5f003d01de3418076846f000c78c42358d521b72107d1131772083a119c5dd000d08b632c8d3304020b5a0bac32302e908ae0f58b631a0508a61d683c122cd089e67690e8840b0e4421f42038736299a0fbc48d0c8612ea0f4c1d7140907962c484b4838b1c34284867883770a440fe9186836f06a401441b593aa33820d4c00d035106b63548f1e8353067c354850d064637646eb86848343131c14b84e8833f15b483841838b9e266a0bbc74f1f6a15e48434133852604ca0abc56902ed053e0358d3a822b) (ReplayFast.packedGroup 6 0xc20a4c1491aca0416082800482932fe44e1403180620522099c0b90b4630b205cc10502660c343f7814d02d205943b48fb5006243ac11e817d0172173c4cd90c50afa11ec6ee89f11bce27f205cc997141e0ff413e830d0fda000c506855b1bc202e424789ed1bce27e20bec30d0fde3ed42eb85d316fa431412582e91d5105a600780312141059600780312142051e8759109040e0d2a099c193020b02d401440e5957a28f45b48b5111fa18ec81040bd817a1a845c482131e6d02f635085f703f6168c2f640b98c860652056c5dd046d02ae32a835704820dda054c63d05c101864f785d318a501760188028807b00c401482b3007a261c2e98b1a807b00c4014911300c200f41ca83351eae1adc0e78553015202ac8438741015a438c247906b00ba27fa056c395066a073c84387411eae154c35b80612226174c018802921c617642478c1100ba31b2055c00f21a902a6030803d072a3d5c2a98335039e003c018802921aa191413d90870e8202a42e990e3091a27ca054cc57091a12e2030c0db006200a4534403d8c8a00c401480cd007a09ec030814d0156174c5eb8c57170e12340548f52815727cc16f8a1a80c300f413d8645006200a403080ab143602b44ff40ab806200a4066803d029a018432285d317ae2e1c636848f1bba02a652c87990f421dac3ec85e9063a421a01ec00f006200a486a40318d363ea432a83570092062c0188a29041a0cf46e9403186ae01240c581870a6a46ec1b791130caa1a6c11e800f019a2b0c018822d01b617f48cc81e31772459c0b482d5066a0f641748395215a02e412680bb015200f44d88a0912da099c4f240a9801a05f45e980bd17e100c60188133024900c6018800d003e0824769403181ca070c32a803d192a04940828357009205a416a8181066a317c10682111b3233c4054824d0e1602ac12c803081cb0ba464a814681b7036c0bf8ce50a6e06246a240db85161a6c88f80cd091217d42f5816501b603940338097052905960de911f03ba05940b741dd939a33c419a41658d36059418a41bd8d360c240bfc6490e6a19540148617227a41aa0bec2c513b227844db828d13b5002600486fe82eb0024376416b80121b8a0b1c009097d058600488d8822b002408a415580123ff20a5c00908c10516004917a828700246ea408980120222095c0091aa10476004814a8217002467340f580121bba00ac0090029038e004845481bf002422340d3801209d2067c0090dd502ce00490b08163002435a40af80124112054c7251ce902862468517155902361ce83990405022e836808393f202062e98c6680fb28042e98c6e80ef0bdc00e406f818608c2036c00d0b7d01ae3208f3c80d31cd416e403d81a62342004c0090b9e00242eb88388013002401e835b005201bc035806d00d222dc17387ef0eb224ec43491bb115501be004800d00de1f543f8866680df01a403b877900fa0284004803d06b600a432c800d00de01b43168da7010619d41478081040a3d34758408380120034037806d200e417475840818ce615840678d331b4e18b4004803d06b600a432c800d00de01b41478389095210ec0de8eb080fb002401e835b005201a403b87790cbe01f42a985ff0c0a0bd43f787590f5a36d401e806b00de01b4458917910ca036444a84eb09da222c69e889080fb01a403b877900de01b42e685d30bb620c4004803d06b60a4a03bc06f00da3f1c2e9883c80d3002401e835b0052003c03e87ef0eb21f4c093877901020d4c03b80690bb60b4a040c1270ef201f43f787d30eb2003c004803d06b600a40408077021601a2040c009007a0d6c014865504be0122034c06f00da020a01ec009010201a4006803d0116405c42c403d801206a401e408b80120204173800300d200f445884e3011901a6004800d007a3f14054806900da022c4e68f4d1c31022e889808b00de01b40f1844104763ac2054c00900de01a4006803f066a112c8568e26811b198c31b87788117020401e800901160b9c0548143011902a62eb82e502ea20f2046c36f1161022e040803d001206a40a188590c7600343318008810300f43f780810116003c3ac808d03520022046c009011a14046d186130256134a050c5d11101022e3f7800f0f5a1d64045808d0b9e01da046cf311091022e00481a90cea1aa4035806f112a13ac389888a810346ec3f781030101020e2ad85cc81031d647da806b00da003c0408f29023a20fa040c00f001201bc036884110a2421c0e783351f8a003401f900308963ac203bc0071e5221a201ec03d019a01dc43c403d80fa1fbc3ac814d001e00f203ec009001a199a03bc5cf10f901c6127916c807b210c794885c8013002441d8071001300f403b8008808f030c13f401181860b12004c14d00120044175806b00de01a46cb8e1d015e3982004c01100fa01ac037806900120d64023808310da21441988080810701f4008804706b20024035806f00d2020c42d83291cca388c0b081630d421e44046408380fa00440238359001201ac0378069065a020673280af1c45011e035806f10ba21fc43a8853066e42bc3ae86090b66202c3e08f91104621cc287918910e1004603580470a1e00447d5808110ba214c85790db0fb502060078fab0022011c287806b00da020c4208081107d020e023850f0022))) (q (q (ReplayFast.packedGroup 6 0x7a01fc1dd001900e606890c5214100a61538027801a009c32f8068804f00340c19070803f252449f82f1128d003600680af004e0abc02081cf2095003600680af00520c343f78fb50ed202b400f81cf007e00e41ca8ef6807f0c343f78fb5003e073c05680af218a0114884814d05e500e6014830d0fde3ed4057801f039e431401380b9008a197c699814d000a04fc24181cb00ca06d200fc027066a02b401c8045061a1fbc3b480af072a36241c3801f02f224bc1788932803f009c01f801f015a0e54058807d04520f046d381bd1e56017c3cf403981720114056830d0fee17243f787ad004e02bc32f8c0922122ee40f180f10ba6282c4698d05041e459c05d80cb000a097404e807d13ea00e2078c0b9015e02b4884817912a102b605c80ad186e279a056c30d015e02b42e9810321de04940ca8b54815b436402280270172197c4f1810321de05346da8991015a2782014c0b9005226242e98b1c8053011405c80af004e01040e7865f148e00140149099029a04fa022c0cd004d010600f809e804f43ac0788029008a03c401381af0d561204022827706e2061402040f1808a0a9c02280fb01fe09bc07840ff81f60114090802301fe265c2ec826f168903fe07d80af008a02e40a0826f01fd050618687ef1f6a43143fc860d0006437c11b90091526025413040fb804602e409080af01f6030c18687f90c1a1fbc7da88cb129223f41a190c5049e437a090c1c3008903ee18687ef1f6a3cec057404581f6048401380af0186008c0a08045213235220a0c1210176009c0148065035503c601180f0824b1fbc7da814082430c343f787591f6a02e401180af029a051c65780d107c6431413e81b902fa05fa07dcd05015f02bc066800f214102be00780af0d520f8c13b8021003a0b9404f86df1fcd02be057800f000e05342e98956815f003c05c90c1001e02bc07d8958815f18d400780b905b6008c1968d230cca25ac552845d02b21fbc3fc850f0a3201f40cc87590c1a14040c790df04b604844238a83015e327c12382d88243197c0928004823b04840a98099032e04720c1c091013d03460688b7c82fb0b1c8bc40ab8d4e02aa0b4c3ab040502ae18687f90c1a437c2fd8236804706a401140938ea201f2017c475015d008e197856d040e3ed40db830d0046175c0078e110b9e428450e81411335008e19785d7030615b40db819f017200bc32a869b001e19c418687ed040e3ed404990a10c6e1554180842f0176122c0ef903702d2459c011817d0155081e3f7830d036d05ee15780e102f5081638c8d0684070efc83041ff8fde1fb43d68f131e0e170412241e583ca1d220f5c9a70ba62ed20eec65f01b7036c16e41c9896601820b4c1690491071e0b488ee838705a48d841bd82d2182a0d1c1691aa905f60b481c682e705a42f9417182d218a20b0cd730585041632382ba81cb05a430140cf81760c12058cdc91bb9027e013865f0209022e0a68abc80b305344cb4027804e00a2022c0b9008a02c43f78fb50ff2183402c88eb020e232c872890a80b302e405887f90c1a1fb43a687ef1f6a01648778af1171634a40888f7c80b302e4058806f0fdd011605c8044804f00c40e4808b07c601640d480b5004e011658a8949059e30ba013c1a9069618d40d480b501621fbc3fb85c90fda3c4c3d6804500fa408457888891b6602ec04f80270589027e0b481a915e20c8c05a80b10fde1d643558507035e05cc09d90af1a860392022c169008901660d480b500b2284c0d480b5019d01660b480590a06027c03e81a907c6022c7cf87ef0fda3ed43ac8f6b025e36cc84380bb0ffe2cfc0b086690a3608520b0c9ed03162d7202cc12f006206a4045809f00fa05f405a80b10fee17243f6874d1e261fbc3d6863b04f613d40a68059004e32ba067c5d31915009e28a8cb9004d01667da90870eb231dc501818b0585009e28a8027159e0b445819123067615cc23a8161019e016480d81710f82139c2e08499086105f605a81a901621fbc7da81a3060236cc03e81a916122af481d85150636181c13c87e281633e7c68b408b839206a465b407d80fa02f4045408384f60cc43a2408186be0d84132846d012a058a03ecc49010201f405c80db01060204624807d0172036c2eb817c8103020462480290162174c0b481bd2372264a0dec081135231240018a93061a1fe430690df012a20ac11b825b0162177c05740b1832a312418687f90c1a1fb478987f50b0e1fbc3ac8fb500060abc31a8081177e2db44fe90df046e3634135826d08da003c0588007048643120cac16923710506862827d02fd02c6196917906161814142828302821c3c80d84f10162033c2f380530b3905f64fe85cf13f102060be819513f205f40408195835231220c5c24b060d05f60668c49016a01f4006814d02fa1eac00281cf046a291c09f417d801e05f20c4c3310e823ed4789876b1a1e29b41b04187873600c20bfc7f90c1a1fbc3ac919d21be1c848bc417da21e001a095c06f0f7901de007807681a7160c27880d30256014415a4175812a02ba08fc17d023d05a60b4817482fb01bc38241758c5618b45084169801a375a0a4c51502910596198874f0ed620147aa8d0706be343c80c8265012a147c0ba4149891e2ab2018c031017a35920a1c4c5028500c66b28149055e) (ReplayFast.packedGroup 6 0x23ac0cb81bf011501d602b801b00cb120c5a14063817a2c2400d848312fd015e00c8fab1616003458c86a1025a018428b846f1b0e23b403b8ad5137a1eec3e28f130c1a0914031916c809b02ec022c02700ca0dca00cc487008a02dc796804507be32f401d8cc71986193c091804d01761a8c2d18ca9001e140c29d80cd090a1b5c00c82cb215a015c0108075013e006c16b8061015625340c4907e813f008413d89491262242c7be8fb5007901d6475801b11d9015e066853b013e02b403a8057145e2c444c1832f03ae0d6400b8e8a80af006c0398a2d15a626047128e031d1a015c09440ad80c2006c57d409f813e07ac030801b15062a6c62840ab921a2b5404fc0ed00eb392c03a8dec813b0fd423b409987ea0e7a036c3f500d900c62068030812f103c0184085882200c203ec3fb006101e6202803080eb1004018407387aa00c2038c36d00f901a60a8807c80cf140403e406589fa01f202fc4fb00f90176251807c80b319cc03e404b801a36d2024c00d04b9010e0998c2e8013013c0044029800e174c014403f8ba6001a002c00d000900f6198876b02ca0d8201cc097006100362d1800c8067058416d402388e600c2003c007003f036c0094007801a007c01f8023000e01f4009801d09fe0364019832d000a36d412e8c9d18be120c02084590aca073c021863d06ea063c287868f100a3ed486282b0800f004c0068023008a00e401e801f007e00740078007029a00146da8033193a0104196827d0aa618f40a44045819a004a001c00321ad010600182b2807f000c5eb403d800630d201cc00318fd00d600189b08067000c5c3402f80062672014c00312d9008e0018c92803f000c5088003001a1aa400286dd20d50076001906a803716dc018400d801a004c093803c8027000c508400d800641ac00182971421000e00982ff047a003400f809f0052006c1df801300060c343f78fb50a16064c00e90c50602073c05d8fa102ae17b4808401d8052121401f801f013e0074007802314a202ac5514013802600a433a8003063e071a009c03f00460342001c0350ba600fc00e8023135600e400f8031006a00bc287803f00460104014800d00360eac1df809f061a1fb478987f50b0e1fbc3ac8fb500060abc0078d8d12ce20bc5099167218a09f40098671009600cc0938a0d0c6e156c6f0848b014605c42b581b103b61c7480680df03e60f442ce4039807e008c02c4035807e008c507803f0046003c003801d179a00bc0a68b7d02be322c01a853500f900d601f8023003a2f340078007003e00c463a814d16fa057c645809f061a1fbc7da90c503a21e74017850f013222a43fc860d0fee17243ac8003055e14fc127824b08e20d7c3bb8ac3065604f40a78c4f092a0472017c01d007e008c014800d003e027c18687f90c1a017402481c5007200bc5e68c75141e01c44a3402f8ba6007c01f8023001a00a404f805d009207140a6803500fa007418687f90c1a1fdc2e487ef0eb2000c018800f12ce20bc4d58a03141a265c11f863704fa3d642a283650096144c0174035808a003401f801f013e0c343f78759001e008c68d8751027601cc0068d1b007e008c0688029001a007c04f805d038a1d4409d803f003a008c18687ef0eb2003c02f90a10ba606e423c88e1006a284a02fc01d007e008c00f809f061a1fe430687ef0eb23ed40078bcd000e31d45078947218a1ddc121916c80bb00340248039039e05347c3801f013e0804014801b077e3504033821d04d200fc00f809f061a1fe4306801d0046034465790df03710126022803f0046313c2e989ec808b003400f809f008a130c014801b07562a24022801b0ad200a40b4800c808b008c01f8045190a31cc0078a9f0c72007c04f830d0fde1eb43f6804900fa3c1c24985d30b8a10bc02c4049801a007c04f8023007e32140078a9f061a1fbc3ac8d1b0ea22dec09d86d514190116261801f00363c5c018809f07aa3bbc022835700910116006803f0986008c03a849d19dd010600f809f0cb219542f6801d004600fc006801f013e1954014801b075638fc32c865b0c36186418687ed1e26404402080611796321c6398c851b2a07fc5bd855700f9010600f809f0cb6010432a803f000600c401180451d920f5462885dd189d011604f80310592336a020c09f00063c0200dc00d0052035400d8029001a007c04f80410f860114670912b084a3c340fe8d5700be003402e867f0a16039202ec00d0e2208f2022c01b001a1f0c24f849d0052142c022805d0691017e006801f0f86127403e848b007e008c04f830d0fde1eb403a84e480bb00a4006816d06210116014800d0a16007c3e1861f013e011403c8f0d03fa05cc10e821b05d21b82022c00d0f86142c014849f093a0d22020c00d228600a400f8031090a079c13186e103ea08e2013c49d00f9006e01f8029001a007c04f850b001e010400d80270c3212741a48f350376084c06b4027801e00fc020801b003e00c40068a6f004600a428581cf013e0c343fa85870fde3ed400190370456377c8b381c10176009c15186550cb22a0c5518a9f010a001a020c1cf007300fc011801f013e0c343f78fb5001e053401c4029803e007432f907100ba0012013c171013e000c0cd401f807e0784006401d807e02d4013802905ca003c011801d07c6)) (q (ReplayFast.packedGroup 6 0x2c05180510b2a07bc2c8859900fe2e2c01b8f690d261a5c8438f7d03aa02146bc800902220052004c4c5014e03cc00486fb09223fa4064401586620d7c3b78d790a1e421c0ea80a709163df46a7811300c600c424c815501c600542ec825301361e4c27983a3013a025a042c001014600dc7b49146806f18f42f285e3000201442ca81ef00fe2e2c2cc8591066209ec3b6880706c20d7c687826d028a05ac79f87750bb2093c128829d0e8e1d042c284b9098a029c07a82f90a4a3e3c0448163010a123c24c8099006e055203fc33100fd028e198827b1eaa01fe3a7866f1f6a1db4872400b866209ec2ed800b1eaa19bc3b6835f01520b02005c33104f6178c2f2863d0b2a01fc3ad87591ed219bc3b58b8b06c21bd4005407f8c7a17942f1800100a2165403f808b0146062c17940a38c7a17942f1800100a2165403f833104f6176c0c580a301520b0410240a380e22d7203fc27b053a020c3618baf0e021d0413687d90972029c26280f5032e058c270848f215e2d440028b5c80170cc413d875b0c121d647b4869710161dac7be80a31a1e0d840a1835e8003000400c80cc800309ec2f2863d066204940278001001601fc27a86c30cde076c3b6866d04e20d7a092c129024a0484198827b0bc6179431e814f1eaa2e2c2ca80eb0296143c029876b0fca122c26c412984f6178c2f2812882971e340ba8d7882530064198808b119620bc0a78d06824b00644f6410984f6040c19885e30bca18f42eb81090b220adc413814e8213040c31e83310bae155413d85db02120d7c3b58fb50fca0a7c24581290176030c18a89d88213178c081863d0662175c2f2802900a2053c5c581750f1a09ec1b0876b1f6a0a7c2aa87e50296176c09481090249053e337876d00a70d840ba835e8053155413d83310c7a00a415b87530cde161c3b6859d06be014c0ba4129803202a4081808b001e008449888c903ae17dc134870080933a6c7728e8b1d76012476d409f813e142c1b986190251027e0a7850b02ce023201dc03b013d048e091809e82af084404f41538432027a0a8c217013d053e33b8615024d01d604f80750ada04ba092c46d0bb61314287812509c21a240c28e6a824b02ec1ff80c3008a3f3208ac1f104b603f2070c55501c2074c0ec8095022a075c13d864102ea014402984f50ea6161c2bc859c822b09ec320846d0a32406440288071f6a1f943378f7d1716044408a8717033903862aa833104f619045d78d0f05021d94556878d03a6075c0ec880503e202547da8f7d0dea045413840d98152318201fc4c7007e04ec113405f824a143c28d805e815b02b452a80d8808301040708aea808301040bd414d80820572083c041020d0436020810c81ef010407b40e180820382001ccbd000504b609680028293010449e41478082239a073c04101cd05066638002827f3c8c001413d8826000a099c427000504a67d18002824f3dcc00141258d46000a090c64d0005047e3258002823b01045e2411780822f32081c04103d5040602090ee81ff01045d040fb80820d62078c04117850396020890681bf010448540dd8082244a06dc04114a103660208a5681af010448640d580822f2a068c04115a9033e0208ad2819b01044d540cb8082230205ec041179d02e60208bd4816f010459740b5800604b421040b18006331c0e440af83f6000a024c2570b2601240d94069894a01a2056c0411442429200fc31f00d2007a02fc05f0a8d02ae033831f00d206040d040a98d42000a04fc6bf0005023662080028117361c001407d800602f46d740798a16001478b828880ef0bf4001407585d6000a038d0c3000501b67d5800280cb01e401a40638a1e1454018c0670061015e0c38780809702341cb401180220b6a024c72d00d901066548002807f01a426340358186047a017ced91db601f46ff401d8a16110c0ad8372803302f400140138c7e32d46594007891a18fc25c4003803a004c0018049035a3d5a001c019006a00bc003800d000500d601f8034805f065401f802e800f01240258007066a01040e780a8806301a4038402984f6190459a4005a186004c01490c3000900a686180910039007e18980708033003c0144017803e07ec00f801900ca005a00cc01719521a84791812d00ae0064018403d8a2e0cc41664031890602f4006846f001e361c6a4803114a22a8c16d8a8306620402018c00d006207ac6218c511f9e09fa018c00d011609ec03b8bc3113600f47da814d019e0c5200bc6a1025a02f40068057055e00642378395001e361c1f08063002e01d401889311292041c010890b127e09ec28b8281175e35e40f68d6c806300340188a5115460b6c5418331226e01cc07681a7100d00c6322800d04f600c40f58c4318a20cc40cb8b350b221372018c00d00e600c4045cbcf18ee152c0a68b7e806303b413d80771786226c1988b8b007a069c3a98fb50eda05342c2830506c2045c018407781da09ec00682af01ba197203ac061190e31cc54f89451796145c13d80ed1285005e00d8061001a005c5ea894d18fa152c0a68b84802f005c5e282db128203b40f486c2802f145c00682af029a005c28e880510123ed42e48543055609ec558908b1199015e7d58ca900ad018e17b82a480af006402b8d8700c61a8409680bd001a01d45698b1515f6) (q (ReplayFast.packedGroup 6 0xa600c8009006a01c4019808b01ae25140148031031900d60048035001a087a01ac019001a321a019c08b128100be00280af090e00ba018c07504f60cc432085d71192145c06c80a10aea2eba00fc01f00e9008e00c8011801e001a004c00f000500160078019015e001400180210bae008a002c00d00da022c00b80070006002400888a7128a2c44061804705da0012008c0750012005c003800300222ebc38087e10106173c361846d04b6025402782bf01650046008800301d1004600b81d7000e00240458ff90006005c41988cd1332030c0238a630009002604580170006321c58c8009129900060008010805f02a405a402d80020b12015c001020100a60008926804f0004618402580022bca011c00113c100860008c2880370004619401380022d4a002cf6d0009001e0548007034602bc00080a90202000c00b80b7001a022c03680b901ae03446a787410e9a04d40968102800f001c00985cf01fd004e2ea8007800602bc06a40038002000c009808b002e001c2eb88c7000204042eb800d0042279a003c003000e004c00b80090006175c04581a48013030c13d8056800f00040018013001a022c00b801b000e040449580090fc2075c46340078046155413d800d0116009406e80070e82422c0654025804612342aa8025091a003404586e511a500960048cf7112d008e054812d001a022c49a810300121f840eb88c8803702a40968013001a01b404580170046030c013810300420bb40128327003603da012c0a9025a040c13d800d0fbe01dc6254023800202a40968003002e004c13d800d00da04040108c1b0046341c3a78fb52116279a011c001001a0cbc07340038002004c00680a9003201b40458017000604b40128029004e008a014cc510042040a013c0c30c8a09ec24680ed05c61c143a787a5023604646838105099a023c1eb810b2112016c015802d03ca0a82012c0010c8a09ec492894901be204c08389310012454c80c80fd022a12344028807101607bc67b8fb50d2a18342ae85971efa0d8426480c5017e025428f81548007000c0008017002609ec006801900da022c492894901be041c00487e122a6406407e81cf04d2201440581ed1f6a183410e8f7d06c21b8405d819102de04ec03582f3004a0c7c3a1893e800700040098019002e000c011c1010042010a001c017002609ec00680190186008c0138c51017a050403e878100de1ef40014027802e01bc00c8017002600840118103028203c40048645001a01b44028ce30d16052428a805d00c5008e322827b091a03b403982e30261004e006801900da005c03a8b150012008c000800d00da006458a80cf15e2022c47580c3015204b457d82731612121c02f801280470004006806d003201d458a801715e2022c4758009015201bc3de880519c6052406781c303462c2457380230f5100860048c90802f00348608017003201c401440179ef6070c00080190042005c1e2806d001a02b407d8ed880430064013808b00da0084006807101820b6c0cb802914662a2c2a5807b14860164033831f011900a60148a830bae2582014c0270116008416d806d007a28b42eb8954804f006483a80da804b04ec034401f86623df43a08fb51e261d343b590191a1e0d7c1b0800908da096c04a80d3050d006e00080ab00350076147803e8037019c00f40178002012a002cf7d1f6a1dac3a08f13026e343c80c83310101000e0cb80650f51000600080a90e210006006806d013e000c01480050006000429d8017055201140918091051603ec045801b003a037c2ea80e4803b142c01380310559006e00080fb0036065c73e401b8002000c00b800501f614ec1548045006e022c05d850b004e00940548133001e0a4409380b5044a186c30b815102ae073406340178006000407d80050036043c00e802f1dbe005c6cc402f800600a604880288037000407d801b006e3b7a00bc50b01521064024400381520014093811f000600e40a985fc800702a4093811f00f2142c30c82ad01f6001400b8ee5029a3bc2000c001021a027c01a802f000a000c01d81230152049c30c8ca3002e029409c8146805f0004086809f006a02a40028127000618640918ca3002e1064052801b8116051a000c09f003202bc02680050082006c07d806107e200040018033005d0006007810305862be462582db1456310c7b1800103f214846c1811501c10136002801b006a03ba020c00500360a2c0488041013e00d43284049827e0ab200dc01b008303ec01bc0a90a16049c30c82ad0067005c772402f807600ba00dc09f006a0c0c01a80fb053600cc00d807d0a363b8a00dc0350126011409d80bb003500d605480f880670014154850f053601f431f868f100a3ed40268304806336640a8815302ae10540244029851601042ea814880373b7c0194015832e00d2005c19702561502004c01900da04bc000c001001e08ca000c009002a014400580010aaa09ec2f185e50c7a0cc40a78b8b01d6052c029850f0ed61f9424584c50212048426c40158016000413d85e30bca00247aa817700510026000827b002a006c0808009030e15540fb401b8002005400d858b000a040c03983f11de1005600085dd0bb604f42ea80fe8017175c000c5dd0002006408b400980e2040a000c019000209ec2f185e50c7a) (ReplayFast.packedGroup 3 0xaf0012003c00280c10006003400380010065001e0018005003631f4007801700da02c458c827b21562b5c4a64003801a0024001808b001e001c057894c8007000c007800680070064008800f002e01c40098003011600c2003c0190016001c00b80150005004e03680130032021a009c003003a008c0238012803b02bc004801901162512001c0030027003c00b400380320a6c0018013015e0082009c29b0006173c057802680170154057802f001200d4014807100c2004c005800f0003006408e8c73002e000400f400b8032145c00780170016001a009c02b005a065c177803d1962004c01283270039)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33783 : (runProg 6 (evenMask 217) (s33783,get4 s33783 0) p33783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h86 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s33783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z952 84),(R Z5291 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1828,Z5718,Z1828,Z1828⟩,⟨(R u57 Z2940 57),(R (R Z6859 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4531,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1250 57),Z5383,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2067,(R Z5849 u117 117),Z2067,Z2067⟩,⟨(R u126 Z3206 126),(R (R (R Z7484 u44 44) u108 108) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u79 Z526 79),Z4824,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1458,Z5480,Z1458,Z1458⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6220 u44 44) u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3428,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5216 u86 86),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u1 Z1674 1),(R Z5577 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2596,(R Z6496 u28 28),Z2596,Z2596⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4199 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5313,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5767,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2960 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4659 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5404 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2119 121),Z5980,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R (R Z7628 u44 44) u108 108) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z574,Z4859,Z574,Z574⟩,⟨(R u126 Z1539 126),Z5509,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2423 u15 15),(R Z6288 u116 116),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3493⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5235 u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1735,(R Z5604 u117 117),Z1735,Z1735⟩,⟨Z2652,(R (R Z6564 u28 28) u116 116),Z2652,Z2652⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4259,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5336 u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5795,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3031 57),(R (R Z7198 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z454,(R Z4771 u86 86),Z454,Z454⟩,⟨Z1370,(R Z5427 u117 117),Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z6048,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3327,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4884,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1578 u15 15),(R Z5528 u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6356,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3563⟩,⟨⟨(R u65 Z847 65),(R (R Z5254 u86 86) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z5631,Z1757,Z1757⟩,⟨(R u54 Z2722 54),(R Z6648 u116 116),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3762⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4383,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1145 7),Z5357,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),Z5821,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7356 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z482,(R Z4795 u117 117),Z482,Z482⟩,⟨Z1423,Z5453,Z1423,Z1423⟩,⟨Z2308,Z6124,Z2308,Z2308⟩,⟨Z3376,(R Z7789 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z686 78),(R Z5199 u86 86),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5555 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6432,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨Z899,(R Z5272 u86 86),Z899,Z899⟩,⟨Z1791,(R Z5668 u117 117),Z1791,Z1791⟩,⟨Z2840,(R Z6712 u116 116),Z2840,Z2840⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z998 84),(R Z5296 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1837,(R Z5734 u117 117),Z1837,Z1837⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6913 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4565,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),Z5388,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5858 u117 117),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3231,(R (R Z7529 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z535,Z4828,Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),Z5488,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6236,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3443⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5221 u86 86),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1695 65),(R Z5583 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6512,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4219 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,Z5319,Z1027,Z1027⟩,⟨Z1879,Z5774,Z1879,Z1879⟩,⟨(R u121 Z2964 121),(R (R Z7031 u44 44) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4677 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1338,(R Z5413 u117 117),Z1338,Z1338⟩,⟨(R u121 Z2126 121),Z5996,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z580,(R Z4864 u117 117),Z580,Z580⟩,⟨Z1554,Z5513,Z1554,Z1554⟩,⟨(R u79 Z2431 79),Z6304,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3503⟩,⟨⟨(R u79 Z794 79),(R Z5239 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1741,Z5612,Z1741,Z1741⟩,⟨(R Z2660 u116 116),Z6580,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4291,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5342,Z1082,Z1082⟩,⟨(R u54 Z1936 54),Z5800,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z3045 121),(R (R Z7261 u44 44) u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4775 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1376,Z5432,Z1376,Z1376⟩,⟨(R Z2210 u44 44),Z6068,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3337,(R (R Z7752 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4893,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1583,(R Z5538 u117 117),Z1583,Z1583⟩,⟨(R Z2502 u108 108),Z6372,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3569⟩,⟨⟨(R u65 Z854 65),(R Z5259 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,Z5637,Z1761,Z1761⟩,⟨(R u54 Z2729 54),Z6664,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z5366,Z1182,Z1182⟩,⟨(R u7 Z1995 7),Z5827,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7392 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z490,Z4800,Z490,Z490⟩,⟨(R u84 Z1428 84),(R Z5460 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6172,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,(R (R Z7808 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z692 78),(R Z5203 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1649,Z5560,Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z6448,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3614⟩,⟨⟨Z910,(R Z5277 u86 86),Z910,Z910⟩,⟨Z1805,Z5679,Z1805,Z1805⟩,⟨(R Z2850 u56 56),(R Z6754 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4011,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1004 84),(R Z5301 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1843 u44 44),(R Z5748 u117 117),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z2952 121),(R (R Z6955 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4599,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5392,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2091 57),Z5868,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7574 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z547,Z4836,Z547,Z547⟩,⟨Z1495,Z5494,Z1495,Z1495⟩,⟨Z2402,Z6252,Z2402,Z2402⟩,Z3449⟩,⟨⟨Z758,(R Z5225 u86 86),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5590,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6532,Z2620,Z2620⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4231 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5323 u117 117),Z1044,Z1044⟩,⟨Z1894,(R Z5779 u117 117),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4691,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,Z5419,Z1355,Z1355⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6012,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3319,(R Z7676 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z594 u108 108),Z4870,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1560,(R Z5517 u117 117),Z1560,Z1560⟩,⟨Z2439,Z6320,Z2439,Z2439⟩,Z3521⟩,⟨⟨Z811,(R Z5245 u86 86),Z811,Z811⟩,⟨Z1749,Z5619,Z1749,Z1749⟩,⟨(R Z2664 u116 116),(R Z6596 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4315,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u54 Z1092 54),Z5346,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1963,Z5806,Z1963,Z1963⟩,⟨(R u121 Z3055 121),Z7295,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4782 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1388,Z5436,Z1388,Z1388⟩,⟨Z2233,Z6084,Z2233,Z2233⟩,⟨Z3352,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z635 78),(R Z4900 u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u79 Z1591 79),Z5545,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2506 u108 108),Z6400,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3575⟩,⟨⟨Z869,(R Z5263 u86 86),Z869,Z869⟩,⟨Z1768,(R Z5643 u117 117),Z1768,Z1768⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6684 u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3800⟩⟩,⟨⟨⟨Z247,Z4435,Z247,Z247⟩,⟨(R (R Z1205 u20 20) u56 56),Z5372,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2035,Z5837,Z2035,Z2035⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7425,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z514 u15 15),Z4812,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u84 Z1434 84),Z5467,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2342,Z6188,Z2342,Z2342⟩,⟨Z3397,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u78 Z700 78),(R Z5208 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1656,Z5566,Z1656,Z1656⟩,⟨Z2564,Z6464,Z2564,Z2564⟩,Z3619⟩,⟨⟨Z935,(R (R Z5281 u86 86) u117 117),Z935,Z935⟩,⟨(R (R Z1816 u67 67) u103 103),Z5691,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u120 Z2914 120),(R (R Z6789 u44 44) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4047,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),(R Z5306 u86 86),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1857,Z5755,Z1857,Z1857⟩,⟨(R u121 Z2956 121),(R Z6980 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4643,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,Z5398,Z1282,Z1282⟩,⟨(R u57 Z2100 57),Z5964,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3291 126),(R Z7596 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4845 u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1499,Z5502,Z1499,Z1499⟩,⟨Z2409,Z6268,Z2409,Z2409⟩,Z3472⟩,⟨⟨Z778,(R Z5230 u86 86),Z778,Z778⟩,⟨Z1724,(R Z5594 u117 117),Z1724,Z1724⟩,⟨Z2632,(R Z6552 u28 28),Z2632,Z2632⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4239 u86 86) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),Z5329,(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5788,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z3021 57),(R (R Z7159 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,Z4731,Z436,Z436⟩,⟨(R Z1364 u28 28),Z5423,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2183 u108 108),Z6028,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3323,(R (R Z7695 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z598 u108 108),Z4877,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1568,Z5523,Z1568,Z1568⟩,⟨(R Z2448 u103 103),(R (R Z6336 u44 44) u108 108),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3546⟩,⟨⟨(R u1 Z825 1),(R Z5249 u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1753,Z5625,Z1753,Z1753⟩,⟨Z2674,Z6628,Z2674,Z2674⟩,Z3757⟩⟩,⟨⟨⟨Z163,Z4347,Z163,Z163⟩,⟨(R u7 Z1137 7),Z5352,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u118 118),(R Z5813 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3059 121),Z7337,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4791,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1392,Z5441,Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z6104,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3359,(R (R Z7772 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z682 78),(R Z5195 u86 86),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1601 u87 87),Z5551,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u57 Z2516 57),Z6416,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3591⟩,⟨⟨Z884,(R Z5268 u86 86),Z884,Z884⟩,⟨Z1787,(R Z5649 u117 117),Z1787,Z1787⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R (R Z6696 u44 44) u108 108) u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3821⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4447,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1235,Z5377,Z1235,Z1235⟩,⟨Z2052,(R Z5843 u117 117),Z2052,Z2052⟩,⟨(R u126 Z3198 126),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u79 Z520 79),Z4817,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1439,Z5474,Z1439,Z1439⟩,⟨Z2347,Z6204,Z2347,Z2347⟩,⟨Z3422,(R (R Z7837 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z704 78),(R Z5212 u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u1 Z1663 1),Z5571,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2573 54),(R (R Z6480 u44 44) u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3642⟩,⟨⟨(R Z942 u20 20),(R Z5286 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1821,(R Z5703 u117 117),Z1821,Z1821⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6843 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R Z5292 u86 86),Z958,Z958⟩,⟨Z1830,(R Z5721 u117 117),Z1830,Z1830⟩,⟨(R u57 Z2941 57),(R (R Z6865 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4555,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1253 57),Z5384,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2068 120),Z5852,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3209 126),(R (R Z7508 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z529,Z4825,Z529,Z529⟩,⟨Z1461,Z5481,Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z6224,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,(R Z7852 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5217 u86 86),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6500,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4209 u86 86),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5314,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5768,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2961 121),Z7003,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4667,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5407,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z5984,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),(R Z7630 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z575,Z4861,Z575,Z575⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5510,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2425 u15 15),Z6292,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3498⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z5236 u86 86),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1737,Z5607,Z1737,Z1737⟩,⟨Z2656,(R Z6568 u28 28),Z2656,Z2656⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4263,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5339,Z1077,Z1077⟩,⟨Z1924,Z5796,Z1924,Z1924⟩,⟨(R u57 Z3032 57),(R (R Z7211 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z456,(R Z4772 u86 86),Z456,Z456⟩,⟨Z1372,Z5429,Z1372,Z1372⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z3328,(R (R Z7739 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4888,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1579 u15 15),Z5531,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6360,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3564⟩,⟨⟨(R u65 Z849 65),(R Z5256 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z5632,Z1758,Z1758⟩,⟨(R u54 Z2723 54),Z6652,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4387,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1146 7),(R Z5359 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z5822,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z483 78),Z4797,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1424,Z5455,Z1424,Z1424⟩,⟨Z2310,Z6128,Z2310,Z2310⟩,⟨Z3378,(R (R Z7791 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z687 78),(R Z5200 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5557,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z6436 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3610⟩,⟨⟨(R u84 Z904 84),(R (R Z5273 u86 86) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1793,Z5671,Z1793,Z1793⟩,⟨Z2842,(R (R Z6727 u44 44) u108 108),Z2842,Z2842⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3886,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z999 84),(R Z5297 u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1839 u44 44),(R Z5739 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2949 121),Z6920,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4567,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),Z5389,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R Z5859 u117 117),Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7535 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z538 79),Z4832,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5489,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6240,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3445⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5222 u86 86),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1698 65),Z5586,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R (R Z6520 u44 44) u108 108),Z2613,Z2613⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4221 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5320,Z1032,Z1032⟩,⟨Z1885,(R Z5775 u117 117),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4679 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R Z5414 u117 117),Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z6000,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),(R Z7649 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z586,Z4867,Z586,Z586⟩,⟨Z1555,Z5514,Z1555,Z1555⟩,⟨Z2433,Z6308,Z2433,Z2433⟩,Z3505⟩,⟨⟨(R u78 Z796 78),(R Z5241 u86 86),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1743,(R Z5613 u117 117),Z1743,Z1743⟩,⟨(R Z2661 u116 116),Z6584,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4297 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1083 54),Z5343,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1951,Z5801,Z1951,Z1951⟩,⟨(R u121 Z3046 121),(R (R Z7274 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4778 u86 86),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1381,Z5433,Z1381,Z1381⟩,⟨(R Z2212 u44 44),Z6072,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3339,(R Z7753 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4894 u117 117),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u79 Z1585 79),Z5541,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2503 u108 108),Z6376,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3570⟩,⟨⟨(R u65 Z856 65),(R Z5260 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,Z5638,Z1762,Z1762⟩,⟨Z2735,(R Z6668 u116 116),Z2735,Z2735⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4415,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1184,Z5367,Z1184,Z1184⟩,⟨(R u7 Z1996 7),Z5831,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3119 u116 116),(R (R (R Z7393 u44 44) u108 108) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z493,Z4807,Z493,Z493⟩,⟨(R u84 Z1429 84),Z5463,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6176,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5204 u86 86) u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1653,Z5561,Z1653,Z1653⟩,⟨(R Z2556 u117 117),Z6452,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3615⟩,⟨⟨(R Z915 u86 86),(R Z5278 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5681,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u120 Z2856 120),Z6757,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4025,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),(R Z5302 u86 86),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1845,(R Z5749 u117 117),Z1845,Z1845⟩,⟨(R u121 Z2953 121),Z6976,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4607 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5393 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z5871 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3258,(R Z7590 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z548,Z4837,Z548,Z548⟩,⟨Z1496,(R Z5495 u117 117),Z1496,Z1496⟩,⟨Z2403,(R Z6256 u28 28),Z2403,Z2403⟩,Z3469⟩,⟨⟨Z775,(R Z5227 u86 86),Z775,Z775⟩,⟨(R u65 Z1704 65),Z5591,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z6536 u28 28),Z2623,Z2623⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4233 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,Z5326,Z1046,Z1046⟩,⟨Z1895,Z5782,Z1895,Z1895⟩,⟨Z3018,(R (R Z7078 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4695 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6016 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3320,(R (R Z7682 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z595 u108 108),(R Z4872 u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1562,Z5519,Z1562,Z1562⟩,⟨(R u79 Z2440 79),Z6324,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3522⟩,⟨⟨(R u1 Z814 1),(R Z5246 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z5620,Z1750,Z1750⟩,⟨Z2665,Z6600,Z2665,Z2665⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1095 54),Z5347,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1971 u118 118),(R Z5807 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3056 121),Z7298,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4783 u86 86),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1389,Z5437,Z1389,Z1389⟩,⟨Z2234,Z6092,Z2234,Z2234⟩,⟨Z3353,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z679 78),Z4903,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1592,Z5546,Z1592,Z1592⟩,⟨Z2507,Z6404,Z2507,Z2507⟩,Z3577⟩,⟨⟨Z873,(R (R Z5264 u86 86) u117 117),Z873,Z873⟩,⟨Z1770,Z5645,Z1770,Z1770⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6688,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3803⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4439,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5373,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2041,Z5838,Z2041,Z2041⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7430 u44 44) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z515 u15 15),Z4813,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u84 Z1435 84),Z5468,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2344,Z6192,Z2344,Z2344⟩,⟨Z3412,(R (R Z7829 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z701 78),(R Z5209 u86 86),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1657,Z5567,Z1657,Z1657⟩,⟨(R u54 Z2567 54),Z6468,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3620⟩,⟨⟨(R Z938 u20 20),(R Z5283 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5692,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u120 Z2924 120),(R (R Z6802 u44 44) u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4191 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5308 u86 86) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5760,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2957 121),(R (R Z6988 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z360,Z4649,Z360,Z360⟩,⟨Z1288,(R Z5399 u117 117),Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z5968,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7601 u44 44) u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4848,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u126 Z1530 126),(R Z5504 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2413,Z6272,Z2413,Z2413⟩,Z3475⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R (R Z5231 u86 86) u117 117),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1726,Z5597,Z1726,Z1726⟩,⟨Z2634,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2634,Z2634⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4247 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117),Z5331,(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117),(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5790,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3022 57),(R (R Z7163 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R Z4768 u86 86),Z440,Z440⟩,⟨(R Z1365 u28 28),Z5424,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2185 u108 108),Z6036,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3324,(R (R Z7701 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z599,(R Z4879 u117 117),Z599,Z599⟩,⟨Z1571,Z5524,Z1571,Z1571⟩,⟨Z2454,Z6340,Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u65 Z840 65),(R Z5250 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,Z5626,Z1754,Z1754⟩,⟨Z2680,Z6632,Z2680,Z2680⟩,Z3758⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4367,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),Z5353,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z5816,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),Z7338,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4792,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1393,Z5442,Z1393,Z1393⟩,⟨(R Z2239 u108 108),Z6112,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3372,(R (R Z7778 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z683 78),(R Z5196 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1606,Z5552,Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6420,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨(R Z887 u20 20),(R Z5269 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,Z5652,Z1788,Z1788⟩,⟨Z2825,(R (R Z6700 u44 44) u108 108),Z2825,Z2825⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z4453 u117 117),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u57 Z1239 57),(R Z5378 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2053 u56 56),Z5845,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3199 126),Z7456,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z522,Z4819,Z522,Z522⟩,⟨(R u84 Z1440 84),Z5475,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2377 126),Z6208,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5213 u86 86),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1666 1),Z5572,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6484,Z2576,Z2576⟩,Z3644⟩,⟨⟨Z943,(R Z5287 u86 86),Z943,Z943⟩,⟨Z1822,(R Z5704 u117 117),Z1822,Z1822⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5293 u86 86),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1831,Z5726,Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R (R Z6874 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4561,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1254 57),Z5385,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2070 120),(R Z5853 u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7518 u44 44) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u79 Z531 79),Z4826,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1464,(R Z5484 u117 117),Z1464,Z1464⟩,⟨(R u126 Z2388 126),(R Z6228 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3433⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5218 u86 86) u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1692 65),Z5580,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6504,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3654⟩⟩,⟨⟨⟨Z35,(R Z4211 u86 86),Z35,Z35⟩,⟨Z1023,Z5316,Z1023,Z1023⟩,⟨Z1871,(R Z5770 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4671,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,(R Z5408 u117 117),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z5988,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),Z7631,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z577,Z4862,Z577,Z577⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5511,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2427 u15 15),Z6296,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3500⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5237 u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1739,Z5608,Z1739,Z1739⟩,⟨Z2657,Z6572,Z2657,Z2657⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4271,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5340,Z1079,Z1079⟩,⟨(R u54 Z1927 54),Z5797,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3033 57),(R (R Z7244 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z460,(R Z4773 u86 86),Z460,Z460⟩,⟨Z1373,Z5430,Z1373,Z1373⟩,⟨Z2202,Z6056,Z2202,Z2202⟩,⟨Z3333,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z625 u15 15),Z4889,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1580,Z5536,Z1580,Z1580⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6364 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3566⟩,⟨⟨(R u65 Z851 65),(R Z5257 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1759,Z5633,Z1759,Z1759⟩,⟨(R u54 Z2725 54),Z6656,(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z3764⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4399,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1148 7),Z5362,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z5823,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7364,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z484 78),Z4798,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1425 84),Z5457,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6136,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z689 78),(R Z5201 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5558,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6440,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3611⟩,⟨⟨(R u84 Z905 84),(R Z5275 u86 86),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1794,Z5673,Z1794,Z1794⟩,⟨Z2843,(R Z6738 u28 28),Z2843,Z2843⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3983 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1001 84),(R Z5298 u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1840 u44 44),Z5742,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2950 121),Z6923,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4583,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),Z5390,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),(R Z5864 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7548 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z543 u67 67),Z4833,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5490 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6244,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3446⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5223 u86 86),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1700 65),Z5588,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2616,Z6524,Z2616,Z2616⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4227 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,Z5321,Z1038,Z1038⟩,⟨Z1888,Z5777,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4687,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,Z5417,Z1340,Z1340⟩,⟨Z2131,Z6004,Z2131,Z2131⟩,⟨Z3317,(R (R Z7650 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z589,Z4868,Z589,Z589⟩,⟨Z1557,Z5515,Z1557,Z1557⟩,⟨(R u79 Z2434 79),(R Z6312 u28 28),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3506⟩,⟨⟨(R u78 Z797 78),(R Z5242 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1744,Z5616,Z1744,Z1744⟩,⟨(R Z2662 u116 116),(R (R Z6588 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4299 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5344,Z1088,Z1088⟩,⟨Z1954,Z5802,Z1954,Z1954⟩,⟨(R u121 Z3047 121),(R (R Z7287 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z469,(R Z4779 u86 86),Z469,Z469⟩,⟨Z1385,Z5434,Z1385,Z1385⟩,⟨(R Z2213 u44 44),Z6076,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3341,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z631 78),Z4897,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1586,Z5542,Z1586,Z1586⟩,⟨Z2504,Z6380,Z2504,Z2504⟩,Z3572⟩,⟨⟨Z859,(R Z5261 u86 86),Z859,Z859⟩,⟨Z1764,(R Z5639 u117 117),Z1764,Z1764⟩,⟨(R Z2745 u61 61),Z6672,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3794⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4419,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1196,(R Z5369 u117 117),Z1196,Z1196⟩,⟨(R u7 Z1997 7),(R Z5833 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u108 108),(R (R Z7407 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z503,Z4808,Z503,Z503⟩,⟨(R u84 Z1431 84),Z5464,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2321 u61 61),Z6180,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3388,(R (R Z7823 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z695 78),(R Z5206 u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1654,(R Z5562 u117 117),Z1654,Z1654⟩,⟨Z2560,(R Z6456 u28 28),Z2560,Z2560⟩,Z3616⟩,⟨⟨Z917,(R Z5279 u86 86),Z917,Z917⟩,⟨(R (R Z1814 u67 67) u103 103),Z5687,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z6760 u44 44) u108 108),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4027,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R (R Z5303 u86 86) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1848,Z5753,Z1848,Z1848⟩,⟨(R u121 Z2954 121),(R (R Z6978 u44 44) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4627,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5396,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2097 57),Z5956,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3259,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z551,Z4840,Z551,Z551⟩,⟨Z1497,Z5498,Z1497,Z1497⟩,⟨Z2404,Z6260,Z2404,Z2404⟩,Z3470⟩,⟨⟨Z776,(R Z5228 u86 86),Z776,Z776⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨Z2626,(R Z6544 u28 28),Z2626,Z2626⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4235 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1047,Z5327,Z1047,Z1047⟩,⟨Z1897,(R Z5784 u117 117),Z1897,Z1897⟩,⟨(R u57 Z3019 57),(R (R Z7091 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4715 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),Z5421,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6020,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3321,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z596 u108 108),Z4875,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1564,Z5520,Z1564,Z1564⟩,⟨(R u79 Z2443 79),Z6328,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3524⟩,⟨⟨(R u1 Z817 1),(R Z5247 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1751,(R Z5621 u117 117),Z1751,Z1751⟩,⟨Z2668,Z6604,Z2668,Z2668⟩,Z3754⟩⟩,⟨⟨⟨Z141,Z4331,Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5348 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u118 118),Z5810,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3057 121),(R (R Z7303 u44 44) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z476,Z4787,Z476,Z476⟩,⟨Z1390,Z5438,Z1390,Z1390⟩,⟨Z2235,(R Z6096 u116 116),Z2235,Z2235⟩,⟨Z3355,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z680 78),(R Z5193 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u79 Z1595 79),(R Z5547 u117 117),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 Z2509 57),Z6408,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3579⟩,⟨⟨Z881,(R Z5266 u86 86),Z881,Z881⟩,⟨Z1773,Z5646,Z1773,Z1773⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6692 u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3805⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4443,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5375,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2048,(R Z5839 u117 117),Z2048,Z2048⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7440 u44 44) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z518 u15 15),Z4814,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u84 Z1437 84),(R Z5469 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2345,(R Z6196 u28 28),Z2345,Z2345⟩,⟨Z3413,(R Z7830 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z702 78),(R Z5210 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1658,(R Z5568 u117 117),Z1658,Z1658⟩,⟨Z2570,Z6472,Z2570,Z2570⟩,Z3635⟩,⟨⟨(R Z940 u20 20),(R Z5284 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1818,(R Z5694 u117 117),Z1818,Z1818⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6808 u28 28),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4195 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5309 u86 86) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1867 u116 116),Z5761,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2958 121),(R Z6995 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,Z4651,Z387,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5402,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z5972,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3293 126),Z7615,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4853,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u126 Z1533 126),(R Z5505 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2415,Z6276,Z2415,Z2415⟩,Z3488⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5233 u86 86),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1729,Z5602,Z1729,Z1729⟩,⟨Z2637,(R (R (R Z6556 u28 28) u44 44) u108 108),Z2637,Z2637⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4251 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117),Z5334,(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5792 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3029 57),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z443,(R Z4769 u86 86),Z443,Z443⟩,⟨(R Z1366 u28 28),Z5425,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2186 u108 108),Z6040,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3325,(R (R Z7727 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z618,Z4882,Z618,Z618⟩,⟨(R Z1574 u15 15),Z5526,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2463,(R Z6344 u116 116),Z2463,Z2463⟩,Z3548⟩,⟨⟨(R u65 Z843 65),(R Z5252 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z5627,Z1755,Z1755⟩,⟨(R (R Z2689 u20 20) u56 56),Z6636,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3759⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4371,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1141 7),Z5354,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z5817,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3069,Z7340,Z3069,Z3069⟩⟩,⟨⟨Z480,Z4793,Z480,Z480⟩,⟨Z1421,Z5447,Z1421,Z1421⟩,⟨Z2241,Z6116,Z2241,Z2241⟩,⟨Z3373,(R (R Z7783 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z684 78),(R Z5197 u86 86),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1614,Z5553,Z1614,Z1614⟩,⟨(R u57 Z2521 57),Z6424,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3595⟩,⟨⟨(R u84 Z892 84),(R Z5270 u86 86),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1789,(R Z5659 u117 117),Z1789,Z1789⟩,⟨Z2836,(R Z6704 u116 116),Z2836,Z2836⟩,Z3824⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4455 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1242 57),Z5381,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2054 u56 56),Z5846,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3202 126),(R (R Z7457 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z523,Z4820,Z523,Z523⟩,⟨Z1443,Z5476,Z1443,Z1443⟩,⟨(R u126 Z2380 126),Z6212,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5214 u86 86),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u1 Z1669 1),(R Z5573 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u54 Z2579 54),(R Z6488 u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3645⟩,⟨⟨(R u84 Z945 84),(R (R Z5288 u86 86) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1824,Z5707,Z1824,Z1824⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6845 u28 28),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),(R (R Z5294 u86 86) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1834,(R Z5728 u117 117),Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4563,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R Z5386 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u120 Z2073 120),Z5856,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3211,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z532 79),Z4827,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5487,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6232,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3437⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5220 u86 86),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1694 65),(R Z5582 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),Z6508,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4217 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z5318,Z1025,Z1025⟩,⟨Z1876,Z5773,Z1876,Z1876⟩,⟨(R u121 Z2963 121),(R Z7025 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4673,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1337,Z5411,Z1337,Z1337⟩,⟨(R u121 Z2125 121),(R Z5992 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7639 u44 44) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z578,Z4863,Z578,Z578⟩,⟨Z1553,Z5512,Z1553,Z1553⟩,⟨Z2428,Z6300,Z2428,Z2428⟩,Z3501⟩,⟨⟨(R u79 Z790 79),(R Z5238 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1740,Z5611,Z1740,Z1740⟩,⟨Z2658,Z6576,Z2658,Z2658⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4289,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 Z1080 54),Z5341,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1928,(R Z5798 u117 117),Z1928,Z1928⟩,⟨(R u57 Z3034 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4774 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1374,Z5431,Z1374,Z1374⟩,⟨Z2207,Z6060,Z2207,Z2207⟩,⟨Z3334,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3334,Z3334⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4890 u117 117),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u79 Z1582 79),Z5537,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2501 u108 108),Z6368,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3568⟩,⟨⟨(R u65 Z853 65),(R Z5258 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,(R Z5634 u117 117),Z1760,Z1760⟩,⟨(R u54 Z2726 54),(R (R Z6660 u44 44) u108 108),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4405 u117 117),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u7 Z1149 7),Z5363,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R Z5824 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7379 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z485 78),Z4799,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1427,Z5458,Z1427,Z1427⟩,⟨(R (R Z2318 u46 46) u61 61),Z6152,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,(R (R Z7799 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z690 78),(R Z5202 u86 86),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1637,Z5559,Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R Z6444 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨(R u84 Z906 84),(R Z5276 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1799,Z5675,Z1799,Z1799⟩,⟨(R Z2848 u56 56),(R (R Z6744 u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3995,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),(R (R Z5299 u86 86) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1842 u44 44),(R Z5743 u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2951 121),(R (R Z6942 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4595,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z5391,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),(R Z5865 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7562 u44 44) u108 108) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R Z4834 u117 117),Z546,Z546⟩,⟨Z1481,Z5493,Z1481,Z1481⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,Z3447⟩,⟨⟨(R u79 Z754 79),(R Z5224 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1701 65),Z5589,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z6528 u116 116),Z2619,Z2619⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4229 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1041,Z5322,Z1041,Z1041⟩,⟨Z1893,Z5778,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7049 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4689,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5418,Z1341,Z1341⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨Z3318,Z7655,Z3318,Z3318⟩⟩,⟨⟨Z593,Z4869,Z593,Z593⟩,⟨Z1558,Z5516,Z1558,Z1558⟩,⟨(R u79 Z2437 79),Z6316,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3519⟩,⟨⟨(R u78 Z800 78),(R (R Z5243 u86 86) u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1746,Z5617,Z1746,Z1746⟩,⟨(R Z2663 u116 116),Z6592,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4307,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u54 Z1089 54),Z5345,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1957,(R Z5803 u117 117),Z1957,Z1957⟩,⟨(R u121 Z3048 121),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z470,(R (R Z4780 u86 86) u117 117),Z470,Z470⟩,⟨Z1387,Z5435,Z1387,Z1387⟩,⟨(R Z2214 u44 44),Z6080,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3351,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z632 78),(R Z4899 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u79 Z1589 79),Z5544,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R Z2505 u108 108),Z6392,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3574⟩,⟨⟨Z864,(R Z5262 u86 86),Z864,Z864⟩,⟨Z1765,Z5642,Z1765,Z1765⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6680,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4431,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),Z5371,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2030,(R Z5834 u117 117),Z2030,Z2030⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7419 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z509,(R Z4809 u117 117),Z509,Z509⟩,⟨Z1432,Z5466,Z1432,Z1432⟩,⟨Z2336,Z6184,Z2336,Z2336⟩,⟨Z3390,(R (R Z7827 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z699 78),(R Z5207 u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1655,Z5565,Z1655,Z1655⟩,⟨(R u54 Z2561 54),Z6460,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3618⟩,⟨⟨Z932,(R Z5280 u86 86),Z932,Z932⟩,⟨(R Z1815 u67 67),(R Z5689 u117 117),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u120 Z2912 120),(R Z6783 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),(R Z5305 u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1851,Z5754,Z1851,Z1851⟩,⟨(R u121 Z2955 121),Z6979,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4635 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),Z5397,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2099 57),Z5960,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3260,(R (R Z7595 u28 28) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z557,Z4843,Z557,Z557⟩,⟨Z1498,(R Z5499 u117 117),Z1498,Z1498⟩,⟨Z2407,Z6264,Z2407,Z2407⟩,Z3471⟩,⟨⟨Z777,(R Z5229 u86 86),Z777,Z777⟩,⟨Z1723,Z5593,Z1723,Z1723⟩,⟨Z2629,(R Z6548 u28 28),Z2629,Z2629⟩,Z3696⟩⟩,⟨⟨⟨Z61,(R (R Z4237 u86 86) u117 117),Z61,Z61⟩,⟨Z1049,Z5328,Z1049,Z1049⟩,⟨Z1902,(R Z5785 u117 117),Z1902,Z1902⟩,⟨(R u57 Z3020 57),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4719 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z5422,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6024 u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3322,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z597 u108 108),Z4876,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1566,Z5522,Z1566,Z1566⟩,⟨(R u79 Z2446 79),Z6332,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3545⟩,⟨⟨(R u1 Z823 1),(R Z5248 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,Z5624,Z1752,Z1752⟩,⟨Z2669,Z6620,Z2669,Z2669⟩,Z3756⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4343,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),Z5351,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u118 118),(R Z5812 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3058 121),(R Z7333 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z477 78),Z4788,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1391,(R Z5439 u117 117),Z1391,Z1391⟩,⟨(R Z2236 u108 108),Z6100,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3357,(R (R Z7768 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z681 78),(R Z5194 u86 86),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u79 Z1598 79),Z5550,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u57 Z2512 57),(R Z6412 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩,⟨⟨Z882,(R Z5267 u86 86),Z882,Z882⟩,⟨Z1782,(R Z5648 u117 117),Z1782,Z1782⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R (R Z6694 u44 44) u108 108) u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3820⟩⟩,⟨⟨⟨Z270,Z4445,Z270,Z270⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5376,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2051 u56 56),Z5842,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u126 Z3195 126),(R Z7444 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z519 u15 15),Z4815,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u84 Z1438 84),Z5472,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2346,Z6200,Z2346,Z2346⟩,⟨Z3417,Z7831,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z703 78),(R Z5211 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨(R u54 Z2572 54),Z6476,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3641⟩,⟨⟨(R Z941 u20 20),(R Z5285 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1819,Z5697,Z1819,Z1819⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z6835 u44 44) u108 108),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4197 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5312 u86 86),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5762,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2959 121),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4653,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5403,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5976,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3294 126),(R (R Z7627 u44 44) u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4855 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5508,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2418,Z6284,Z2418,Z2418⟩,Z3491⟩,⟨⟨(R Z783 u15 15),(R Z5234 u86 86),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1733,Z5603,Z1733,Z1733⟩,⟨Z2651,(R Z6560 u28 28),Z2651,Z2651⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4255,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1074 u69 69) u86 86) u117 117),Z5335,(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z1074 u69 69) u86 86) u117 117)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5794,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3030 57),(R Z7192 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z450,(R Z4770 u86 86),Z450,Z450⟩,⟨Z1368,Z5426,Z1368,Z1368⟩,⟨Z2187,Z6044,Z2187,Z2187⟩,⟨Z3326,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4883,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1577 u15 15),Z5527,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6348,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R u65 Z845 65),(R Z5253 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R Z5628 u117 117),Z1756,Z1756⟩,⟨(R (R Z2691 u20 20) u56 56),Z6644,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3760⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4375,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1143 7),Z5356,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R Z5819 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7353 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z481,Z4794,Z481,Z481⟩,⟨(R u84 Z1422 84),(R Z5450 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨Z3375,(R (R Z7787 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z685 78),(R Z5198 u86 86),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5554,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6428,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3596⟩,⟨⟨(R u84 Z894 84),(R Z5271 u86 86),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1790,Z5663,Z1790,Z1790⟩,⟨Z2839,Z6708,Z2839,Z2839⟩,Z3825⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4467,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1248 57),Z5382,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2055 u56 56),(R Z5848 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3203 126),(R (R Z7475 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4822 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1447,(R Z5477 u117 117),Z1447,Z1447⟩,⟨(R u126 Z2382 126),Z6216,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,(R (R Z7850 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5215 u86 86),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u1 Z1672 1),Z5576,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),Z6492,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3647⟩,⟨⟨(R u84 Z947 84),(R Z5290 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,(R Z5713 u117 117),Z1825,Z1825⟩,⟨(R u57 Z2939 57),(R (R Z6852 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33783 ok33783)
