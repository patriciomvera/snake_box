import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s38083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105537) (lf 7674593220167616217120) (lf 57349)) (node (lf 2080595991) (lf 13422362635) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651826838) (lf 117659824472116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 1103475378200330276) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 13490004101) (lf 3195179) (lf 936853188446388286) (lf 13490004101)) (node (lf 55528357404677) (lf 1080989263955099748) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115691389089) (lf 9150639002936354357302) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603336999258325028) (lf 6493974564656153624584) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11879587985) (lf 3375461) (lf 11879587985) (lf 11879587985)) (node (lf 15772016811) (lf 8486276978811053899804) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 8855473093253559795784) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 84671790792716) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143619768329) (lf 819740903148535836) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879686289) (lf 9150449846254446313516) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 8855491115348650704982) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 108861583835156) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204359) (lf 3227913) (lf 7674737335355692335136) (lf 1204359)) (node (lf 8191210140627843104918) (lf 119852807847947) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280857) (lf 8855473082258443518004) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364418591) (lf 1103478677137915946) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 80999653353768227677749252) (lf 3424565) (lf 114361960628286) (lf 80999653353768227677749252)) (node (lf 99517413499013) (lf 8412490000317058220056) (lf 99517413499013) (lf 99517413499013)) (node (lf 6644359235) (lf 1080969471202000960) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012120989734) (lf 91268592222216) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 12013723795) (lf 3375473) (lf 12013723795) (lf 12013723795)) (node (lf 97318390243469) (lf 105563585773596) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 17046683724) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058063) (lf 882806691430170636) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715631349909) (lf 810742494416699403) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282405043) (lf 128654404042796) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 8855491123045232099428) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 90170020102166) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483134469) (lf 3227925) (lf 108862657576996) (lf 2483134469)) (node (lf 12953329823) (lf 15301959780) (lf 12953329823) (lf 12953329823)) (node (lf 35738356211743) (lf 9371846809433940754486) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699612319) (lf 16443621486) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1187975) (lf 3522881) (lf 8191291228506517274698) (lf 1187975)) (node (lf 15503646887) (lf 9150449835259330035736) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 8855419045659984740416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098570) (lf 7305793433487435923464) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516339658901) (lf 3539321) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 128653330300956) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478159274122) (lf 119861129461846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372022478413690945710) (lf 7305604288900155785236) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120407194837147) (lf 12080021511) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740181) (lf 9371972904725949218860) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 1103490769484300296) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924214) (lf 7453367393773962166294) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1105927) (lf 3440925) (lf 828759099868315690) (lf 1105927)) (node (lf 3422871587) (lf 981902375571374166) (lf 3422871587) (lf 3422871587)) (node (lf 140200686117023) (lf 8486466144289054965814) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181459523) (lf 6124985639985762959368) (lf 7181459523) (lf 7181459523))) (node (node (lf 2214731789) (lf 3178833) (lf 2214731789) (lf 2214731789)) (node (lf 96768164659336) (lf 9371909843336049639448) (lf 96768164659336) (lf 96768164659336)) (node (lf 98530627489893313900199942) (lf 119860189937736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062978719843958954) (lf 7453151215494289850380) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 84023517438318590189256710) (lf 774702701744422923) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 98967589650476) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989323) (lf 136354743648356) (lf 6375989323) (lf 6375989323)) (node (lf 9445818464107209818288) (lf 6494019607249497178132) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1946329101) (lf 12214255627) (lf 1946329101) (lf 1946329101)) (node (lf 11437512784544503480342) (lf 8043645206227906461748) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2040023) (lf 16442884116) (lf 2040023) (lf 2040023)) (node (lf 140204310388927) (lf 7305658335394219212826) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 548869) (lf 3227907) (lf 96767761055776) (lf 548869)) (node (lf 6375596055) (lf 1026930675263766600) (lf 6375596055) (lf 6375596055)) (node (lf 101717107974297) (lf 128654940913716) (lf 101717107974297) (lf 101717107974297)) (node (lf 122060489244826) (lf 1103492970386636836) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 7379382255801213173892) (lf 3375405) (lf 999906881764573252) (lf 7379382255801213173892)) (node (lf 10773348923200854310916) (lf 1080992560946429963) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197630113) (lf 900825483691229248) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820260036) (lf 87970057289736) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (node (lf 26941055131685) (lf 7379508363183486566428) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 9150639012831959007304) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 7305631306099873546252) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1261025489527685128) (lf 85767007469579) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 132503030833297) (lf 8412616112101741101100) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843385361) (lf 8634103167064992415834) (lf 62127843385361) (lf 62127843385361)) (node (lf 2040053) (lf 122055723565076) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1335435) (lf 3178765) (lf 828755800930730020) (lf 1335435)) (node (lf 35736342732817) (lf 136348502523980) (lf 35736342732817) (lf 35736342732817)) (node (lf 9150449853405433594008) (lf 105565330604086) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12913288357382309134366) (lf 1103512762401538096) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 95118293082253) (lf 3359031) (lf 8191246189211708604484) (lf 95118293082253)) (node (lf 8412526040113556504708) (lf 9371720692151699734552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 119859653066816) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 7231916385199915925512) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 792728653582860428) (lf 109961632350236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 58829040083011) (lf 1144031961552699468) (lf 58829040083011) (lf 58829040083011)) (node (lf 140203773485287) (lf 107761535320076) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12416393365) (lf 11543085067) (lf 12416393365) (lf 12416393365)) (node (lf 1499315) (lf 8043744281021662281772) (lf 1499315) (lf 1499315)) (node (lf 6107586579) (lf 9372026978707803340900) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 7305676347593705472022) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630814725) (lf 3277079) (lf 936849888703545382) (lf 4630814725)) (node (lf 106113677893777) (lf 15436177510) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216672815) (lf 1026920777310109750) (lf 69823216672815) (lf 69823216672815)) (node (lf 2105567) (lf 6051162634893771505672) (lf 2105567) (lf 2105567))) (node (node (lf 1302667) (lf 3162439) (lf 130856782774366) (lf 1302667)) (node (lf 11879637157) (lf 10201169944) (lf 11879637157) (lf 11879637157)) (node (lf 109964384813188) (lf 9371972915721065496640) (lf 109964384813188) (lf 109964384813188)) (node (lf 13355938164155175485482) (lf 107761266884616) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 702645114753925252) (lf 3359103) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819243183) (lf 8043744272225569259548) (lf 12819243183) (lf 12819243183)) (node (lf 5167996997) (lf 131955757547606) (lf 5167996997) (lf 5167996997)) (node (lf 202317723713584) (lf 6493974571253223391252) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10671579283) (lf 981883684142137396) (lf 10671579283) (lf 10671579283)) (node (lf 1098979476296319124) (lf 9150666019036560490540) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104422856248573974) (lf 1103473177566429196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105589) (lf 7674737329858134196246) (lf 2105589) (lf 2105589)))) (node (node (node (lf 581639) (lf 3244321) (lf 12349423658) (lf 581639)) (node (lf 11476983971) (lf 1117010364392734806) (lf 11476983971) (lf 11476983971)) (node (lf 17114325167) (lf 8412697182392592056374) (lf 17114325167) (lf 17114325167)) (node (lf 15369789635) (lf 7305577260705321746440) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288473609) (lf 3342675) (lf 3288473609) (lf 3288473609)) (node (lf 1400875) (lf 9371972893730832941080) (lf 1400875) (lf 1400875)) (node (lf 127007083520195) (lf 131954818023496) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906726061) (lf 6272568601973985820684) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615985504407) (lf 83567984181259) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446929) (lf 7379517379178834346028) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449862223) (lf 136354877866086) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 855785094202769428) (lf 974899) (lf 974899))) (node (node (lf 86322065875085) (lf 1080963973643681803) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015777091735) (lf 109963242962996) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040009) (lf 1103496267982045206) (lf 2040009) (lf 2040009)) (node (lf 1153061708850118846) (lf 96767358402586) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 548899) (lf 3326211) (lf 936849888300892192) (lf 548899)) (node (lf 12819112095) (lf 1117002667811340360) (lf 12819112095) (lf 12819112095)) (node (lf 12416639129) (lf 8855401024664405458996) (lf 12416639129) (lf 12416639129)) (node (lf 745549) (lf 1103475378334548006) (lf 745549) (lf 745549))) (node (node (lf 352267) (lf 3522861) (lf 13289062470) (lf 352267)) (node (lf 125905692565667) (lf 702645109854011416) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027620231053472) (lf 8486403099391829803072) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008066820014244) (lf 8191093033839028895752) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (node (lf 1351106279510458404) (lf 9371756723147742019612) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1477224663142137864) (lf 9372062992111659581512) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826438291535) (lf 8781388846397831544844) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 101715094462613) (lf 10470121500) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607889) (lf 981879282807177260) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595529) (lf 8634112174264247173210) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523817079) (lf 828750302432985110) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597603) (lf 3326221) (lf 882806693040783396) (lf 1597603)) (node (lf 10625612834976808796184) (lf 14362001419) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12013887643) (lf 9150449851752004452406) (lf 12013887643) (lf 12013887643)) (node (lf 14967070879) (lf 1103512763341062206) (lf 14967070879) (lf 14967070879))) (node (node (lf 774698310208405636) (lf 3522871) (lf 114362363281476) (lf 774698310208405636)) (node (lf 56628540203047) (lf 9371756720948718764056) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235342531) (lf 131954281152576) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 882806691161735176) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 29139004497941) (lf 3539315) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062946280693858444) (lf 9150485866255372320796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120410416439491) (lf 1080983764853276748) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203773485231) (lf 130851279847436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12416393353) (lf 1026915282100977708) (lf 12416393353) (lf 12416393353)) (node (lf 1466515) (lf 9371909854331165917228) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 9150666050922397696102) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 891813891356016662) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 7453376409769309945894) (lf 13221568645)) (node (lf 10805780625) (lf 16107044871) (lf 10805780625) (lf 10805780625)) (node (lf 12953575607) (lf 119858981978166) (lf 12953575607) (lf 12953575607)) (node (lf 1712289) (lf 828739306377019400) (lf 1712289) (lf 1712289))) (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (node (lf 11879637129) (lf 125354526933016) (lf 11879637129) (lf 11879637129)) (node (lf 125357748953220) (lf 9150666030031676768320) (lf 125357748953220) (lf 125357748953220)) (node (lf 130307900137643) (lf 7674755336560062316552) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 810733705035423876) (lf 3473791) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040452267) (lf 8855464061865049227292) (lf 16040452267) (lf 16040452267)) (node (lf 5436448781) (lf 126458467762266) (lf 5436448781) (lf 5436448781)) (node (lf 132507192107185) (lf 7674566191972782178324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1286173) (lf 1116991672695062580) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 1103486371706159116) (lf 14967038151) (lf 14967038151)) (node (lf 2089087) (lf 7674755344256643710998) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3227941) (lf 12349472816) (lf 1630343)) (node (lf 15235113123) (lf 1026940571136852058) (lf 15235113123) (lf 15235113123)) (node (lf 9371810785588483047582) (lf 9150566945342316298294) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007331) (lf 828744803935240200) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436219409) (lf 3490135) (lf 5436219409) (lf 5436219409)) (node (lf 10994736874783047434250) (lf 8855491081263790243864) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 127007486173379) (lf 8855419050058031251528) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080994218402152620) (lf 7453160222693544607756) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6715326495144419672198) (lf 10201686040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11216124835161333661712) (lf 9150404810258172526636) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040730831) (lf 139653681234026) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 999900282278887444) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 87971467575436) (lf 12885426187) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015642841255) (lf 9371846808334429126708) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 1103473178505953306) (lf 1794139) (lf 1794139)) (node (lf 17249067249) (lf 108861986488346) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7305793446681575456800) (lf 1204357)) (node (lf 14966579355) (lf 622603) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703129) (lf 8486484157588052852788) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909938767) (lf 1103496269055787046) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1400971) (lf 3260721) (lf 15973417070) (lf 1400971)) (node (lf 15369347237) (lf 7379472332187444281368) (lf 15369347237) (lf 15369347237)) (node (lf 5033730115) (lf 12885524544) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 7305658325498614562824) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 3457387) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292621) (lf 9150404801462079504412) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 15435874380) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735787) (lf 93467883945996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805780631) (lf 1080949679992307723) (lf 10805780631) (lf 10805780631)) (node (lf 3557187619) (lf 117659287601196) (lf 3557187619) (lf 3557187619)) (node (lf 132505178546321) (lf 9150666044325327929434) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800679) (lf 6272631657866327261206) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 7305793448880598712356) (lf 1409359877)) (node (lf 88521357631641) (lf 14630871130) (lf 88521357631641) (lf 88521357631641)) (node (lf 11946770586) (lf 8486403093894271664182) (lf 11946770586) (lf 11946770586)) (node (lf 17114587343) (lf 16443326538) (lf 17114587343) (lf 17114587343))) (node (node (lf 253969) (lf 3375425) (lf 114362497499206) (lf 253969)) (node (lf 12282290339) (lf 9150404799263056248856) (lf 12282290339) (lf 12282290339)) (node (lf 1613893) (lf 8412679173491640680512) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 12349145096) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 86321931657363) (lf 3424633) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 117658213859356) (lf 7449485359) (lf 7449485359)) (node (lf 981897982089117834) (lf 1053968763756265548) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9372026984762366017710) (lf 7674521155976508391444) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85232590831888008332066826) (lf 1116987274648551468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 169328347856916) (lf 8855419034664868462636) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761367) (lf 9372063014101892137072) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 1071957876451164182) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 11074183301) (lf 3244315) (lf 8191264187117543702566) (lf 11074183301)) (node (lf 2617548835) (lf 16643981323) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372719) (lf 131953610063926) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 7674476113383164837896) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695919) (lf 3162443) (lf 1695919) (lf 1695919)) (node (lf 12416491657) (lf 136349643374616) (lf 12416491657) (lf 12416491657)) (node (lf 56630151028807) (lf 1080973869248512072) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207851638955) (lf 130851011411976) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47830836387863) (lf 1105931) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 9150638988642703196188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 139652607492186) (lf 5436465223) (lf 5436465223)) (node (lf 141303419117745) (lf 90169885884436) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1946378261) (lf 900819985864507403) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579116744491030) (lf 9371765743541136310324) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976631447) (lf 1103472078591655956) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884563509310) (lf 828750302701420570) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 79791760533807327459983364) (lf 3260711) (lf 114361021104176) (lf 79791760533807327459983364)) (node (lf 55528357404707) (lf 1080983766665396314) (lf 55528357404707) (lf 55528357404707)) (node (lf 175926223028256) (lf 9150611981338590085174) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 82472499068936) (lf 1876069) (lf 1876069))) (node (node (lf 14026940557) (lf 3277151) (lf 14026940557) (lf 14026940557)) (node (lf 129204227498147) (lf 7379472334386467536924) (lf 129204227498147) (lf 129204227498147)) (node (lf 8486430125394151096454) (lf 8855464086054305038408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929871) (lf 828747003226963980) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7896026205551422750854) (lf 1080947482513244184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953460911) (lf 7896071249239915102252) (lf 12953460911) (lf 12953460911)) (node (lf 14966972615) (lf 8634058128869695373398) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 7674728321559367811092) (lf 2007219) (lf 2007219))) (node (node (lf 2214846491) (lf 1116998268757737479) (lf 2214846491) (lf 2214846491)) (node (lf 7010591510958326464662) (lf 1035926877187440692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905995) (lf 1103489671583268896) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 6494001599448057430048) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 8191102054232423186464) (lf 90117)) (node (lf 4228112411) (lf 13422911560) (lf 4228112411) (lf 4228112411)) (node (lf 9076653868811560468630) (lf 119858847760436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 1103478676735262756) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 10268844169) (lf 3244331) (lf 12752191550) (lf 10268844169)) (node (lf 55528894275589) (lf 1080989262411497483) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691323553) (lf 9150666024534118629430) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 828750301493461000) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14027071633) (lf 3391845) (lf 14027071633) (lf 14027071633)) (node (lf 15771984035) (lf 8633850931400998748188) (lf 15771984035) (lf 15771984035)) (node (lf 44535120453701) (lf 9150620998433449492552) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574799) (lf 8781343810401557757964) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 18143619751945) (lf 819740897712504843) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686381) (lf 900814488574951468) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434569) (lf 9150666042126304673878) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 7674755343157132083220) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335431) (lf 3260681) (lf 108862389141536) (lf 1335431)) (node (lf 1318945) (lf 125351037075467) (lf 1318945) (lf 1318945)) (node (lf 12953526425) (lf 9371981916323250487348) (lf 12953526425) (lf 12953526425)) (node (lf 12913148743045081579550) (lf 16443064362) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 81000833945388945089052676) (lf 3473717) (lf 8781587032269226901566) (lf 81000833945388945089052676)) (node (lf 125906229502117) (lf 8633850929201975492632) (lf 125906229502117) (lf 125906229502117)) (node (lf 5570650179) (lf 1116998268757835840) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526599) (lf 6494019600652427411464) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 3408241) (lf 14161207443) (lf 14161207443)) (node (lf 130304007577765) (lf 8486367050803601473564) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399305) (lf 981902372551442508) (lf 14027399305) (lf 14027399305)) (node (lf 132507192058031) (lf 891813890684928012) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805780629) (lf 819749699241558060) (lf 10805780629) (lf 10805780629)) (node (lf 1482931) (lf 131952938975276) (lf 1482931) (lf 1482931)) (node (lf 5839151171) (lf 9150639028225121796196) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 828753600967917590) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 114360215797796) (lf 4630618117)) (node (lf 88521223381137) (lf 15435874311) (lf 88521223381137) (lf 88521223381137)) (node (lf 69823350956087) (lf 12214435894) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699579599) (lf 5460866824533992112136) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1302673) (lf 3547567) (lf 114362765934666) (lf 1302673)) (node (lf 127005875298467) (lf 109961363914776) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571876035) (lf 8634103152771341254720) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098538) (lf 7453367386077380771848) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 99516071190661) (lf 3187075) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 131951865233436) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921925) (lf 125358687682646) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 7674539170375017906196) (lf 1974385) (lf 1974385))) (node (node (lf 10537361555) (lf 12080701492) (lf 10537361555) (lf 10537361555)) (node (lf 99517816152213) (lf 9150620983040286703660) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672326) (lf 16442785800) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3080313) (lf 7674728322658879438870) (lf 3080313) (lf 3080313)))) (node (node (node (lf 73735) (lf 3522845) (lf 96768432144426) (lf 73735)) (node (lf 6644097059) (lf 1026938371845161046) (lf 6644097059) (lf 6644097059)) (node (lf 12819292335) (lf 8855401025763917086774) (lf 12819292335) (lf 12819292335)) (node (lf 7181459491) (lf 6493920521460625080328) (lf 7181459491) (lf 7181459491))) (node (node (lf 3288473613) (lf 3244369) (lf 3288473613) (lf 3288473613)) (node (lf 101166211170440) (lf 9150566928849641881624) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217785703672605851654) (lf 125357748158536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 7674512144379207122956) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84023517546408279848181766) (lf 810731504870522904) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737416605713) (lf 8043591158634331406380) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731147) (lf 139653278580836) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731607728) (lf 828755799856988180) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10477894764999764770828) (lf 12214951990) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015777091763) (lf 8486367063997741006900) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761433) (lf 1103473178237517846) (lf 1761433) (lf 1761433)) (node (lf 140204310257855) (lf 8191102050933888303130) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 286727) (lf 3260675) (lf 855785095008075808) (lf 286727)) (node (lf 6375858207) (lf 1080973869248479239) (lf 6375858207) (lf 6375858207)) (node (lf 136901614297269) (lf 131953475846196) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060489179290) (lf 1103503965503078436) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1138699) (lf 3391789) (lf 13154844740) (lf 1138699)) (node (lf 11611185315) (lf 1144042956669141003) (lf 11611185315) (lf 11611185315)) (node (lf 869299194036617376) (lf 109964048269376) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099008066820260004) (lf 6272631650169745866760) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 26941055131661) (lf 98966515908636) (lf 26941055131661) (lf 26941055131661)) (node (lf 1477224663142154308) (lf 9371999941716876279880) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 61030076833839) (lf 7674566187574735667212) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1261025489527668744) (lf 10469212167) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953460881) (lf 9150485875051465343020) (lf 12953460881) (lf 12953460881)) (node (lf 12396576851988690042896) (lf 8855464095949909688410) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 130851816718356) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597579) (lf 3195149) (lf 93469494558756) (lf 1597579)) (node (lf 35736342700049) (lf 139646433067019) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819259563) (lf 7896071254737473241142) (lf 12819259563) (lf 12819259563)) (node (lf 14967070935) (lf 134703329247300) (lf 14967070935) (lf 14967070935))) (node (node (lf 95118293049477) (lf 3408183) (lf 108864805060676) (lf 95118293049477)) (node (lf 1368103) (lf 7084360455804573614104) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 125357211287616) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 7453277314084833198088) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 1062946280693907620) (lf 8486403079600620503068) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 58829979623499) (lf 1026940568519524428) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994831) (lf 108861046964236) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 101715631349897) (lf 963864887317676076) (lf 101715631349897) (lf 101715631349897)) (node (lf 12282388643) (lf 8412679162496524402732) (lf 12282388643) (lf 12282388643)) (node (lf 12470404365078690807826) (lf 9372063007504822370404) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130743) (lf 7305703369191469744150) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9463472261) (lf 3293463) (lf 12349390886) (lf 9463472261)) (node (lf 10805813393) (lf 15704580202) (lf 10805813393) (lf 10805813393)) (node (lf 69823216672799) (lf 1053942375476985910) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826977) (lf 6124949611188743929864) (lf 1826977) (lf 1826977))) (node (node (lf 1433739) (lf 3211591) (lf 1433739) (lf 1433739)) (node (lf 12416508069) (lf 1116976278525280280) (lf 12416508069) (lf 12416508069)) (node (lf 1026930679425286276) (lf 9150620994035402981440) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407546245347) (lf 7453376393276635529224) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 810733705035423890) (lf 3383707) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040468655) (lf 8412697168098940895260) (lf 16040468655) (lf 16040468655)) (node (lf 42336231399437) (lf 136353804124246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792661942320) (lf 828750302298767380) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14698143899) (lf 1026919677798285319) (lf 14698143899) (lf 14698143899)) (node (lf 9002839869819446395028) (lf 9372062976718496792620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038163) (lf 1103475376589717516) (lf 14967038163) (lf 14967038163)) (node (lf 2105581) (lf 8191246163922941165590) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1122439) (lf 3277089) (lf 107763548586026) (lf 1122439)) (node (lf 12013854883) (lf 1144031962157006934) (lf 12013854883) (lf 12013854883)) (node (lf 17114325151) (lf 8486484158687564480566) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 7674512142180183867400) (lf 15369789603) (lf 15369789603))) (node (node (lf 5435957257) (lf 3359063) (lf 5435957257) (lf 5435957257)) (node (lf 58826892337187) (lf 8855473066865280729112) (lf 58826892337187) (lf 58826892337187)) (node (lf 127007486189767) (lf 136352864600136) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177957) (lf 6493929530858903093260) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782161559) (lf 10200743943) (lf 118209782161559) (lf 118209782161559)) (node (lf 11215908654132681342992) (lf 100067101294636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 139653412798566) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 882806691967041556) (lf 811091) (lf 811091))) (node (node (lf 88521223348365) (lf 105558217064459) (lf 88521223348365) (lf 88521223348365)) (node (lf 135802505339063) (lf 8043681235024925491252) (lf 135802505339063) (lf 135802505339063)) (node (lf 1646745) (lf 16442900502) (lf 1646745) (lf 1646745)) (node (lf 1153061708849987774) (lf 882806692369694746) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 999900283084193824) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 1144024265575612488) (lf 14966595743) (lf 14966595743)) (node (lf 16711622839) (lf 9150548929844295155764) (lf 16711622839) (lf 16711622839)) (node (lf 745501) (lf 1103486373450989606) (lf 745501) (lf 745501))) (node (node (lf 614411) (lf 3178801) (lf 13557497930) (lf 614411)) (node (lf 125906229436579) (lf 85772107743256) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027619828400288) (lf 8633977051981774651456) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892455) (lf 90169080578056) (lf 1892455) (lf 1892455))) (node (node (lf 3422740499) (lf 3359083) (lf 3422740499) (lf 3422740499)) (node (lf 1351106279510458380) (lf 100066027552796) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912455614661) (lf 14362001484) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291503) (lf 7305658327697637818380) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893333) (lf 981870490002604060) (lf 10268893333) (lf 10268893333)) (node (lf 8855301943827497320592) (lf 1035922479140929580) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948559) (lf 8855473103149164445786) (lf 16174948559) (lf 16174948559)) (node (lf 8121147495) (lf 7305631311597431685142) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 891813892295540772) (lf 7158066364012550996100)) (node (lf 10625612834976808796176) (lf 14362435670) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12752142506) (lf 900819986133090358) (lf 12752142506) (lf 12752142506)) (node (lf 14967038159) (lf 1103490773510832196) (lf 14967038159) (lf 14967038159))) (node (node (lf 774704907479523466) (lf 3277119) (lf 122058944790596) (lf 774704907479523466)) (node (lf 10846928735012479320070) (lf 100065759117336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161633475) (lf 136352327729216) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 891813890416492552) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 29138736029701) (lf 3252619) (lf 29138736029701) (lf 29138736029701)) (node (lf 3288719403) (lf 10469605404) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 1053967664244621388) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773452495) (lf 6493929535256949604372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6789122479188201341064) (lf 1026915279751708683) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 8412697176895033917484) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 9372063008604333998182) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 936849887629803542) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 7674737338654227218470) (lf 10000375941)) (node (lf 12953329817) (lf 16107233392) (lf 12953329817) (lf 12953329817)) (node (lf 12953575599) (lf 125356540198966) (lf 12953575599) (lf 12953575599)) (node (lf 2105505) (lf 7231754255613330292744) (lf 2105505) (lf 2105505))) (node (node (lf 1695879) (lf 3424585) (lf 1695879) (lf 1695879)) (node (lf 12416508041) (lf 126454038577176) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 9372062987713613070400) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 111059801817096) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 9371972895929856196636) (lf 12819226791) (lf 12819226791)) (node (lf 5167947789) (lf 128657491050586) (lf 5167947789) (lf 5167947789)) (node (lf 141303419363505) (lf 87970862596116) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143888236565) (lf 1116991672963498036) (lf 18143888236565) (lf 18143888236565)) (node (lf 30239992635415) (lf 8043600170231632674868) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038103) (lf 16442818572) (lf 14967038103) (lf 14967038103)) (node (lf 69826438225983) (lf 114359276273686) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1122313) (lf 3162407) (lf 104465416306736) (lf 1122313)) (node (lf 8338730055520019054755) (lf 1053962166686400523) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581121) (lf 8486529194683838267446) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 7231799291609604079624) (lf 15772442819) (lf 15772442819))) (node (node (lf 9731940489) (lf 3539287) (lf 9731940489) (lf 9731940489)) (node (lf 11745468587) (lf 9150638986443679940632) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044291) (lf 9150566955237920948296) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 7674521151578461880332) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 963853892201398296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702701) (lf 9371765739143089799212) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 136355548954736) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 12349243412) (lf 2023669) (lf 2023669))) (node (node (lf 86321998758028) (lf 12886040640) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015642841239) (lf 12080218164) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087635) (lf 16442933274) (lf 6376087635) (lf 6376087635)) (node (lf 2105599) (lf 114359544709146) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 7674728328156437577760) (lf 1335429)) (node (lf 12819095703) (lf 1138764) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184565) (lf 8855419039062914973748) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451415) (lf 1103503965637296166) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1663115) (lf 3309873) (lf 107764890763326) (lf 1663115)) (node (lf 12148056197) (lf 774702703892070424) (lf 12148056197) (lf 12148056197)) (node (lf 5570601027) (lf 963875879145537600) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219142) (lf 7453232278088559411208) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 12013707411) (lf 3539307) (lf 12013707411) (lf 12013707411)) (node (lf 95119232770189) (lf 9371765730346996776988) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512009) (lf 15704342604) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090831) (lf 828759097855049740) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268893321) (lf 1116978478555529244) (lf 10268893321) (lf 10268893321)) (node (lf 3557187603) (lf 119858310889516) (lf 3557187603) (lf 3557187603)) (node (lf 16174948497) (lf 8634112179761805312100) (lf 16174948497) (lf 16174948497)) (node (lf 8523800663) (lf 6493992586751244533782) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 7674728330355460833316) (lf 2483101701)) (node (lf 106113677910173) (lf 15301640199) (lf 106113677910173) (lf 106113677910173)) (node (lf 104465551409306) (lf 8633977046484216512566) (lf 104465551409306) (lf 104465551409306)) (node (lf 17114587295) (lf 16443375696) (lf 17114587295) (lf 17114587295))) (node (node (lf 647215) (lf 3408193) (lf 122059079008326) (lf 647215)) (node (lf 15503515811) (lf 105563317338136) (lf 15503515811) (lf 15503515811)) (node (lf 55530505150531) (lf 9371909865326282195008) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 1071957875511640072) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 119857237147676) (lf 3154468903) (lf 3154468903)) (node (lf 1053955576127045770) (lf 1117019159478976588) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 82473304375316) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10404368998033136959498) (lf 1144008871808172043) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1387137825643986964) (lf 9150566939844758159404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470535) (lf 1103463281693196296) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 7674701301061115166742) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221666949) (lf 3277083) (lf 8191291208715307974694) (lf 13221666949)) (node (lf 2885984291) (lf 16644137080) (lf 2885984291) (lf 2885984291)) (node (lf 106115691372703) (lf 136351656640566) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 76974940848136) (lf 7181475939) (lf 7181475939))) (node (node (lf 7600842271574581133446) (lf 3195211) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416589961) (lf 139648178307096) (lf 12416589961) (lf 12416589961)) (node (lf 56630687899719) (lf 1117002666804346952) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071986469458690250) (lf 828743704692031500) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 47832447000599) (lf 117656804573195) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 9150666010240467468316) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 126459138850916) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011731837136) (lf 7305658332095684329492) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 18143888187405) (lf 100064618446902) (lf 18143888187405) (lf 18143888187405)) (node (lf 11437512784544503578662) (lf 7379562419573154644020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118211661586583) (lf 1103473178103300116) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884026638398) (lf 7231844337501482516506) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 9740205138888510980100) (lf 3309863) (lf 130853695766576) (lf 9740205138888510980100)) (node (lf 55528894275619) (lf 1117012563684425818) (lf 55528894275619) (lf 55528894275619)) (node (lf 1441187619047604256) (lf 9371972910223507357750) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 55531981545509) (lf 5903651732698609958920) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10805715081) (lf 3318163) (lf 10805715081) (lf 10805715081)) (node (lf 15772000427) (lf 774704902915325980) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 9150611991234194735176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856929839) (lf 7231817308207136849932) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1253401) (lf 1116976279532273688) (lf 1253401) (lf 1253401)) (node (lf 16174686383) (lf 8043645201829859950636) (lf 16174686383) (lf 16174686383)) (node (lf 16040714439) (lf 8634103164865969160278) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 107762072190996) (lf 2023651) (lf 2023651))) (node (node (lf 2214846487) (lf 1116998268757737483) (lf 2214846487) (lf 2214846487)) (node (lf 9076653869361651925158) (lf 1080962874132234292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1103496268653133856) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 828753601639006240) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 91270202834976) (lf 155653)) (node (lf 6375596059) (lf 963880280480464968) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719541) (lf 125356405981236) (lf 106115288719541) (lf 106115288719541)) (node (lf 120410684874907) (lf 1103486373316771876) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 13490069641) (lf 3260715) (lf 891820490707484740) (lf 13490069641)) (node (lf 10773132750418740527108) (lf 1144039658134208523) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197744817) (lf 9372026953419035902006) (lf 141300197744817) (lf 141300197744817)) (node (lf 195719848296484) (lf 7305631303900850290696) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 14027202705) (lf 3424613) (lf 14027202705) (lf 14027202705)) (node (lf 8633859947400709554314) (lf 9150359765465805717532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 9371981927318366765128) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574767) (lf 828750301761896460) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261025489527685140) (lf 864776894657298443) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106114751766673) (lf 109962706092076) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 9372062999808240975958) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 111060607123476) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597575) (lf 3293449) (lf 114359947362336) (lf 1597575)) (node (lf 35736342749209) (lf 128649974611979) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711688377) (lf 9372026952319524274228) (lf 16711688377) (lf 16711688377)) (node (lf 12913288357382577635358) (lf 1103496269726875696) (lf 12913288357382577635358) (lf 12913288357382577635358))) (node (node (lf 81000834017446539126980612) (lf 3506485) (lf 8781650082664010203198) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 8855211858086892765208) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277955) (lf 1144019866924712000) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 828755799051681800) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (node (lf 130304007577741) (lf 8855301932278463594524) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 1053959967663112268) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203907735759) (lf 12349177868) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101715094446217) (lf 94563100622859) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 136350985551916) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 9371999957110039068772) (lf 5839151123) (lf 5839151123)) (node (lf 17114800375) (lf 91269531746326) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2483200005) (lf 3162391) (lf 130852890460196) (lf 2483200005)) (node (lf 106113677893785) (lf 15436144742) (lf 106113677893785) (lf 106113677893785)) (node (lf 69823350956079) (lf 963870381587398710) (lf 69823350956079) (lf 69823350956079)) (node (lf 9371950412022486253726) (lf 5682227753418909384712) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1433745) (lf 3178821) (lf 122059750096976) (lf 1433745)) (node (lf 127005875364007) (lf 9150485864056349065240) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 8855464081656258527296) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545428901930) (lf 7674728314962298044424) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 99516339626117) (lf 3219847) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702699) (lf 136349911810076) (lf 11879702699) (lf 11879702699)) (node (lf 5436448843) (lf 126458199326806) (lf 5436448843) (lf 5436448843)) (node (lf 62129856716849) (lf 84672327663636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120407060603027) (lf 12080021515) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 9371981911925203976236) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 1103464381473275916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018041) (lf 8191237156723686408214) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 188423) (lf 3178785) (lf 882806693443436586) (lf 188423)) (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 12819292319) (lf 9150548930943806783542) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 828743704423596040) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957261) (lf 3342673) (lf 5435957261) (lf 5435957261)) (node (lf 101166882275464) (lf 8855464059666025971736) (lf 101166882275464) (lf 101166882275464)) (node (lf 98531217821735768159698950) (lf 126457259802696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 81373255860236) (lf 16175177963) (lf 16175177963))) (node (node (lf 84023517546408279781031942) (lf 819738704125280280) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446957) (lf 9150395803058917769260) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989319) (lf 128658296356966) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011597390000) (lf 828759098391920660) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 88521223397525) (lf 963870384875814966) (lf 88521223397525) (lf 88521223397525)) (node (lf 101717107957911) (lf 8855301945472603127860) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430052505) (lf 1103489670912180246) (lf 14430052505) (lf 14430052505)) (node (lf 140203773386943) (lf 7231889373497756303386) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286739) (lf 3293443) (lf 882806692772347936) (lf 286739)) (node (lf 10805829787) (lf 1080973870792310856) (lf 10805829787) (lf 10805829787)) (node (lf 12953526455) (lf 136351522422836) (lf 12953526455) (lf 12953526455)) (node (lf 120410617757850) (lf 16443015204) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 106507) (lf 3440941) (lf 1071964475802632260) (lf 106507)) (node (lf 12148056227) (lf 1144050653250650119) (lf 12148056227) (lf 12148056227)) (node (lf 1153027620231119024) (lf 8043681241621995257920) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099004218327990436) (lf 6493992579054663139336) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (node (lf 24741897609229) (lf 8412526031313100505116) (lf 24741897609229) (lf 24741897609229)) (node (lf 1477220814650114056) (lf 9150666034429723279432) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826438324303) (lf 828752500785184780) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88520954929301) (lf 10470088732) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174817457) (lf 9371846803936382615596) (lf 16174817457) (lf 16174817457)) (node (lf 12396716465226540187664) (lf 9150612001129799385178) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007221) (lf 7305604289999667413014) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335443) (lf 3244301) (lf 828759099465662500) (lf 1335443)) (node (lf 87045020344130017658339344) (lf 14362001415) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819259547) (lf 8043645207327418089526) (lf 12819259547) (lf 12819259547)) (node (lf 14967070927) (lf 2007224) (lf 14967070927) (lf 14967070927))) (node (node (lf 6346382602072256233604) (lf 3424567) (lf 111063828348996) (lf 6346382602072256233604)) (node (lf 30239724199971) (lf 98966247473176) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624729795) (lf 126456722931776) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 96766150443016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29138736029715) (lf 3391859) (lf 29138736029715) (lf 29138736029715)) (node (lf 1062946280693907596) (lf 8633977032190565351452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 99739700883462732043010058) (lf 1035947767908483148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994799) (lf 111060070252556) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805780617) (lf 981879282806915079) (lf 10805780617) (lf 10805780617)) (node (lf 12282388627) (lf 8855401020266358947884) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 9150639029324633423974) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 855785094336987158) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3326231) (lf 104464745218086) (lf 10000343173)) (node (lf 12953329821) (lf 15704342539) (lf 12953329821) (lf 12953329821)) (node (lf 11732417495893667069982) (lf 1116992771199696950) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17248805025) (lf 6272523563778688778248) (lf 17248805025) (lf 17248805025))) (node (node (lf 1695883) (lf 3227975) (lf 1695883) (lf 1695883)) (node (lf 11208532105) (lf 117657945423896) (lf 11208532105) (lf 11208532105)) (node (lf 1026930679425286276) (lf 8855491103254022799424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407546245323) (lf 7674737322161552801800) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 810731505810817156) (lf 3408255) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11745452199) (lf 8855419025868775440412) (lf 11745452199) (lf 11745452199)) (node (lf 5436448837) (lf 139652339056726) (lf 5436448837) (lf 5436448837)) (node (lf 202317723467824) (lf 7231844334202947633172) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14698111123) (lf 1026919677798285323) (lf 14698111123) (lf 14698111123)) (node (lf 1098977826827436180) (lf 7379517383576880857140) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430134471) (lf 1103478675124649996) (lf 14430134471) (lf 14430134471)) (node (lf 2007277) (lf 108861718052886) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1237127) (lf 3178789) (lf 111062083518506) (lf 1237127)) (node (lf 15235080355) (lf 1026940568519524359) (lf 15235080355) (lf 15235080355)) (node (lf 140200551833775) (lf 8634058111277509328950) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772475619) (lf 81372987424776) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288604689) (lf 3408215) (lf 3288604689) (lf 3288604689)) (node (lf 10994466657705893576714) (lf 9150620972045170425880) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127008023060679) (lf 139651399532616) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177901) (lf 7231799293808627335180) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782145171) (lf 10201653272) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124826914795126800) (lf 8043600165833586163756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448519) (lf 131957099724906) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 891813891221798932) (lf 811059) (lf 811059))) (node (node (lf 720662262378037388) (lf 12885426183) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 101717107859607) (lf 8486403092794760036404) (lf 101717107859607) (lf 101717107859607)) (node (lf 2039961) (lf 1103512760656707606) (lf 2039961) (lf 2039961)) (node (lf 1153061708313116862) (lf 12349292570) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 12349341728) (lf 1106053)) (node (lf 10671579287) (lf 622599) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297241) (lf 9371909858729212428340) (lf 136901614297241) (lf 136901614297241)) (node (lf 630813) (lf 1103489671985922086) (lf 630813) (lf 630813))) (node (node (lf 1155211) (lf 3211569) (lf 13960151120) (lf 1155211)) (node (lf 12148121765) (lf 9150287705672744402968) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 8855337980866691924032) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 828753600028393480) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 5570224147) (lf 3391851) (lf 5570224147) (lf 5570224147)) (node (lf 1351104630041640972) (lf 8412535038512355262492) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13490512069) (lf 14630469708) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332299202606) (lf 8191102043237306908684) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 88520954929289) (lf 1026906483658555403) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 1116987273641558060) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 8855491117547673960538) (lf 16174948553) (lf 16174948553)) (node (lf 8121147479) (lf 7674566193072293806102) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1089541) (lf 3211535) (lf 12349374500) (lf 1089541)) (node (lf 10625612834976808763408) (lf 14630838362) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12752142490) (lf 109963377180726) (lf 12752142490) (lf 12752142490)) (node (lf 17114587351) (lf 16443277380) (lf 17114587351) (lf 17114587351))) (node (node (lf 774704907278172292) (lf 3309887) (lf 130855037943876) (lf 774704907278172292)) (node (lf 10847144907794593103878) (lf 8412535036313332006936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235375299) (lf 139650862661696) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 936849886690279432) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10182728842672787832836) (lf 3375481) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288719399) (lf 1026906483658948636) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 1117018059967332428) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773452463) (lf 828744804740546580) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 1053936877918584843) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 8486484153190006341676) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 9150666053121420951658) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 999900282413105174) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074117765) (lf 3162395) (lf 8191246172719034187814) (lf 11074117765)) (node (lf 12953329809) (lf 16107044875) (lf 12953329809) (lf 12953329809)) (node (lf 12953575583) (lf 126456051843126) (lf 12953575583) (lf 12953575583)) (node (lf 140752388227232) (lf 7305541231908302716936) (lf 140752388227232) (lf 140752388227232))) (node (node (lf 1433759) (lf 3457353) (lf 1433759) (lf 1433759)) (node (lf 12416589989) (lf 128653061865496) (lf 12416589989) (lf 12416589989)) (node (lf 47833655337027) (lf 13422395464) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962027) (lf 114358336749576) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 47830433718291) (lf 3539327) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 8855473069064303984668) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 131956025983066) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 6272631656766815633428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888236557) (lf 900819985864507399) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638307581975) (lf 8412535051706494795828) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650887) (lf 1103464382010146836) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884563640414) (lf 122055857782806) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 40133852274697) (lf 3211559) (lf 107763951239216) (lf 40133852274697)) (node (lf 1351717) (lf 1053962168901124186) (lf 1351717) (lf 1351717)) (node (lf 35738356162593) (lf 8634103147273783115830) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 7305586267904576503816) (lf 15772442787) (lf 15772442787))) (node (node (lf 10805715085) (lf 3391835) (lf 10805715085) (lf 10805715085)) (node (lf 129204361732267) (lf 9150666008041444212760) (lf 129204361732267) (lf 129204361732267)) (node (lf 127008023109831) (lf 8486529204579442917448) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929895) (lf 82472767504396) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7896026202252887867526) (lf 1026904284635267079) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106114751783085) (lf 7379562415175108132908) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 139654083887216) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 7305793440084505690132) (lf 2007267) (lf 2007267))) (node (node (lf 87971467526284) (lf 963875882433953856) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015642742935) (lf 981883680853688372) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087627) (lf 1103472079396962336) (lf 6376087627) (lf 6376087627)) (node (lf 17249067201) (lf 6125057710773940551712) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 8191237162221244547104) (lf 1597573)) (node (lf 14966579351) (lf 117656804573260) (lf 14966579351) (lf 14966579351)) (node (lf 12416622745) (lf 9371927873127721943092) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451407) (lf 16443031590) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1155085) (lf 3375413) (lf 108864402407486) (lf 1155085)) (node (lf 15369412773) (lf 94568200896536) (lf 15369412773) (lf 15369412773)) (node (lf 5033746499) (lf 981890277923455040) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 7674593206973476683784) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 130303739125925) (lf 7379562406379015110684) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399365) (lf 16107044940) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090799) (lf 96766418878476) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12416393367) (lf 1116978478823964700) (lf 12416393367) (lf 12416393367)) (node (lf 3691405347) (lf 125355869110316) (lf 3691405347) (lf 3691405347)) (node (lf 1080978823360086160) (lf 9150621013826612281444) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523800631) (lf 7305649325995941199894) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 107763145932836) (lf 4630585349)) (node (lf 10805829789) (lf 15301927012) (lf 10805829789) (lf 10805829789)) (node (lf 1564735) (lf 8855337975369133785142) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 16443490398) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 81605370723245044590002182) (lf 3440961) (lf 8781650087062056714310) (lf 81605370723245044590002182)) (node (lf 12282355879) (lf 8412580072309605793816) (lf 12282355879) (lf 12282355879)) (node (lf 55530505183301) (lf 8412697187890150195264) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 104462731952136) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626131) (lf 3473785) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 125354795368476) (lf 7449468971) (lf 7449468971)) (node (lf 1053962173398212746) (lf 1117024657037197388) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9372026984762365821102) (lf 828747003763834900) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87421711769747) (lf 900818886352863239) (lf 87421711769747) (lf 87421711769747)) (node (lf 169328347742228) (lf 8634103141776224976940) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641470487) (lf 1103472077786349576) (lf 52232641470487) (lf 52232641470487)) (node (lf 25233924214) (lf 104463671476246) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 13221798021) (lf 3326235) (lf 114360350015526) (lf 13221798021)) (node (lf 6644080675) (lf 17046757502) (lf 6644080675) (lf 6644080675)) (node (lf 140200686117047) (lf 139650191573046) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181492323) (lf 5682263782215928414216) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187857) (lf 3244363) (lf 1187857) (lf 1187857)) (node (lf 828759099600830600) (lf 8412679151501408124952) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630687883331) (lf 1144024264971223112) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071986469458690218) (lf 7231790286609372577804) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 47832447049751) (lf 126452897726475) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622125) (lf 9372026939125384740892) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 128658162139236) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837104) (lf 8191102047635353419796) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214830101) (lf 12214255623) (lf 2214830101) (lf 2214830101)) (node (lf 11437512784544503578646) (lf 105565196386356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 1103486372243030036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884494345342271550) (lf 7305631313796454940698) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9740205143286557491204) (lf 3326247) (lf 882809992917844030) (lf 9740205143286557491204)) (node (lf 29140078338053) (lf 1053967664244621323) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926222913568) (lf 9150620988537844842550) (lf 175926222913568) (lf 175926222913568)) (node (lf 195719848542276) (lf 84671522357256) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 11879456905) (lf 3342687) (lf 11879456905) (lf 11879456905)) (node (lf 11745452195) (lf 94568469331996) (lf 11745452195) (lf 11745452195)) (node (lf 8486466157489772093574) (lf 9371972920119112007752) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826572574823) (lf 7305604284502109274124) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143619768341) (lf 1143997877296545816) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 8412580083304722071596) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040845519) (lf 8855464093750886432854) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 7674737328758622568468) (lf 2023635) (lf 2023635))) (node (node (lf 4228128799) (lf 109956263641095) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651925142) (lf 1116991671688069172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 16442982432) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105585) (lf 7305658338692754096160) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 8781397864592202580000) (lf 286725)) (node (lf 4228112407) (lf 981894675969933323) (lf 4228112407) (lf 4228112407)) (node (lf 12416639157) (lf 126455917625396) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244874) (lf 1103489671851704356) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 13490135177) (lf 3309867) (lf 936856486981271620) (lf 13490135177)) (node (lf 10773348927599370608674) (lf 1080992560946429959) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115288670369) (lf 9372062982216054931510) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497435301) (lf 7674566185375712411656) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7674638256168252833928) (lf 3457381) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1417261) (lf 9371720694350722990108) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 8855491107652069310536) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 7231844329804901122060) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1261021641035644936) (lf 900805692213133323) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 132504104607917) (lf 7896107278036934131756) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418129) (lf 8486529214475047567450) (lf 62127843418129) (lf 62127843418129)) (node (lf 1108019663920054450) (lf 114359142055956) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1204363) (lf 3326217) (lf 130852622024736) (lf 1204363)) (node (lf 35736342732825) (lf 131948912148491) (lf 35736342732825) (lf 35736342732825)) (node (lf 16711622809) (lf 9372062981116543303732) (lf 16711622809) (lf 16711622809)) (node (lf 12913288357382577569822) (lf 16443113520) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 86321394720901) (lf 3522869) (lf 130854635290686) (lf 86321394720901)) (node (lf 125906229436549) (lf 9150359763266782461976) (lf 125906229436549) (lf 125906229436549)) (node (lf 13624713411) (lf 117660629778496) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 93467615510536) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (node (lf 130303739076749) (lf 9371810766343270563868) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1117010363385823308) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 104463000387596) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268876937) (lf 11543085063) (lf 10268876937) (lf 10268876937)) (node (lf 12148170899) (lf 139649520484396) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 9150666049822886068324) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 6494019608349008805910) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630683653) (lf 3227927) (lf 93469628776486) (lf 4630683653)) (node (lf 10805813401) (lf 15435874315) (lf 10805813401) (lf 10805813401)) (node (lf 69823350956063) (lf 981884780365316150) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827025) (lf 5903588682303826657288) (lf 1827025) (lf 1827025))) (node (node (lf 1695889) (lf 3227973) (lf 130855843250256) (lf 1695889)) (node (lf 8486322024707295297670) (lf 9371846792941266337816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125357748953282) (lf 9150611986836148224064) (lf 125357748953282) (lf 125357748953282)) (node (lf 1630361895557480490) (lf 8191237149027105013768) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 139648446742556) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921869) (lf 128657222615126) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713616) (lf 6125039689778361270292) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14698127515) (lf 12080734260) (lf 14698127515) (lf 14698127515)) (node (lf 1098979476296319140) (lf 9150638997438796218412) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104419007622332438) (lf 1103472078054785036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153058410315284664) (lf 107762206408726) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 319495) (lf 3211553) (lf 891813892698193962) (lf 319495)) (node (lf 11476967587) (lf 1080981567373705302) (lf 11476967587) (lf 11476967587)) (node (lf 17114325175) (lf 9371909859828724056118) (lf 17114325175) (lf 17114325175)) (node (lf 15772459235) (lf 7231790284410349322248) (lf 15772459235) (lf 15772459235))) (node (node (lf 2214731785) (lf 3277139) (lf 2214731785) (lf 2214731785)) (node (lf 101166882259080) (lf 9150611964845915668504) (lf 101166882259080) (lf 101166882259080)) (node (lf 113812943986883) (lf 128656283091016) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906726117) (lf 6051207673089068548108) (lf 15906726117) (lf 15906726117))) (node (node (lf 100615582834835) (lf 83571944030232) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672337) (lf 9371756731943835041836) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449731143) (lf 131956831289446) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 96766955749396) (lf 974947) (lf 974947))) (node (node (lf 88521223397517) (lf 1026920777309929483) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015777091751) (lf 900818886621462580) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711868569) (lf 1103490770423824406) (lf 16711868569) (lf 16711868569)) (node (lf 1153061708850118878) (lf 7674611231267590848538) (lf 1153061708850118878) (lf 1153061708850118878))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 891813892027105312) (lf 548883)) (node (lf 10805829783) (lf 1080973869248479243) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184567) (lf 139650057355316) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 1103512761596231716) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 221195) (lf 3457325) (lf 936857586492899398) (lf 221195)) (node (lf 15369281699) (lf 1144050653250650123) (lf 15369281699) (lf 15369281699)) (node (lf 1153027620231119008) (lf 8412616123096857378880) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9003074083391570215076) (lf 828752500516749320) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (node (lf 26941055082509) (lf 8486313007608072929308) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477224663142154248) (lf 9372026963314640552008) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 69826438324271) (lf 90169349013516) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84122774184073) (lf 10469212171) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686353) (lf 11543347244) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 9371972930014716657754) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 6493974572352735019030) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3260685) (lf 96768029491236) (lf 1597587)) (node (lf 10625473221738958618640) (lf 14362402902) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819194011) (lf 8412580088802280210486) (lf 12819194011) (lf 12819194011)) (node (lf 17114587355) (lf 16443228222) (lf 17114587355) (lf 17114587355))) (node (node (lf 702640716170477700) (lf 3473719) (lf 8191291225207982391364) (lf 702640716170477700)) (node (lf 56628540137507) (lf 8486313005409049673752) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161600707) (lf 128655746220096) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 855785093397463048) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 29139004465171) (lf 3424627) (lf 29139004465171) (lf 29139004465171)) (node (lf 1062944631225090188) (lf 8855337961075482624028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99740291179273090748661770) (lf 1053962166686400588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485263) (lf 114358605185036) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12416458905) (lf 1026915279751708679) (lf 12416458905) (lf 12416458905)) (node (lf 1466531) (lf 9150548925446248644652) (lf 1466531) (lf 1466531)) (node (lf 14430134467) (lf 9371999958209550696550) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 882806692101259286) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 107763280150566) (lf 11074084997)) (node (lf 106113677861009) (lf 15704612970) (lf 106113677861009) (lf 106113677861009)) (node (lf 11732696719070564040734) (lf 117659958689846) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 2105553) (lf 6493884492663606050824) (lf 2105553) (lf 2105553))) (node (node (lf 1302663) (lf 3293511) (lf 1302663) (lf 1302663)) (node (lf 12416589991) (lf 119856968712216) (lf 12416589991) (lf 12416589991)) (node (lf 125357547602052) (lf 9150639008433912496192) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407546245291) (lf 108860778528776) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 810733704834072708) (lf 3441023) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226795) (lf 8634103132980131954716) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 125358956118106) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107217) (lf 7305631310497920057364) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8043492070650799079562) (lf 1080962874132037643) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1098979476296204436) (lf 100067638165556) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14430134423) (lf 134702523580428) (lf 14430134423) (lf 14430134423)) (node (lf 17181868268) (lf 8781541974282720559126) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 1368199) (lf 3195173) (lf 114360618450986) (lf 1368199)) (node (lf 12013887651) (lf 1026940568519524363) (lf 12013887651) (lf 12013887651)) (node (lf 140200551833759) (lf 8855419040162426601526) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 6493929528659879837704) (lf 15504007363) (lf 15504007363))) (node (node (lf 5436088337) (lf 3424599) (lf 5436088337) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 9371981900930087698456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211393151171) (lf 8486484168583169130568) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676909) (lf 7305586270103599759372) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782210711) (lf 10200743947) (lf 118209782210711) (lf 118209782210711)) (node (lf 11216124835161333678096) (lf 8412535047308448284716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966989007) (lf 136355146301546) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 936849887495585812) (lf 679987) (lf 679987))) (node (node (lf 87971467575444) (lf 12886007872) (lf 87971467575444) (lf 87971467575444)) (node (lf 135802102669463) (lf 8855337974269622157364) (lf 135802102669463) (lf 135802102669463)) (node (lf 136353804779672) (lf 1103472078994309146) (lf 136353804779672) (lf 136353804779672)) (node (lf 17249067257) (lf 107762474844186) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1071957877122252832) (lf 1138821)) (node (lf 12819095707) (lf 1105996) (lf 12819095707) (lf 12819095707)) (node (lf 12953526453) (lf 8412697181293080428596) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1103492970520854566) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3244337) (lf 14899675230) (lf 1269899)) (node (lf 11611185285) (lf 7084324427007554584600) (lf 11611185285) (lf 11611185285)) (node (lf 4765294659) (lf 9150485886046581620800) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 7231871349203642138632) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10134659219) (lf 3441003) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292645) (lf 8633895967397272535068) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 15301640268) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090855) (lf 828755799320117260) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715631349911) (lf 1053928081825431563) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691421747) (lf 1144008871808434220) (lf 3691421747) (lf 3691421747)) (node (lf 14027399313) (lf 9150639022727563657306) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 87970996813846) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3244303) (lf 104464611000356) (lf 872488965)) (node (lf 10625612834976674545680) (lf 14630469643) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 12752076954) (lf 8043681236124437119030) (lf 12752076954) (lf 12752076954)) (node (lf 14967038111) (lf 16443293766) (lf 14967038111) (lf 14967038111))) (node (node (lf 139271) (lf 3350935) (lf 8191291226307494019142) (lf 139271)) (node (lf 10847144912193109417990) (lf 8486322012608304431128) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8338874188302428700867) (lf 8043744292016778559552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 999900281473581064) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10182836931262867980292) (lf 3408249) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228259887) (lf 1080949679992700956) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 1144039658134208588) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372026984762366017742) (lf 7305586274501646270484) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10404098780955983101962) (lf 1080958476085460999) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 169328347856932) (lf 8634058105779951190060) (lf 169328347856932) (lf 169328347856932)) (node (lf 981902380672499858) (lf 9372063010803357253738) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 12349259798) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221601413) (lf 3195163) (lf 108862791794726) (lf 13221601413)) (node (lf 7084274890716363292816) (lf 16644104312) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114341567) (lf 128655075131446) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 7453115184498247565320) (lf 1859683) (lf 1859683))) (node (node (lf 1695903) (lf 3539273) (lf 1695903) (lf 1695903)) (node (lf 11879620745) (lf 131951596797976) (lf 11879620745) (lf 11879620745)) (node (lf 47834058006599) (lf 1053952271081635912) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411765419) (lf 122054918258696) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 30238650343447) (lf 83571943604235) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 9150620974244193681436) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 136354072559706) (lf 5436465227) (lf 5436465227)) (node (lf 132507057660081) (lf 6493992585651732906004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15944730714125) (lf 900819990092513334) (lf 15944730714125) (lf 15944730714125)) (node (lf 65424633159703) (lf 9150404814656219037748) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430036119) (lf 1103469879568367636) (lf 14430036119) (lf 14430036119)) (node (lf 1720444884563640382) (lf 130851950936086) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 9739988966106397196292) (lf 3227943) (lf 108863462883376) (lf 9739988966106397196292)) (node (lf 29140078338083) (lf 1080983764853276683) (lf 29140078338083) (lf 29140078338083)) (node (lf 175926223028272) (lf 8855464076158700388406) (lf 175926223028272) (lf 175926223028272)) (node (lf 8634112179769926238370) (lf 7674521149379438624776) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11879456909) (lf 3244383) (lf 11879456909) (lf 11879456909)) (node (lf 11611234467) (lf 9372062965723380514840) (lf 11611234467) (lf 11611234467)) (node (lf 7896134315035445444742) (lf 8634103157169387765832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574827) (lf 6125012663782550487052) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7896026205551489900678) (lf 1035911486239457304) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849709) (lf 105564659515436) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 139654620758136) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 7453367392674450538516) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 1080969473014235200) (lf 1302559) (lf 1302559)) (node (lf 135802505322663) (lf 1026919677798481972) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107586635) (lf 1103473178908606496) (lf 6107586635) (lf 6107586635)) (node (lf 17249018097) (lf 8191093047033168429088) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 107762877497376) (lf 1138823)) (node (lf 14966841503) (lf 119852807847943) (lf 14966841503) (lf 14966841503)) (node (lf 16711622837) (lf 9371972909123995729972) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418639) (lf 1103512761730449446) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 42334217805837) (lf 3391797) (lf 8781541996272953114686) (lf 42334217805837)) (node (lf 15369281669) (lf 8043555118842196099096) (lf 15369281669) (lf 15369281669)) (node (lf 5570617411) (lf 1026926274868248640) (lf 5570617411) (lf 5570617411)) (node (lf 13208400238163494748198) (lf 8191102041038283653128) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 130303739125901) (lf 864776895462899740) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 16643981388) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735783) (lf 855785093665898508) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520954912905) (lf 1144000075715018763) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405331) (lf 126455380754476) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 9371981942711529554020) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 8191093041535610290198) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 7674737337554715590692) (lf 1409392645)) (node (lf 10805829785) (lf 15301640203) (lf 10805829785) (lf 10805829785)) (node (lf 35738356211759) (lf 9150485880549023481910) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245099679) (lf 1103512765488545886) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1187979) (lf 3473729) (lf 130855172161606) (lf 1187979)) (node (lf 15503581351) (lf 8855301930079440338968) (lf 15503581351) (lf 15503581351)) (node (lf 11953832472922519257092) (lf 8634058116775067467840) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61030076604459) (lf 8781505937789120135176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 86321931657349) (lf 3506553) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228243495) (lf 126454307012636) (lf 4228243495) (lf 4228243495)) (node (lf 1053962173196812426) (lf 1144050653250650188) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9372026984762097385646) (lf 7231817312605183361044) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671595675) (lf 900818890849321012) (lf 10671595675) (lf 10671595675)) (node (lf 101716973740197) (lf 9150611975841031946284) (lf 101716973740197) (lf 101716973740197)) (node (lf 47834326425623) (lf 1103489669972656136) (lf 47834326425623) (lf 47834326425623)) (node (lf 25233924214) (lf 7305793441184017317910) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 130853024677926) (lf 7231862348606289805445)) (node (lf 2886000675) (lf 17046683659) (lf 2886000675) (lf 2886000675)) (node (lf 140200686117039) (lf 8043744286519220420662) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913024067) (lf 5903624711100845686792) (lf 6913024067) (lf 6913024067))) (node (node (lf 1140957193) (lf 3342667) (lf 1140957193) (lf 1140957193)) (node (lf 101166882275492) (lf 8855401009271242670104) (lf 101166882275492) (lf 101166882275492)) (node (lf 56630687948871) (lf 117661166649416) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071986469458493610) (lf 7305577262904345001996) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84022336846697872777953286) (lf 702645113813434392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688749) (lf 7379508371979579588652) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302214727) (lf 131956697071716) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919390896) (lf 91269397528596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214830093) (lf 12214919222) (lf 2214830093) (lf 2214830093)) (node (lf 11437512780695877238806) (lf 7896071253637961613364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761481) (lf 1103496267847827476) (lf 1761481) (lf 1761481)) (node (lf 141304358887615) (lf 7674566195271317061658) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9740205143287027277830) (lf 3162411) (lf 891817192172601406) (lf 9740205143287027277830)) (node (lf 55528894341157) (lf 1080989262411497479) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691389105) (lf 9371981917422762115126) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542244) (lf 6125039683181291503624) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 14026940553) (lf 3514795) (lf 14026940553) (lf 14026940553)) (node (lf 129204361715875) (lf 8043555121041219354652) (lf 129204361715875) (lf 129204361715875)) (node (lf 8486466157489704943750) (lf 8634112164368642523208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856897103) (lf 7674539165976971395084) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13745439023113) (lf 774704900767711243) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460909) (lf 8855301941074556616748) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297862) (lf 9371981935014948159574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 8191246162823429537812) (lf 2023603) (lf 2023603))) (node (node (lf 6375612447) (lf 13422878792) (lf 6375612447) (lf 6375612447)) (node (lf 9076626847213796245654) (lf 1144013269854945332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 1103473179177041956) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248952513) (lf 7453232291282698944544) (lf 17248952513) (lf 17248952513)))))))
set_option maxRecDepth 524288 in
private def p38083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b40bc408980d60222056c095015902ce04a80b282eb01b40ba417380da05ca344c78b0d111a463c586908d1b1e2c346468f8f161a3a1e4c78d07910f3e3c683ce878f1e341e347c78f121f1a86bc09721ad073e04b81ce89f701c427d44fd80e213f227bc07109ed46fe0c891bea20b1e3488250ff895a43fa879c05121e5433e03790ce815f07ac05752018fe61f3a8ffc06d041e065c0b8422d845a01da8b7c20f00da06348b751fd8ce600ca8fdc73106b1223e4518929111d47e60299176a34703a48d1419580da083c0ca8170a30f0cdc076847506d522068c38880a3ef012c0799176815f025407a80aea31f02548c751c1a382113a27fc07109fd47d62d6860ca3e71c648f8c7f10fd922d647d88b491bf22dc46f48559286215249cc08d01c60c3c02080a090f7004c49c887aa3df042c0be815e907300bc26742b580ce0ad205ec839017947b602580f322f947ae082856d01b547a608291e78ade036a8bfd17f014947961bc80daa3c70dec06d4843923a210a8f0c5950ec9476e07c81f4a303232440e485790ae232a8afc41107f5236e19d915e919b251446d43898712036a41bc0bd23020582419c0bd106620dc4a18933103a23348ed84e08a83026c2a051df80de0d1c06d51dd8a12162a8edc00900f500361ea800ca3b3174435b51d79042220a8eac55700c6127428384e2907b20f405e51d3817a20cc4a1881d00f54746031818102c1473e41088e2a39b20cc05e51cb871a12428b0d161056947068e080bc925b251c4968770a3931294264518b80c6462a8e3c181238b039c03fc06300fd470e0d481eea31700ec03b516d8302039c19a800c909711d41b7400d80c6212c47d887b05660034003916c9097018c412884b2315470641c88b3923a22ca42cc84710b145ce00980bd22e6201a443c8fb110d231e49988c6a37f045c8d748d1916e23428bfd17f017920d641a80bca1df02f42c690ef106546f68dd847c845b46ac11642ed81220bb2418c8e5116e20c28cfc09501ee0c848cf51bb91fe22f28dccc0912a72b540988b40927323ec40648f5928e23d247fc93b127120ee41d80bc91e323c447f8952a36f05f41dc514fa29e0eda8dad1a7076d46ce32c90e69293252c4a49152a36315c406d48cf81e6233a8d7c06d04360fa40b851ad8356120407d825690ff250c43f4877926621da8d5c869104324cc41051a380ce468a8d4c065017a46040b251a7a29e1efa8d2c881230e0db2884c04d2211468e01c807690572514415515ba2b60db2058c0950161206e40d89490fb1468686d8900a33f015405651918122019c12f919105de21d44a28880a33b0934249519b812a0154058c0f90161466603391908a7b026c29e517f9066250c41448cf812a012c0564873809601340f9480f813615ac29e480590e621ec402880f103a233c8bf5197906e02f28bfd17f00f5465649988cca32721ec47d88cea323097c15a518f860e02c28c6c49d0b8213928c5c077000a057a8c4c0a106d620ac8c3c9451129461604d91838ad6036a423c933108d46064238933106d226e407889aa2ff0024271517d812a02c2422c943108945ee032803b01ce06048acc077017a456440e485b923a216a8bcc51309954436886836aa2ef02540575169a2d221ca8bac94310e5215e4a288569193250c4645173928a20d28b8c865045d45be08b81709093212448e8878a2db057c03b916b908a45a64a1881c907f219c4a2883ea2cf203c43d5165849a19528b1c94d122b251c48a516190f602f4407883aa2bf097c159515d86d6456e05e889322b3250c419492792a21d2440ac815124d437614e910e91631e4486e48198fe21c7c3f4426d903222c2135c26b04da1e1a8a6d14d1291455e0b583fea2ab1e4c3de51538f221f628a8c7c10772453e49b889f928e227a8a3c78d228d204e49c8813117a11da8a6c81b126a1f028a5c35b08ed45263cf84db0b85451e1d083c8a28b1e243fb87c6a2871e443e051418f3a1f6289ec141227944fe45c88a9929622a289ec789074610841e448a1914211e440988bca27725244a5889ca2730e5c1dc513782b60f72497c92f0ee144d63d287e890a718e48954817902e214a899c47f0ec544c640988ad07b923ae4a588eaa25f10d421b83af060944b649d88a0a2570e441be80da8cef00b40178676a25309c41a88304a24f056c2e2512586d208ac23e434d869a0c12891c5a9224312fc00988c51286200a88fc7d50e8e44764a4894b1241446e3f787c6a2331e7422183daa22f006401784c8a22b10d421c809904ce0d3c182511388ae10d2888c09b0ae612b42a0510f8f1a105c1e3510d90e6250c449510b8fea1f3a884c06b01f6067c0445107923a2122882c3a3078d440e04c8438a20303340698032a1ff01c42b984f6a1fb01ac08181ad0a46022287dc0fb041e065412b50f98eb61d941a590f78afa036a87ac11d0b6d43ce07d806b035a148404450f1822e0522877c94311c143b61a5873ea1d71e3414e869085270a9c1498032a1d314ac36250e78f7e19fc872c9371207251c48150e38f0a1df410a821707f9438635690cea1bf163c2cb80daa1bb1efc3eb893521b7252c4a450d98f2a1f0286bc127039d43563cb87c0a1a71f043b483b6a1a30d943a650cf84d20d3416350cd86ca0c42865c4db0a15) (ReplayFast.packedGroup 6 0x4c8601b854701454c7e2fd852ca63b01640a6531b8d5a0b1a0dbc201022206da98cc099069e036a98bd17d0dde133a98ac807103d20de0328836a627017401953118fe61f9a987c0fb035a0222986c66f26171ed43c3488186660dac44082ec85df0ccc12d830905dd4c2610a811f02f14c1e2e893058af213f2970c57325c14c0e3619301887a0ba421952ff885a490297ec32525f703dc8be52f988a20ea421952f78c3a1c343ea52f58caa17ac2ce52f38afa43b2210c42107914bc632c867ea5df0dfc24952ed82820f22975c295078d4ba63fd87ce82a316b4304414b82a200640a552e78dee1f5a972c34f08e14b8e37287cea5c312b427c52df8cfa241448b52dd8fee1f3a268c6eb0ec9131e263801d09a14b6e25384c8a5b3229c1db52d7874610e296ac08d01220c4a969c2a307994b4620c83cea59f1ffc1c6875ca59b1ff43e752cb872e110c1ee488991fa2222964c2fb08711b1637b86c4a58f199c36d52c5849a123a961c1c70c114b063ff838d09254afe49b87c0a57b19ac3348032a5771df4303438981260244362437786ee0e2295cd2af0ca94ade393872501b64abc2cd8654a56b1c9c06d52b38f824ac68dd8478a55f092c11e80da86270d9418952ad86ae1cea955c89106294aa621e8478a54f0bec36e52a585f610ca951c26706094a86049809125294a7e47f8916a53b0dfc246529b8fc610d294cc56f252f166c06d52958cb61b1a949c09501ea036a948c4a50a2a13da947c0f9251b015c8bb528b9056232a944c4e3250f460403d51e78426040c8f352858cda1b6a941c33708ea4a0641d88b5089949fe1a5875524fb15c439d50d78c02435a93dc0c7018a4864336873c845b11d40fe822ca4f3081c1ea815ea4ef16b43158606a4eb174c0bc404381ca010c2a780a4a4571b9c91551a58612096c8d2527381b21672938c81d00f549be02b917c87df175c28c817507de4882936c03b00f548a639f92290e7947f633a91fc8d531a8c3548786a4d70d241c952698422095a1f7c3e507de499e25884af0f0d49961ea810b11b621240af526389521322930c56d09f1497e28c84fca4bb1c943f3525b87420f1a92cc51b0111495e2bc84fea4ab2074929c55b11b14946029917ca49f1ebc3f986350fd5493641388e50b19065e1078196a49708740b84197890e065c12b5249802a45da923c6670d11491637292438e321b7a920d23d08e11d668b388da8eaf1d643ab87cea47f037c01b80768407080c0db523d875210e291dc6ed065d48e622a80daa3d30d2410f91e8a46f087c87b52358e7e1cf4919c66d0dc148c624b84e08e371c6c06d522f82e600bc27b522d806e075411652258afa489287bc35721ed48ae33386e0a45319b435b51aba35608ba913c57909ed48963f29218a447016c8e452218ada13da90fc3b7113e22ec23b510782c2441c405521d864e1f3a90dc031099545c646c9170a4330d5c39f5217805a0aa290ac13d051a00ca432c8650465484e09a88431015484637086670cea0aa2907c64b0fcd483603d916911b5482e410807aa41315ec25284f8a40f1e343c48428a40b239c44e52038dd20caa8f7c21b23d7045c0b851a58666469417748e191c2162a8eec7e506ae11c28ebc0f522f947464108076a39b129426651938dd20cb28c8d16b00ed46368eb807aa313230423c44a9895612a43c3517f840a23623efc3570fbe11c28bdc7f30f5e18d43f3516d87b64586454889ca24701648b050fb81c601041879122880310040b9489381c60cd40208259061e0acc43a91751056224c050836b03a211cc87d40af80a602ba8b0c3c5029910063db83fa87f30fe43bf8400a267464c2715123811a4622881c08d22fd252e0339160928f169c891480580d220124a2c1fb22f5250e4009132927703ac8ee49338ab61632425c337109524c62b0918c925f025c881492b83f647ba494c07123d5247e0fd91d0923b07ec8b649198676464203dc06300f501de031807680fb018c03e407980c601e20dbc08f036d0ace03382b2814b023405242ef81220bba0dcc08f037106ee04781ba89c701a427140a1811a0282297c0930a5d138603484e089cb01a427242b780ce0ada0b2c06502c90586032816082c701940b1415f80ca057a296c0930a59028e04680a285e302441784913927624ba487c93b121d23be49d88ee91a724ec46948ad927622b2428c93b10a1241649d89049117251c445485f928e217a404c933101121c64998870908324cc42048d992864732401c9431005230e4a188d89183230c46048a79186229a448c8c31121218e4618862922324a448c490b9252244246ac92911a9241e494890691cf252c47348fd9296244a45bc94b121516ae45b85aa91f722dc47e48e5916e239247cc8fb123d204648e881091d3247447c486b923a21aa403c945100d21be4a2886e8ee324c43b848e792561dc22d5c8e90b55204647385aa80272044009480d901a004a405c80b002520264048012900f201c00948039006004a116c0e700c608b246dc06711b546b610891aca2530264894434d81320d3288dc789223514e604d8538816b025405a468b8f161a2a1e5c78d07950f363c683cca1c301bc870453b813614ea29fc09b0a7d0b1e03782c6860b026418244f980e213e20b8c06d02e105de036817682f3)) (q (ReplayFast.packedGroup 6 0x12847df4f7fa03a191c2808071004a00547bf84c91f7f50848434f7f9efa4074323864b20323dfc073850100e201b40108015029a05241e281d1094240ec2838fbf203640e281dc0e700da3f0c81d901b83f63f1280cc50100e2009400a84c92032141c80d501d8a0212848594fc5a356462a7bfc501004a0054264807100da3dfc28390a91f7e192ca164f7f9efe42bc7e1864b0302406a7bfc6470ca23f140c0901c9efb46a40388f7f1efa399c944c50109413dfe8d480710c8e3dfa8d4d2890a0e3e1c3238f888943009400a84c884c7098c13088e6893f1a641a09197232a139400784a1093e46a41eb83d3287b1ef44738934a8771994345400d867e0032a1cc7ff0f9d1ae644f83bc8d6b1ae43bd86b4a86f00dc8ac54359f5e06048065433a11650c62829090a85f423c924c505210d3f7606092489e1350bc7ee81d71e1150be0ed81d31df950b60c09018a8571e443ea542984b24fd2a04c025002a1bac2654e7b8f5a502272ec0d3004a5092723c89f076d391632c867c9c87391472f8e4303aa3972722ce451c8e075c73d4e4583b6074c722542784fe1a12a12c6e50a75508ea108eb2a51301ac7364f758022001c9444e6780e2399c28385091ee9399e038806b1cd2140c7334f9180da01ac7c854218a0e1424842510b8dde442aa0fc7ab081e4e52a0ec6ef0f9d487e1cb921ea8374b649784f919e963e44732806d00d650660be8e709f2301b47a5806b1d053d2e7a5818103063cd27a5cf4b02fe3e42a0bce7702fa39aaa0ac17f1f65404e0c09012a19342ec34c90c8a82701bc03687ab07520ffaa08c4432282503e23b940d91822552a05c1c703dd3ce60c081831e715026038806f0e3e1ae2a03c45709214f369e6896ca80b01bc03684670752100aa01c07100da01ac7d88eb30302403aa00c06f00da0e841ff53ff884e446a9fec6ef0d214fee038806f27f3199435b511b8f4a446a9fbc06f00da11741fc53f5866a252a402c80505694fce3c0878504e54fc61d48434a7df09649f6c3410569482e2c5920b11c54fae02580f301114fa62ab85430a5a12fc46388dca7cf19b4371525d8fe249729f2c72b0cda1ac29f1c0c7018a1f943a053e1894e14e29efc7b10fd106ee2fd81ba82cb08040888164a7bb16bc9edc4b50f0d06360c681728ec7016c267475f8ebe1f2c3b152b1a5621f0a9ead3d50f2e493c2338c58a7b315dc36984b50a754f5e6aa86111a394f563ca8d48a7a7103424753d182e6100a9e7cc05167a04c456853cd931a04c44e153cb926e240c33e53c98e3e4f1e3d687e6a78b1edc3c353c390021f3a9e0c65b0cf94efe2049146a6ef1ec422e9376a77b16b430392e10bb94eee25e867ca77310949ca53b783e2494692881eea76b199434452db8d161a2402e92daa5bf196c96f86c0a7671bd432e86c0a763130c26280329073006441c53af888611e29d6c057016948ce04d809924654eae24693a986b61d229d3c90512494e963d39394a747196c33f92d9a5b224229d0c09501321bbc151832ea73f0a541e748198f5a20629cec43d0fd13c5e1878f16a73716143a34ef38136025c3054eeda7363bcc2a18eeca737151c2a58fc2a45b07e491653998f4e1f1a9cbc49d22e54e563fd87c6a727094c24953918c2a286a9c7d0db0fad490e3729242a71b1bac3e75369812a025c9b4538b8de61f5a79ec7170eb93b6e7a58f3d03aa3b6a9c4c67f270f241c451538585320ca29b9c09501320e1c9b95383872e04c41dc537d812a025c0f948f9812a025c9be47158ac61c5447c883aa703196c33f537f8136025c317860aa6fb09340f8537b8a561b029bcc99112e204c44e351378f4644da9bbc7f50fd54dd640a8746a6e71bb419652438136026492153718f2e4dc2898d131129d4dbe9b783dca6e30f743e0936f84da25029b6c2d709254dae3c687cea3eb026c04b91f4a6d309140f85367a2c20f729b2c095012e091c0f84eff83b6074c77f53639226253a9b0c26f04e21e1a9afc78704e210e29aec091066620ea9adc06704b2200a9acc0930ac223629abc33f0416465a9aac25905094d4e0a183cea6a3014c9a7c0f7063245f29a6c7990fad4d2e08093498422036a9a3c101268b084c06d53438af613f29a0c479117622f444f933391fe434a027c04f011133262f0821104ae4ccc3258cc90f5e4c42664c21108520e8c21e822308e2032c068835306920d3c21c81e503860f3413a829b051a0a5414e80332682332499fc7fd0ca21d8a664d33f199235ac8a18941118211e46564cc98f264d0c3df89371282240c46092f108f233229a1c7930f7e22c449b89410dfa240c46092f108f2331299fd33f1ad14d063d9866f0d654cfe6bb8ba5196635cc37e836520f525264a48934a67b196c873533b8d0a4ce687287bea66f347c3088d56a667177c99953358b5a4b0a999c21106ae11c43d791dd0fbe178421483a304ae10f4111892f26664adc997857b0e5e1ccc99a83cd237e04f40f281452212177421c85af219e00cc17082f707254cd63c682110fbe1f3c14a829d0de14cce4ef89ef264a295a998c65b0d0546ce3d091b2a65f4c6406d809708713b762a385431db94cb66a986111a354cae86a93298e924c9e40a893ca64b4ac486a43e18a721b8a1ecc3d90ed20f82991c30905d946963a286bf2349) (q (ReplayFast.packedGroup 6 0x1bbc3748a7ca5571f1c35986b10af2174494882cb0d192696950827f2556246a444d3ef011a024451389a50dca09fc512831511124a829f7c6ed144d4fb61d483faa797109488d535d88ae1fa2944c45d27bd495694f87c0a3a31e0c35b51af8cce1b9c34551ab8e9a468e99387c299931204664422d830600e41165191874610d28a6c0f9016543de2bb83510dae1cea402cf75100942de31e8150a15f1fcc3f550a98f3e1e543cd8db2a0372b3c3098a929efb141c7be4fdd99fe341437a8d0a99ff1bf437b8cfe81e701ac07990f69f87096419f82b29eff19c40194ea98f223aa2768c4a524410d3624c85430a5909a6134834c9cef047c8d747398ffa40fa132c265058d1cde39b80d90e71379617d832a92b71bf43eb894f115a243c1ed876d0d39219e12287f5091d193e3c9865927961efa156c69927d9001600288670a020ab44ad85051bca193c03687cf216e3f1a6f2c06d1efe3792733c06d1f2d256e036806b000a39e2250c82d10e20a22156c50110ce0014250806d12b614142838fc2800b219c15685050a0e4a248588651000a0ab40bf88670a0a00e4944810b0a02191c73b901e855b00144339289055a05f47334ec78eee1dcc2ee42ad855a25b2754d14d0fa9287643a82b490f7110c4a442ada5120ab224fc603039d0ab676882ad000a219c43d849f02f606bc4ac8fdd0216191c754901b0f1628747354ea983f601bc0358e971d523b1c19a80ed0b82159441b449f9da2127a824c2ed110e4d724aec5cb0f0d21ee76882ad10ce001424f806b215e1d5476c806f00e21ad4035810b00de018416a8ea11d923a4c34c8497008e09644ae887b27dd3f760358e889da34a2476888670a0a0ab40d7901e9da33b444338505000a140401c817b0216191c73bc0e71cee464472a90b29da3219c28385050a02128485849578b6e1e1a156c00502560ab47c8806b10ce01b44ab8e710a0e1944a0a4957800a0ab40bf806b1d710ab603582ad1d711356966859c855b219c28382ad01ce42543289014855b001401c807710ce141c0389433212a1944768806b000a04ac03681b312ae2074422881f10ce141c01c806f00c240447d99049125607ec085816109aa135c15688069da3140473bcf7f216e39aa72ac2090b820582156c2ad11b1219e0389091000a219c72a86511ced3b061878259066a43ec7608473105a21c443b935505660ecc1e884289d830c3c0504e77835e39dc760817f12ae192c0bf807100de018482b90b920ee42ec19a80eb2346082492a4ecb86ca11f273bced11cee3b2a768c4870a0201c43288ed11efb42ac28490b89da303440608025002a50241c986ef09953b2e32987ce9cef01c471b400d840e003272ace5500e2408a72ac8671caa001407380391cee3b06038806d1f9939de0fd91aa9ceb07ec07391aa9ce747444344e5580e2001472a81db1e5539ae32787ce9cab07447ee4dc18122097c403486790ce140401280150992127a433c06b00e201b473a8dc1000a14040698025002a1944742817d03f6193c85784c921523b0472a8047143a406c0ed80e10d1208bc33388670a7620ac765854b0145127e038806b1d9e3b242818ed4800b0014944807100d6127c7678e6780d63b240358e670ca23a22733c5031da1127e002806b1d720014038806b093e3b3a534c07100de1ecc35b449fa51200140358ec91efa185c111849f0f96195450ec50101a603042ce86eb2035127e7be9289000a36ec3e7864f12b6170424f495b80da01ac73985031ced127e7be8617093e50b494480051b761f3c327895b004206a400a814d078a1a3c80d806b1d91127e0028dbb289e1f3c3fe87f310021f145358a6913ea1e443e0893d102a127a4adc06b1cce39aa24fca6712b63df42b281ff000a0184a218a1d035216144b987470456127a6ddc06b004200543c68dbb03520532a27c005289b01bc0358ea0a897008400a814ea88b0f5448e51ab830246ac03b4005800a512ca2280711f01512e944807128655116a22803d0a1200147be807100da008400a81a91f9a42e410486512046039c0c08077104621ac11781d10291512618780a4a88f1bac9da5445a512001403890aa91f724f43e1484d8c4623ec42640058a0e14147be85652512140406980c100e201bc036806128663dec8588e351f8e413c0d4859d04121704328901f0302255c002875720e9510e50e850101a60304035859d14ce1614735544184b20acaa1fc1e722ed50be37e869aa85b01c403694058f021dec2ee51a98dfa110c9a64629909a23ec31451a78efe1772002c0e9066a236441b881d000a01da8ccc27f077a4e1c34251038676466285bc0d3018250242ce50af81821404069859c929325248a1489590de2252854c015016240fe37687ce89b30cd412c830f2206029426c882d10ee0ad281dc7972073469c89c502194ce27d41b289aa9eff009400a878b09993df60358f7d1efe191c76b4f7f9efa3dfc28090210a0601ac2508ec8a0433df4768c06b1da93966768854b1cb140760e393f0a037285c25e8a3ca03316e42f74fbf8f6250127bfc06b1efa01c47674f7d9efa3dfc2828509097201c47df864721753efe038806d00420054a1790b71f9206a4325814d029240841e281d101ce06040fd8fc5207d3dfe7be850100e240743238f7f0352) (ReplayFast.packedGroup 6 0x3bf4a7d94912a46549457e8b41167e2c4c59e8b0b04fe1974a99d3892a3554c63d287e6aa4b49540d094910fe2548ca9494790fe253ec293952f2a56185432d8b8f1886549468f552f9dfa54ac32d8615171e3464621827f2a5b1e84873552b8c2a345aa94c61517e5549613f83970f4a54941db5491a92251a2a92c8a312221f9c37986c083431ff4a9192550342516ca948afd16162cf413f8b4728f2549496e8b44aa531ff4a919255034218546908bf3171e516ca3c952925ba347aa94cd172a4f09fca92c7912679548ea5e948f0a75548602a80b4aa3f0d6c3af551d84fe546e1cb83b6a7b712cc9ed54f184fe0ef2a45c65d0e0e1b02a32c7c7059e1d72a31c6f30d6109be2ca875a8343495429382e928c6522ca8e94f1031a547c5a0418da8c651947818269013651a40e3933503e2036406b8531220218240f9912f04de1df40a6818d03420914a8d551f95fa2ccc59e827f252a245c48d890511224cc42a98314aa3b074430a9479171e2fcc68b865b252a09fc48b89050cfd546e1ff8470a9e34954a3194651e0653c45855519838e1f3c3bb8608aa2f15dc06d550d8752114421a55078f6a4fb2a78c1c703e607c4a5dc2470299523e2b585770eb5518e016802f28c5522ea3294bd0a7652ec8805255a4aa1fc4a45948f0f9e11a43bb8609085e543292ad4f125ba149c92a950728f25454a889519168e4b343bc878b0866545c59e55198c2a348496687790f1610cc68b9517887a196c8a187fd126e250448a88c10d8211dc379835b0ec20cac196859b00aa45da92ad4f10a4e0ba496e947924aa54565a295138c2a347aa88cc990c2a2c82a3ccd1b0c2a2d0292ad479168e1e44966878b24aa2cf2a3cc6151a424b343c58d17252a51e448b5255a4aa4a52a87c3830655543604d94910a76009406d83770b360cb4949948caa170b0435b55098ad61952a83c7ff070e541aa57c443295d541e195832d0eca0a5ca82c0f922ed32ee3ca8cbaaa0710f423b55018b6a073430454ff8efe444aa7ec56b0a7553ee23387b10fd553e61c18764a9ef1ecc35854f587524c32a79c4ad0ae614eaa78c1c70c121ddc9665189a3122552a38c4a728e150cea1987eaa9df31442218d58a9db10e42198217039d453e1cb914e9e0302340478f00a9d71ebc3c346b98d721f02a74c76d0d8d539e0e181f2a17b1c1c85e54e581ae11c2a71c40d07f1538648b89052781136607184d8a9bf1fbca174a11800a2842a6ec4432649536e017801d029953663838d8687770e5c1dd54d7844611e2a6ac7890ff21f3aa69c5af006553461ad847ca37b46f43e054cf8f3a110c3eb42398472036aa66c2c10d69532e0df81f0a993040c0f854c78fe64f1aa62c3770ec1530e2c08746a98319743c9943ca97f1eb435d54bd896a129c34454bb84e2099c34554b98f2649549d954b7a94e51e44a754b58dfa22c2a59c3fd042a047c0e754b1a29e1f0aa57c8a1227152b647f87c2a95724dc3e154a9922a248c3a350bd8c3642f2a53c7990dfa1f52a51d4a31ad952963d386b0a17b136c85e54a38dfa3592a50d12d0779340637b87071a01527e0ad8fb8a93b1bdc3838d66a93712cc01787890f5217749ee83a902e1526637b870718411ae635c8936a92f00cc1d894958b621e1aa49c7a524b9524692e87f12911523e235948aa5bb1e2496e548d8ffa1952a45c7f10fd652263b987cea5d31e2497454878dea35aaa42c4db0d35520e37b8ea8a903099c3474cff99fe341aa3fc6f7116151f636286f728f724444a887d6a8f323fc8a1547784a617baa3ac6fd269951ce10680daa8e30a64347546fa53e4552a36c2990d2151ae14c868aa8af0d443af5451a53e1b12a27c00513fd512628c86b4a85f1e943f553e986a21cf29e4d14321aa2f62905c0eb241549d610e9274a42b0a6c90a43ef833a0fba9dfc799285d4d5e24c93e8a697019c9ab5265840e49927bec5811ef903ce04a80f29bcb1ba46f2531b808251226e0c0671b8106ee10281baa58f0d249a551e18ffa4782499c0ef1265212e076884a926301a4498434d8aae0d3224fc219093d0636107818ca5130d5498d51dd8886450289ac21f23b9065e08081969257019449551298fea4a2286bc3a308653f9e37392c69fcb05049df4efd8fe24f2277bc21921ad269636a9128932b1fbc89a497f8da20c7c7814889934a1bb437289c50dd6222430a897f132a3bf24d2c6ed0dca271437588890c2a25fc4ca808f0122513c2ba853d0a76180c00e84a71fca02c42a68fe6932b51947818ef70aea14f429d8603006212d4256945092ff0234048899712fe26944ca48898dd61d0c4448a22a89f1bb43728f03289e031c059917d28b6007429f544f8dda1b94781853d0a76516c00e80b49e07515ca32917c9dfb02340488f189def023c046826928d203642bb8573060a00c4138853f038e182477b8f031dfa1df4a2754698a7a14ec25992c2a8cf0b6c3af546580360074a31c30501b214eaa30c7cb0fce1fb43be842f0c11517e34c8804a8bb071c305545b838e516630487850871515e06280c7060a00c429d54558afa514e1a880daa8a3023c0468269060a03141a7835122fa10d47818efd1dee1dfca27c6990d76291aa21c5790ba24a42a19c77f086550561ad8490a81309fc18a53efa7de26cc37389b4a7df)))) (q (q (ReplayFast.packedGroup 6 0x57fe97280c304224eda972c43925ca10d2afec3650e9157ee262868ca38706bc8e145d98fde0ea4233959b2aee53ec4ca8415134a1764a7555f986c60d7405e5303868a10ca3edc9231242245486d87d50fb61d9c981557d9246248448a90db0d8a4c04abe55f78dee1e743ea559f88ae567aafac471225d57ce2ba853aabe316b4ac155ef8dee0d94ac355ed85d21b0aaf5d585264e4552aefc93d12161a728abc7b32bbd231615d86b6900710448ab44c19006231426055e98cca1a32af3c4ed29ed57961cb83dcabc71baca1d55e18dd61a42aefc4ed0d6d475e0f791d703e5577637b8746abb7006c01884c8abb30144170530b8f16199498555d78c2e2ec2aeac29f0d2118f631e9334aba70d94a3755d18f2e1e4c62a55cf8cba1c1c361495b8f3a256aae6c3970f2e0f6aa77c0c929dd572e04b801f2b5d5726ad38432ab8f008c13982fd01b5571604b80292a99570e3c887970f2631faae0c1c3222956562ba9594ab7f14f4adec5750aee54c2addc65d0dea1b0aadcc6b70d620afc39e55b7891e0b5424855b5aa9a07bc0f9801b049245f2ad9c21103dd56c68be81f4ab5f10d421b80992b4d56b604b8099086d56ae0e1954cab5355e40e195792b3606fc0b955a7875e0ec40194c2b8f2e1e54615559f886e10d404c877f2b3d53fea7f9596ab4b115c24755a386ca11daad0c3450609567e3fa8457225e10dcacec3510fd1566e1d484670f6255742015599886626943c3483f826a20fc11755978fea115c3f55595894e14eaa15c6f7285515062a0853aab2719743839303269956461248490ab1f1ed416086650d65563637592dca4ab1ed492a558ba81e1f5a9bac93d0b0a4dd2ac4c6f7126e24d448a90db0d8a17d4a155587a652450aac2c6fd0e8d560e35b86b32b0315ec27b54ef81aa087c89752f785d253ba331c6f70f3a450c4588937127a24d4224844b122a205486d86c50d821d243a392f70cc603c4824557f8c361f5220ac7ab075210cc21a8269037e070c20a54a1a9422232abec6f70d821d9c3eb557b8256088c0f755798752119c21a55778752119c2195525a5f21144a92557584fe1e4472348ed913e23b2a98c7ef2a61439e1b2827f243d391e8a190e7126e1db4723476984fe4ceca13876925b155ce0f281ce882b100c9f6841502e552be0988227295d55c632e8d9caadf1ed43388786aabb09a421942c38f021df4161554d887210d41a7830485870b0c35d54ef887a10da9c4c7830865132e02d84caa3e304ac89c51118cd60a3c34550bd8f661e1a84fd38907792fde0769428961b2fdc30a8b0c8a831baca5e41a183424cb40d091f10a81179e383948b22c64d322a0c1a10a7a03642a0949301ae14fc25984b52a9a11c42bb9111294a179c2f49567217a32a46a894ef1a82338438384db213d42f63088d1919aa42f4689554d8f120ea43d58786a903520418245418a8206848f8d1f10a7954a63088b32a91f310c3088c50a3e315ac2bb955ca36716845cc45418a820684ab64541a3661fc40d085412a5246cc0d087f129f63bf429e857723e210f499b856b291e1bb4a46954d04464c92a37c8130f7d46ce0d0946f0dd646caa37c1a128de55b6654955f8c223262a37c1a128de4cdaa4dc471086551beaaf81a1101e4444293853d0a7e15dc25a95670f2251bcab4948d04461f0449b8941122a230494a847905d210f4a4d55699aa2184468c55679ab2558e3088d20aabf0684aadcd4f0c22345aaacc443243d54be99c93c0aa5b184468f546fa8de522aa94c1a12a27300ca83c61117e515063758540a93710cc3bf86b08bcf179ca4d54818cd65202a1ec05d099946cea5e853e97631c1c3cc87d491fb0e5ca1e48898582541a2a0d4bd291e1502341cb731762056c554440f805a0c12175c7730eea1ac20d0c1a10f961f3437686eb05d63bf4a7d955f28c21a0c2078afd16162cf459f8b13168a09fc32d952c8d072e846048d5d1aca315c6b7827f2365103ea94952f2a250bae0d086ed2ab651e4ab181a10dda556c1758b4711122d1429386eb167a1bb457e827f0cb62ccc2f48b29097a1a0c480890911fa229ca4586c12a362cfc379840e91131e443758b3d0cb61bb457e827f21cd103eaac8b1285d755a4ab181a10dd62224293952b2ace185413f865b0dda348468f82eb1932103c62183970bda2b240989389077155ae16986b485d709fc32d87cb2922310c1cb951b0886228c44e889f243e244486d88a911760d8ca4592950d82477488c93af05d61c340ff93f4aad3558c0d086eb2ace1854a9595271a41559e37695658c2a2e3aab1c1a10dda556cab0cbf30c2a2c2aa30d45b28d215dca30555f8f4a50bca4987e70a764f642598609085a1e1aaaec38d0ebd103e1d492f908a21eac207826907f5556e0c6945aaab353cca66555389b6554aaabc1cb08d618243be87eaaa9b316c5b58c5318aa196c13f954caaa7554c3e05555916e24d2aa9c93d12161a6a954c2232551554613f954f8cb255363c990e6aa970e5c3d088e6aa9310f48a55547871a1232aa2c6f32a3d550ea0794ceaa831ed41ff553f8cca54f63da950aaa77035412b553984fe453e8a790d4a36b0e5c8da5537871e036aa9ac7f72921549613493ecaa470d4421951e3871e478aa48c7ab08261f1a92ac2c122bd068692a81a10fe2) (q (ReplayFast.packedGroup 6 0x1d2437986f5180e1eb4a8187e8a1cb102c20a8bdd195e2ddc13f90e49123105420581c728c210d421c9669087a0ba404e96872d2622446ba8ba32662302ab49cc09174235c4998c27f0f224cc2448d47f181e22445d3568797ba32bc4488b76882b102c3c684150de21f3c3f995672ada4cb49eb9609a28624f440a8937122a196ca4186f70e921b042fa9608ac93184465455f5acf20f1aad4c44308ed204e22188128fb732a46588cb50fb61e4437b9143267a1d24ac4c3092b1148168d18748a24f16848934813902643524e3c467249e56a220ad5c5038e518488a843508720f1c1a796a1080e57d2205c40b0f0a1de41d883a3082a271c3fe87cf240a4cdcabec1c70c1a397447c824d038e4b0c318862d2c62470cb4554bb88ae12443a887e8a40b1e14902913d266d4816b589336938f102c20a87790de21f3c99b88010fe60ea43c281c725861834318862d0c9a026c29d81f12bea00742ecc0c522f910562f094d50de25a1c2ec89c7227a17a41d49693082a351c6b88caf1742315c30d85a104fe55f220ac65b075217a489e969307465abc20a85a1174e481462e45d98f0a5ac42ec49c7a9aa1bc4b4389c6a27b0ea41d183b10f0a071c961860d0c6218b404d95f50a76031400e93b72976475a4e3d4d50de25ad41d18bf3138e184489e49c787460ea45e78c0f17ba110c4e387830f0a071c961860d0c62149ca7995f52c921c8ca5256b58f0a5ac41d19512ad67005c0a6937cad6318bc96154858dea5212b56c457249d102e20585e12d4b4cdcb4bc62b266959a6ad5954d03e207cc00d94baac231e7422196a49993091c66455b590020934aa6843903e2584400d934f2386124a205d697081659a4ada96a9838e4cdaadac801049a4454aa684392b6a07c400d934f092606a48879610acd34cdc0e396a125ca59a40c6c1c72a9a006c8eb843904d200c4b08818d0c5a14ec0c981a90c1a1df41ff56a181ae18c4a34d46928b957fe20395fe88175354378840b2d0f0934b06440b88165aa4b40c1c72659102eb5481c7081644f4b5796ad082b186c3cd9681082a10f430887d9171e2fcc13f9686ad03168432d861118862e3c9028bf2a27b1fe460194910bd25a4a205d6a9038e06fcad5913d02e6102cb5696a12d025abe3088d12ad03168430d861118862b24b408c98ad43350489e8c51159e056c2f48d15098e338425e96a0ad5b5aa4b55c1c72acd102e3fc87ab08161f1ab54d115086a5534aff85ed2c22102c1e354ef837e53bab53c79b2cfe1f52b52c6f72d470d94ac5557dad02593456a913d18111f6e37b87db0bea55f2b50c41f1f5d5a7e221969da312533ab4dc2e92c955a660638644ad2f518499b94610bb31e242ec96970c22346c5c78c431a26196c2d092052c6a2fcab4bc5e90f121764b49963518054a5e2c99296ad2b11ac0df8434ad27354c5cd8c511a2a338413f8397097a4b62b48c6390fd95a3e3f992b70fcd5a362d08d4aab533f94ad4559d88d2567421954618fe618bca2e94612a31595622b959f0fd206fcb2a46638cb623f4a4185f90cc55a2e3ff912b09255a263d987871eff19bc7bf5687929a240c9c053d1ab5610cc21a8269037e4f42462c67111895a16ab78032ad07071c21a51538f22071c21a8439087a0ba48a956818f36056c8ee967f91e21712b3ed66f1745440e32d86c1252a0ba419e8433087a573412f82ed110621dc404910305064bc2abdd66f181523ee47d867eaa8f10349a0c7ff2a8d454e3e08937126a245486d929522a6149c30b860aa6634d04abd86b88c7f071c31f9334a5b34b64998520584fe0e5c902567b88ce1ec49f6463f8c7e4b92b3cc28d053600cab3bc7b5058219bc27486b6aceb44540f283c8ace72ddc43d8b6aace311c41ab83530d6959a60e39668acdf108c96048038f6e200ab36c88b117559ae2d7930cacd34454b33c4072209595639296549a6b184469a56658fe21c7c77e875d23d21d6a414c8c3105123ee48388faacc7190c3f35661a9c2592a872d0e50f8541261999048acbf03c43a2965d8672456a47ec79711f9596e17486f30d8559662b1852cacaf0e3c2cc875ea1cb43949c056558e4e44acb29d59101b54e3e9c78920aa87110c37b954291db0ee447685c4aabb02f44748622a7db0ea4aae93ecaca3242448188c1124611dcb118748a81f0d94a0755ab805a56aa902c7a3240a546ab1bc27f2c6d485e02c9216ac9f10949d2564da3ba44eca8d4bd18f361e745e8547ba8f6592e32d86c2a94309fca508314912309fc18a889127014d7e9af954c831b071c0c6860a912322444845649981e30242f38c06ac8f546c9c39380a7470e5c13f93a2ac8b0d94868962b08ed590e1a88994909f227c42756418fde26542be942eac7f0e4c170563d803600b40a6563b806216dab1cd51d171d58de1cb941aac6b107c88d56338de21f3ab08c01b005a5842b18c1ef2c5f07c4b16c053029958ae40a88bea557199495556298b5e0a4ab13c12302e958963d687e8ac471bcc21e8994ac4310f417490d6ac3f16bca75561d8746586e20e92ecac3310649765617853a1a32b0ac5af0f0d584e37b9586854f051415383ccac2305348eb560f8a420b8ab06c4252581582e30b843d29bd58266aa83651735581e02b81f2ac0b1bdca67560385961adab00d2670d6d) (ReplayFast.packedGroup 6 0x1c7436e4f4b8c560542741cf4b1d06506473254958f665252830c097006540a6375868a9e2f418478b9028ada359543af56bf81365afab67c21f08695b360e1813d03e557c63be95f0ab571ad499890fe838b0714ad556cb868a0d2c36e56c9887a22c2b63c21502e55b1602e8688ad870e8c1e456c1842a047c0b8561987465862b5fc4a7006505860858160ad7b12cc29c562987fe0fec10d8172a0cf4194752850520cd4f163c593c50f165a84b1448a191420edab4cc0c32d315aee1ab8740837b06f40f7820f02514b2e3ce92caa78b0e849e2440188020fe2b5cc5b5038a5ae4af9860cad73181c304853b038a4402b46d68d1aad4586a8d916125955ade0e08608a6df1e449b79142ad6b00e403c5275a4ea06cab59c3ff2d5f048c3c356a18f6e5252b3ec68b0f0619a433583cd2ceb04f40195673874a0e9c019564987565922b2ac0c5018e1d02b24c3ad006558ce3a0875eac1339e42e08ece8b631edc2d883ad0f0d58062d0861b229157fe0a083cea197161486555c7915a253a121c11b023a1e1a11cc243047151ae33386e928d5571605481f0ab5716d43044d7f8f2635faa38c6670dd20bec36e95ab28e2071ca2c843706ae1f9410f9240ab57199c37482fb0dba1b842bb809b0f16566cad5877f28e2071ca2c8437287248dc9fd9224a8e30bec33386e90dc21b742bb94710a7148e62299238ab6b1ba49e155ab813610e421981bf038e114c06d80250a71566e054838506595626b3a83c6aafb1844564557b8b6614eaa9bd60925cd549e1b49048a13f09fc84f55078dee52ee22188b0a82b240c9e053d1804e5aca998c7b30d654a5e3088be6a40b196c9dd4c858f221e5c64251cba61207ba723c27f1c8d2fee60d861117f5454e0e3860ca24f18445ff5103847a07949724ae381f249ba4a3c6f129a9214e5718611159517e606280c308e116a61a982dc8817129427d42818b26166c99742798cb61b020c6c2e5009e0b7a011c18d081609e48a980230501102e0c693d30046102c4a3920486fb186c8934271ab861ef2011c18d0816008c13883b107461e1440087790f9e55f43bf824d29761d0c1d4837d2cfa0e34b18842d092109c60c6880100461de4b194023831a2004126840b22a64cc4138802304f2214c5d387910cb62e6c4d389a916c22dac47e85a70b521f041c68937126a1244481891521b622a421e91030bf21f62429c023266256ac1bec801049a214c1be42799002093413c485390a6566c3c8874311f220041269539138655ecb18838d037e12443e0843d08a624d486d87d90c2e4a5c8b24853981e54e462e437da7a209e622891ca804723e4400824d08ae214c21984910ee60df4b2a8023060909c60c691532662102c13893d304f1198e60d8415183909e613c8b9b1746269c5b08b6b0cc62e9a13cc27928294f4e400824d279311449e9427984f22f3ca938c5c84f31e5ca9c8c0b181e09e49e454159806549c6ac4271831a23e4400824d08165a5422b843309220ba41348345060a1f0c1388267126e2454b2586f30fda18e41c595c6a663071cada5153831a093489e894690a723e4400824d2d2a115c219849106fa1d5c18291650046214a89ec4172581251e0c6881390021bc49b54415a8fe584c21e941484f3584cac4933c831b09e40c683a907460a06902840a84f306341d483a30f0a102c13c8281227a4f445cd42818cb65ac41404279928e540a0c6c279082a204c0c6932c90275a048a9441584f210542058813031a59a432d840b2a6e4cc4a8355378cb64cc460153d1980654e4628418d838e0634872d6a125c9204eae290e527a2204ca9b878d0c22559c50b87910f8224dc49a8407122a436c1e383c92b264854ab4866f0f6a0b04b0055378cb6356451a8d150f221f0449b8935080e240c48a90db078e0f249dd9593242a3384b3b8d509027196ca9b8813174e2dac5c7967321aa186c49b8b9912064eec2ef8b849027204cacdc6111885204e32d90d52ace24dc49a8813122a436c8ee85f5252a0c2447d55378cb6356468a8c5121aa204c49b893506b6240c86d93bb299e338437994618b2a1d7a9e8c1c722a7445421a95ff078d439665a8c9922a659224e3c34908e109e620a90e5081609e44e3920598122e84a9c8c56938f518487289c72cd14396acd87b108ce493c9f6819d27a1271e205841528c209e432d8281128f18445f9827f1123453c621428198064cc45cd4279938e5184ad595c5265a5a5487295030c22285c621879721aa24d449f88eb102e586c0b88ac9267a54bc13a828104f20f34095894719aa1f6c68c88911a2616840ad84db0b8d1f6e77e88190fb611a494c49479432285428085df0b2a251c689815b1fa6061c2e286192415439632d9695146a345462890d5126e240cb0d93bb159e05c467085df0b2a35040ad87db2ad2193c2a68fd28fb73bf438f87db1031224631a87af2d1d1f6e31c875f08d254da20ac89127ae2244872840b082a48143ed5609a602592a902d20518122e84aba8d70a40b4814b048ba6a40b196cb049331181d1f6e65787db16ed439644893d71122105420590e5240a30245d0969384fe5a1ea58876d11f5481690296699736540e3088b8ea40b196c1b29205266309fc47d5205a66245ec3799204a6631fcc60087950f7a24f44a088151182))) (q (ReplayFast.packedGroup 6 0x38dabffc5071c6d389607580e91c49477e8ef86b284c3096413083b6affb1db41db57fb838e5432b29c3752ca55fe607c856b0b39224e7138e0d1ba6224c70e57f7898e38d2bfac61515915fce25384ceafcf38d402e97e69c530d0419a8e28afe30cd415a57efa30201f2bf6c5572415552e32c954a80f303ac03c566f84a659baa0cc7750f9a5062bf5c779125d5fa63c584c68c87190c92e51cd80a24732bf3c78b23995f96095878d26fa4de2bf1c7270eb9296e3c48a5aafc316643b257df8f6a100abeec6e90cda1b72bedd04b1f6e0f5484157d9882e4d02b7ec213041a53fab20c4572c82537c4ca87f52dfa5692bebc0a906615f562e890feafa71fd422e929ca73b11dc379939cafa30bdc21c48fb84ea23eabe7c6f32251486e00d921aaf9b0a64377868aa5571fbc9559530ad435a8401953478afa4d1abe5c7292a615f26375875aaf8f0b7c170808708515b3e10c96ceaf8b1eb439486b2af871e2c3e786ef24dd5f061cc83b8af7f10e41e083b102995ef623a833721f55eeea9891e9132959fe3cd967f0fb120fe08581fb107d5ece3c8952e893f1bdc36141258dd20bec21b84330f06049424f86e09fb315f444c4ef9af663f6477c531b8c2a4c6abdcc119023a1822bdbc71725095ed604c83512e095ece0ed8ef8af63468457b57af867e0adaa2fc56728bd5eb606f807aaf571cdc39d857d0fd550362b684fc9fb71fd4b7d87ea91df22b447783dd1e831dbc2e34f07a81a4eba77dcefb03ae074c7834efb9df6076c7ed4edf9dbe3d3c0ea8f409df33c140e98ef89fb3075c7ec5327a64e1d32250c041061e128498d489986ae1cf2119c23310d6226257fc61115fd39ce7398236af533e1c2838f80af4f15d49f057a5806e39d2bd1cf890b823e02bd0c5f1039d3b46082859c8a27144c768579f893a157c271579d8186035c2ce57498a4e181a737c21d02ed398eba48e6f1cc5220612d83091101287619d8a1caf370e342ce579980a2148404457978dde1a22b63c6e929a9047e08f96c6af2b01340a6579382ee05d4061801901115e462b984ad09fd5d1e3739746af1f019403383de869b1d1c1a68278943b370450e578da7d60b72bc5c8471012168c0b057898c5e18220c8c1912f0f045c0ba5785843605dabc1c5150d6d5e061aa8264aeff0914b37577d84ea453abbdc05d05515de620f829d078e1dfc3c187c70f961a2abb7c41d2edd5ddeb39803302760f22bbac3a3221d5dce14e83c6aee319bc27986b6aedf1bac14e911121d61a2c1e584ab00b604ec019576d8f261c1c3ea576b8f02182430684b52be54d8e9b187d8aed315d429c530d8f1a4c329d5c6fd25e24684481843d12464eaabb3c585097a4e9e3a393a70cf95d9637b952f04f2150c3a3576385825d863da975f8cda1aca940c20b0ab64a02baec5370c0d5d6e1c687ff2bc61d943ae868b0d2215c433387412caa0d5416f82e10846014428f8088a34351d48d092f0aeb310148a35757880a496abaac0f10ab64572b90c65b120e2444b90867eaea70e1c3ff8490a95352a4360575180ba5afaba7c6ed287145863ce9160a2631e748989140a307083404b81032305474e03191d2ae9b157c24e84e0ae971b5c9f457498306060479957478cce1b728dac7190db9404e3cb901323695d16074807aae8710f4b8f57418cda4a9ab9fc1c70f0a10d294dc77f0efa071c94d92c2a387071c8e1501384ea0b827dac2b10d3927d64fa844313c93ade7da90131d6d44ce2b3825922655cf636b853aadff0e5cb7f573b81a60344366873aae731a6475457378a0a42c2b9ac7b72e694c9e99387beae6b101ca00573382fa11e2b98c17f02fa3a22b97c06f00da1e0c3bd83feae5b3a5434c8eb2ae5703a4073847aae530a747d0527180764d6c938572781d603bc0c45315a62a01eab92c07100d617040c08e68ae471fc49ef5721ac9609d4174832aae3f01c4037806d0f6a5b8c3c18402ae3b1ed4a005389a54e0bec9c452a78dd24a9ab8dc4b90b0214921c2c17d070956963fa95a4a2cb20048b257198dde51b2079c21f01e54c6e071931aa85f1fbca1756dd8dde5b72760c0df1d81136603484d8a56f1fc495b471581261c52941c1fd25053f160738fc4a5571e9c95551338d3244cc156438583f6058203cc509007a01e21bac38506ea036ab7bc7f32ded5c5e02d911702915c5633784f6a85f1e943f38357285d5c4e0268088ae231eb439a87e8ae1f1a2488893b0ae1b03fc043859cae17016c2645709874e0f22b83c63b0ca95c1608191b0ae070bcc21b57018fd20d44ace8437024a073ab7fc13122a14ad639292b498972c5c30a8c4aadfb12349a3c34b268d5bee230845f01b55be612a8490adef18bc32a56f5818a031c39e56f381aa035c39e43fd87fa0b2c20156a1ac925a821f5c3eb0f0d059e0b383feade30dec391875eab97025c04c80c901964904ae556ef8cca1ed41609582addb093496056eb8d221a2c33484c89cdf060c0be8e6eadd30fe4164868b0f061dec1fe46ab8d561e1ab73c24d03e95b960d481a705c95b8e3da86b6adc31e2cb6fc6eb25995b7633582910d155b6e0fa81f102324c72b6cc05b02995b5e2ea9266adab19ac81456d38066070cad756158b5e12da854c7b72c2935fe8548d7ea0c307d40f8813d20c14c361d0930ca833) (q (ReplayFast.packedGroup 6 0x1e342f19795071e041ac45d237012e07c23a9c7530ea21f3ac44c5d31cdd621e0988b20a7cf1fdc9f34fc18f5a18e439987e69d8b1fd4247848d268e1fa2761cec50a8e3b0a7d3ceed1f81133602d94db09993e6604e8eeb1f320c3c7d35885813a0c2c78b5883a4ce13dac40c01b005a0522a9dc0c52a7561fe0a2813d1efd046e2f487a70ff26074884804d2c9e02242f087c7018e0b4c20f94db2f2a195427b811b02321ad489a8434b0fb2cfc5698131180d61ee07a80b2b0f31bdcb2558778f5a1faac3ac33f30794a1e2829286a63f158498f587383e2014c0f7587180b201540f95287a50e5d32746c0931d19534e08e94d2a9db0becc07947129d961be20f92eaad0b0e84986968485474af41519846b0db04640e7550580a65412c35c119041a073a427c131030a213c89c5869a4ce13eac33c5b50b660a4ac32c7fd25c5618e37286e907255ade31896b6b0c3069cc0e585f883a57fac2ed2bd0d19536637482fb065d363e6c794d91b110a860a282a0b0b7051499157e38e321fa2b87c7f106f65f8aaead70f22224af49d895d4a277546c89d94ceb0b31ffc37683870ec91c6e38e871ab0af59cc1e655fb8d1a1e0c1e644098cca57ea1e5c3a10812050c1e551a3844e4ac25a4d1a3169245ec3ca879718be1e3c3f984670fd1545e1c082e0a99b13b4a6653d58f86061440b893e96932d248d1c7911ab135e614a966685430a849914b49aa2e615c38f8b4927a9348e47d82e0996f11749274b498fe61e543cb8b491af231b431a94fa96931e5c6918b4918a218d49bb956c9693348c3ca879718be32dc22e91a3258a2d228d1c7950f2e103462f4d238de6348c2c091a30e8d348e37998590c6a1e543b387c3126e24f448a88150d821d1c2a28d22b0b31fcc3c790af0caa10f411192b0b0af1e4c6a84b499692185469155178f261ca46a85345968604c4605502b813601bc1aa95169e33026c2ba93449e1f40ac78e8f0f06123c62c2ac7cb09193ece7d98f6f02fe3ad2350c4db0d414b1640092c4b0a71bb42ce53a78cb24e9a969c3a7027a4b4a447c88f076d614637a8746b08f1bbc34757af8de65d1aab9c6e706064ec4923551f81da456a9d4d1430886250445888c10de6547c23b53498dd25f7419586f32751472e8e581b2a4b31ba417d86e0a4470834b6181192ae5418e3778299287540be2ad820b11b1237e1ab934890bb05ec0a58e8290b703b4c23484987aa24ac42497ae905f013492c452d8a2a488a004c55b01ca151c2fd81b910ba216c46f882f0a5a0024051502ba056418c186902ea0570c3c185902ab09f0d2c3aa8392a4a703bc929584d8e6e1cfc2bb86e0a6470e8c1e6518b84b64c8a8b5c15f22d6462ac25d1750565612625284f6b08f0ce48cb584586a21ad2c21c6670d1d55be0cc817291a3041446850efae8a001c15946af87aa0aca355c6a70d5e1e1a352c6a50d550eae0ff90ee85870eac161956ea36315741a1919691a30d2c8d8407d90fa45d4468881d09c6002403e5841803a0222918c50324613f0e1ea8fc2b07f175c2f7583d81d6474a27fc57b09fd05e610d8178b0770d542bd873aad5f0484b57532386664c8a877c55b21dd60e603580fd01b545a60fe833711b10ade8b482b6a62712a49895837843a05cac1ac7450b1940fe075807a8e830d442bb86d70e8243dc29d87f1006240fc182524d8fe240fa8c3d24d00f521660ce96c08467461c23a81fd046506de32585dc82cb059442c81b6b06702a40fa525d8fe2036c95a925d0ade1d82c18c7b10fe2119c3f4871927d93be61e3914700b20522695c6131a553b6e37683833011175677c8eda8b9b17542e687869f3709941734f83a1aa31ea775cf83061a0c247754f839dce0c2c7cd4f79953a2bf40988b609dc750d47584edd9dba3de2770cee11f06152c7714ee18a9e150c770582f8302058ac16c63924b960ae7208e370d323872c14c05d099d609e02b97f38f165fcac12c05b029d605ec0b832eb0471e9cbafc7172ebd608600784e0b03f10e410b8432b03b03fcb89581b844e5a7ac0cc5070a063b229c8c6e50fee1c64a9886470eb528e630a8d189323578c16382e0803f215c04a8027002e025c4c8801f03e2053a00fc01f048e26440138017029d264651c8095012e264200fca39012a025c00f899183da4e444c8523b812a026491d5817802e00a4c0b506181e2220251cd0611472184450d50618c963bca783cf0723b9007e00f80950056009c00b8029029241840a6581787060aa27abc30d06163d5a9f3c3830eb94e5e04d809927cd4d9e91a86dea47b402c0c08fac9ed305fc7b44f098f46056c9b34edf9cd61d92746c55f272d393e04c8097247939367848ede9c9339347468e490612393a746c30b061a3a32c0ac2d90d154b5e16986b6a3a314843484ea38efe4742745c7ef292124c63da82c10d6e1e0c1fd48578132025c96b41bb9262215c0dd4e4d9c9a3a2c1878ea2b0270a54aff52dd8dda4b72c08c319069210e410b80dab01f199c01782fb07624a9c91584390aee073429c580d8132026c915580b85f63794197917781ee45dac04c295065504be1cd812f0771601e3cd815b088611dc47788bcafff370cbff8e3ab00b1e246b9580381f6013abf3c5070a125f9aa85c7750ee613b4a8558018f921f343b257e7afce) (ReplayFast.packedGroup 6 0x1d6a860c09728e5402679281db2029158e2ae85690ac643027f4c19b2f253c361848f0c9e3b025c8718fd130d9319e8048f1d03aa3fa2418c79518cd02962ab85470b1620c405251e18dda4782b50d0a92d41646e2d08ca8b2331fccb884fd18f0e3bc62da8ef09f4f091c0f74ef18b6600ca776ceed1f4e3bc42a78fd0a507024c94159178c8a1fcc3f459158c2a3472c89c4a72e8e14eac1ac55d3069644608084830725643e81390230d324012b2dc7cb08ce55dcb2d87e8b21b1efc49b891526520c2436148818f261bd48aa929f2a9e4ca449e8881102a03c43a3590b920624549e085492765642692c8577254d020e0418251020d641e2cd8760b20b3ab43a28ed4ac13582476b573d8dd219d417c86dc9ed33da4757519385f6464a945c5772e7904a60e685b50251010e918928b0085515604c9454a2ff023c8bf59038076482ac80c5430d8163fe22b8432a53f455494f95ba8d7f42d483586bf215963f60ff82091f2d63ee03280671f492e1e30a8b2895f30fd4c454a99970e2a645b48b5f312a2be2c7cc53531d963de30a8d20b1eb185468958f38b6a05227abcf571dc963c6ad392e487d759241f558ef819a14d4305860d246e1e0437158ed8c5a182a9a3c7e9268e1faac75c03901ce060c03b515981220ccc8cb4fb9a2b23ee2a03c7f5280d634637798d12dba4ec2c74c407228d639e20b96eca3134624a3a58e58efe1e0c35958e38c5e3bf2c70c659277544fe89f8478b1bf184c60b58dd8aee14e2c6dc29907065784268928f0661636604a8328a37711e48dd9142b19b63345a358d1b1a21a22c6bcadb168e04c460758d5804e051a0a7c02f003a053ac69cb210c26185464e58d1a57a0a9434858cf85160a5c0195825a22e6092c66c6131ab1355e3098d56aa5354a459d58cb95b22d140988c0cb1933d4cb988f96b18f0b4c20158a984b24c6c35753d9a7b2181a0bcc12102f1319e3cb879118cd44bead6912eb143040cc5458698f326282357c33f0d5d60be0fd982eaeb7115cad656658dd65d6aaf8c02d2cc9572e3c095f0804719e40114819ab962062c27c77530d148c62ac9230afc71fc4bf1583b8d5a60ea417c1a7105d604e082984eaadf083cab757d3883a604a7ecc7e51fb15f1620697d2af5b19b4be25771806e5eb2ba5c7b32ee15cee2bb974a9cbb3974b9d51b58dca46d2aabc02b2aad35fe3dd8d7e9f831fcc7e058618a466182c35c1e530d5491e37392468c871ebc32157b78dca5edab80c4692e015ace1d696b2acbf1574b2f56b98f2a554a941c0ed2505599600c96b8abe316ccaf84cc984963322ac4c3a32b110df63cd837c8c7f18f431f55cb9cf65992aabc0172b9535fe3c88d7e8c831904aab484d909a0582a29c6db0dc215eca294f9b9f360b92a1fc0f5287d63160d2981ca8470194103883a890b12143e7508fa846423ac34c77b0f0661a28bcc4a522f1630e1b087010e916306379958eb17f108cad258bd881a3b129eac15b27a962ee1c5824909255f8637597e0a71b1e2c9c658b98f4e50ec16593f8b16f19949fc86b106aa62ca15ec2bd05821ceac5ac7b12af20ea423394b2a6534ca43df58b38afa1cf2c53c503314d62c609593d4b15f1bf43cc8f98b15b2304ad458ab848e1952a0ec78b283962a62b888deb14f196434d58a58c5e54c2c51d88b219e10caa1bc27f25e148f613f941aa2b345646d887071b69456637b86fd1b593ee66d98db90dea36da272d23d1d5d0ac680b8fb903023aea0b1c08d00c6037ca1b400f81be00dc03b881d108a232404680630412159472a85c122b2003c0b182b109c94c6e43a882b263624e2c50c65d0e0e1a72c4fc1ff03fa2522c4ec1c723ad626e2ca85eeb1331b8436d93a786a21cfa9c7c80126d53e669c787469dd71bf49d34ee99f323bac774589782b60f7ac4ac15b109d624e1818272b1231ca44ca588f80b6445c0a64ffb838e553274acffb1f46060474a588d85ba622e1a982c6b087085c2384a1d84be28729e2c3a1278944fe89f83daab0f1bf4ac357fd88ae3b167629596a717093cb5e527b8dce610a508c27f1206227cbfe867e92bb195c3b3938b0db91d4603280630311174e2e9811e8b9715f41ab821f03e2025c2e581f502322844c4587510f1a2574895968b2532041c0d4979492bb1d44508988b03ea07c44ae87e5038e5a624aec7cd0f1a1f941ab857d0c5610bc91a988f0a711d46508988b043e1f940f885cb03ea046404b857d038e10b4322927b27861ecc3a8895cae6b33a425e8d1cad7b0e2c2494a1183e21f9410f857d14221784b5d4a118fca087c21e857d0c2e28442ef96bb838e1912508c00514224c364a48a128b97087c3f281f10afa44d40e381c303ea19142e58015261a5cd40a6530d8fca087c0f881c70afa19142e591350f6e01b41d4806f08220ffa93dc7e50afa4894c3296ba8b97087c3f281f1038e15f432281f5085e172c91296bb0ffa4b8c372878d0eea178c37094db0a71172ec4591350fca15f410f81f1038e19143db81f503860ea404b930d0f9a1d442e587868ea33dfc93d804d0e9e1d4408345cb8fca087c0f881c70afa172c322530d843e1f940f881c7226a15f432281f5085e623433686e12d7a14e4986988f8bc6536ac46c357043e1f940f881c7311615f432281f50386025c44c92cd2532))))) (q (q (q (ReplayFast.packedGroup 6 0x260e880d300e201bc035802520a63a647fe817f0c963d6c82a81e503d608247f08f1302225dc4004881d20a2215430cc5390be206e22e4c07100de01ac2e486190ab2156c74c90550302192c7fe461980e201bc0358e9d20a606042b290010c96416a2e4c07100de194432385c903023ff42b290028b9301c4037806b1d3e159474c400380de01b40018fa486770a5499140038006195c522400380da01ac73c944f13de23ec2ef82250456088c27286b90f261f0449e8815126e240c74a807100da00840c180030b920cec01d803d0c323cdc8918f9c8c33177c036869709be1d4c3408fa113560a64531433ba89e177c35c89ef0f261f0449e8815019e0744002806d00f6207c415886f12da0cec30c89e50aca137cb9c8a6b14c218bc7ea49e59d2a1394038806d0042005479b9123029a3e741d993548c33030400a918e8b931e4c3e0893511d628bc26f86190b9125b605080a30c22177c038806d1f9a1d4e34c856509be57f4b9c8a6b14c2299c2ca96f6867701b477a400389ca1ae44f787930f82250446087bb019e074474a800500da000c19d875312da3bd40468ec123a60cfc23b496d80da3e823a9c4e5000a0cec03d881f1056033c0e88e9513de01b401091231dca0b5404680a11e660d748e9433b9d2a13940368021007600dc77291231dcd000e35c89ef0f261f044a088c1126e240c19d869712da000c003803b007a1a043a986b90f763a54272806d00c2465c43b82b307a210a4b948a3c92db00144b6895923a525b635c89ef0f261f044a088c10ea70cfc19a84768677033c74a84e5000a0344060807100da00846f38f37224607a47ce8f8d0076023c8e9833506760d047d58fa91f9e1d4c73848fb8d7227bc3c987c11282230449f8817127a205406781d1000a01c40368061002a06140c4803911f63e4c328864b1f923f2c075855b207e207440f8827105623942c68ecb0142630c777917f287e3e3247dc6b913de1e4c3e0893f102e06140c480391282230406781d1289e0014060807100da01ac01280151cce19443298fd30a4a03ac2ac903f103e209c41588e5099e1634be18ecb01423bd235cc8fb289d033ea2785df131a3a544b6944f019e030474a82570bd227bc036822714ae28bc7cb89ef21b224fc40b8657148a1e4c4ac8e95004200540a480cf0182095c272800500e201bc035815b02aa277c20389c3279a1ae4c908e5f1e8e3d3c26e927093af18ac9de46578cae513a4d8c3970f3a110ca67894d129e5a7c44f88ad236e0f7232bc65711f717a452b465791f60014038806f0d6a1bcc32b8e7b136229a4a1686171d52177c50949b180de01c435a86f314d622c421e971f13e9195e0378071000a27bc4eb87ad0d6e195c9fd89b11412177c53149d780de01c435a86f301a6034491487b50f662794a5d8a6a9363275c03780710d6a1bcc4d885df14cd26c63e18937127a240c40a89b093af00144eb8a05142629a431a942c91f70014038806f00d6436449e88150d6a1bcc47d89d7142639ec3d68a0d27f61adc50486570e920d6c69148fb80de01c4a018e7b0f5a4fec35b865714963efc47d49b180e201ac33e971b0e8d23ee21e89ef21b22504460806f00d623ec8a582e091f73a5427287bb085227bc14a88fb1502568c4d84a4b8f5a4feca5f879500e201ac85786470a4a12e451e952f1495500e03780710d6a1bcc4f79403087a5c7c52e94bb13bd500e03780710d6a1bcc4588a5ca803056c7de51bd853a46ba4ebc06f00e21ad4379800513de52ec458974313ad40862a292de9f671e4c37a93289f471bbca6a4eb78fe658924edc2752645139627289679d2a25b24afc9670c2a257a4c0c9810c2a276a74ac5eb289d1d063a086069ce30c641c94a3581ce03a48de44e589ca05eca27850113de01c4037806d00d6008400a9401138605344ac8e83044619442ef8fb3145e436449b8941113e230423c843d07f2277c89c815b088204cc7d88e711f461564c3a44e5a89e27bc06880cf00de01b403590211d2a500ca008a3514ba3adc4ef847109c93ade037806d07f25c7421e992d148928d651a992b13bd28d651a85df280601b451785c11f6d28d6036806b21aa24d447587971d6e177c517862f02b628d42d085c4a8270e8cb415401a826295a810d41314ae033c060817b04ae5b0c0f2812b04461e344f780d128021e5cc97993124021f0449f89410746441421a8439102e230421e831d2546061423d86e502b64082c98d40107a2033c060817b04ae5b0c0f280d108e24642c97c5df289d500611189ef00de01b44ef83f9280210f43c792b2b25b1a6445844e588861392c93ca4522aa24dc4818275053a4bc451e5413a82617a406880cf223611c4002992713ad64ae3d89400b2531604993536b8dda4daaaefc6592bbd649e037806d2fb552fe038806f0cda1ca4a5f592584925712c91c7851de260661818438ac0f016cb0347df8dd20bec96484370ef21e0c1d4821f0f9e1f7c953443188621e1abfec4572b5a5ff2b9bc7950f2e27929c5c423271542e67be8ed52e6e42e2853cfb9214d3df67be98191d9d648611591bd01d2062ac8fd62308ed6476c44978529bd640686393432171582eb0585c8a8e71be42c187469e171bd40ebd9010e8d074e0e981d703aa3d420e9cee503a63c2a871c7cd0f92) (ReplayFast.packedGroup 6 0x295e66a861114ae3382529ccd529aa294c3788a5d12d929966718a0319d62994123961d17d25a4c5c28a6712e529a63088cd494cf18bc0e398730181299666a861119c218f42f74a638ce6587a530c4672aee1b3c4ca4a5d90ae18bc4714a578c5e5174ade946894a70e8cc374a4b874610749754a458ea64a9a3a6c62f2536071cb58945d0e9a516251ec62f2f1255ec3054a2f884617ba506c719141928a695d86b8942f1e349714a138e3218bc506c6b90da647cc3be91b5085e5e22504ca1112452816bd18f3a93ff0fa4bc249f580064594468840493df000c06b979d25712796a6b96f693871ec44e149df80061eb47e08fda93a31fc49b549c380061174c5e4981882e0dfc14a89809373174435a49ab80061fc4c1692992989268e37693e6933703dc0f844dda48a13748da498d8c6a25f24c0d39f05ce4424249497d80061eb43f994c71f8242bc379835729864ae24bdc02d2c7525e630b916492ef19b439486e292e733544b6c61119c1259e85990ad12cb17ec7f74963ae7e454a4afd6cb01ee0e4a4acc41d2209238e00181c711c64b0c0a2992291f7248cafe48ed80063bc4bae803291c74c8c1d181c730e24b248eb46d38c5e1e043bd86070da61ae243ec6cf0fd921e6a2e95190da2516a3a9c00323f91d362d9928b0d711d0609d865e8e031ca4ba046b98c5e4c42340c2a10181197e00195f48caf000c14696790ce63f4230ccecb2c5657f226ec6732ed112fe054919289170ba4bd7426fab2e1dcc3be87f508ae61dc3f68741286505462f787af02a25b049de42318e524f1a0c5c4230915055637487ce8183000ca2d92c305ee3bc2056c1fd26524c9c1a1855d01de4702038c20d03ca095a037c0e922d5010e2e0804280db000c0a2967480d71ff41374025a6ea1ef2010d6af02e500567618e528007000c2f4944e800b1974a424003804a005403684cf00060054002802100e2053420b806f00d60a741714071800602b426e837f01820054ad88003049a02b2036c4dd00da005400280210006105c0a680ad06fe03048be96e680db01b47db806b1d7201c40018181015a4b1426e800309064052038d44f0006062c26e838d000a0d6c038806b12f625e40aa8797325214920aac00512ca0554118418b802a0014010814d015a000c037806b05c609d40c5824d1f21062e001800512f6258c8a7868112c902b6c9784dd00060dfc002806f00da008400a818b028e12fc32b865f1f22120c1fc9737015a18644d140ad8006137400a8021000a062c0a380c106fe02b49e68ee5142e027c4c6465f8cae12fc002818b0006197c340d3f704635cbc001806f00da538c21e84dd071a001403896e30461197e4b987950cbe259232bc0050cae257a32fc963072e4f348a84657897e000c20697370316260430cc98d2dfe270a25fc015004200140c5814701821374001837f015a25ec4dc899b13a204c425f8ee48317000c20b818b2d8512fe04f8a28889f125c25f418b800a008400a814881a7125c899400594ae17ac2f1800501a6000c20c84dd06b601c4037806b004a113c1c682e3053a132c0c5893d102a27fc5298f7d0e99180e20c84e59002094c24740d380061064bab971d324d001600180d30bd61394400844f04a6512c32a92c50c2e180c21e80048c07139400182532b490016002930c81a7137400180d3018217acbcd44e58846000a26ec4e509b9170e3ff84d089cb000c037806b082e0b9226ec9c309ba000c272840d13bd1396037806b05c9137652b806f00d6404a227c00300da01ac12981b2880b20048ce42378a86153c796423192f625e44be94b512ed062eb9b87bc82b31ba436e40b9846e02e41184155800610149fb40d182b60e5c47640618ab6640a004c6f52bf9000e4b3944f0bbe28bc0018061030205f400486b90cae3a54272807100d6008400a815b148a277c203814d1cd25c947df973914b9018627286570d72513c2ef80d1127e205c49b889f0006180c0ad89df080e270c0308133031600ec1de4061801227bc27286570d72513c2ef80d112822304001860302b6277c20389c308f224dc44f82610d5e45d440e887d11ca21e4459887508fa0cd44ac8a4502aa05643ca893511d624f4485800500e201ac0309745100e168c26e865f1d0a170c3288ecd089e03c42ad93bf0b19180ea2785df145d17268ba881d2e8903463e090d90f262992067c55909c10026001807100de00243288647289a06047fe875320050026001944f0bbe01c4037806b0012060474c868100d601bc001800903023a54272802102fa398400a814d1d3a36ec4f7822b0446172406780d30182009474f86490f9e034474d853b0a721ba430193b681a301bc038806b1d320014068858b11c64654ba6815b080e277a100c3611f650346060806f00d6009400a85430a8e3a5c98b8e4a8013000c2e480cf0d72195c74a84e5000a27bc037802100121d4c47d817f040240047a390031bee03ac89186490f9e3fd401d903f103a209c46488e50b1a03447ff974d02b21862068c0d301a2030403780251cba14ec80398630e8a3fe230cc0932f3e474c3c983610e024ca2100c1d101a601bc012864b20b63d740f281eb1fc63c541008111006e5dc4905881d0a8e215430c905891f701bc0358e7f0c963a7a3a9c003289e177c340c5c1145d)) (q (ReplayFast.packedGroup 6 0x127a4fec5af1fc127564fe92af13aa338c5c2957517d12cb612a96bc965724d486d8937122a61e4b1092e6963b0e8c887841705364454b618a0f823205224fec9d50452295c1268417080a0e2c4b981c7276d276693b85ee93ab276466c89d9145e4abc949893521b624f440a8937122a240c1838ce3045211cc4ea8a0f13fa335c30a8b2c941f24f440a86e910024f0c58e8a0e93fb1e4437b94832a5e4e04c3c92e704f21d243a3855b04b6112c078854313fa412258ec2fb2e824d24379874911620d6c21e9193086e124402a943e941f0bec3bc87750866642495384530e7d27669578ce30f2208a450789d91a0e5cd4a974a0f84524abc1268801082a339c4ecc8f90dd20bec9e1959b0ef21dd421999091d99275661e89d513b230e43a488b11d521d1c19b80f12501282e37893c2940f108c95a49878746105c97549638de65b22114cc3512c62c749578797228624d44a090db115223045958987141e282c64a8bef165e110ca6791dd1c8e4b2c9d784770ad20824114965c930f322c8a18941118224d445490db126e227c3cb8443299e47748d492e7237611dc3798569140e07fc8a791392b9a07744c38bf6965733e45ba8c8e963b258c58e8c3512c64abc66c91431282230422188b10de61bf437b91bb2b520d945c28b2b044e292c5614b2b96565d045964b758886450c45889410de61bf437b88c119ea33dcad4974106ca2e22503d317250a2d7a4b1d31119c64abc61a8a2f140e071c3cb9143126e24546788c9517b655d45ba8c91087a258c21b852705d20bec94a8c929923450c49a90db116251d497386f319225d046494cf1926a436c49b8915113e071caab91dd0c2e4b0ca2d945d0f0a0ba4293968325ca4a541088a5330e604ac00191391811281e0e891e3228624d445490db0f2e110ca6791dd0ad24a5c6788beb140e46a48a7946f259657348dd836903f650a294bcce9252e450c49a8443115224dc44f87972d0e51bc89c92cb23760a0c1b4883f82fa20fa98bcbed2e823022988cce3145e555c1d18973038e4c428f1d1e319194c4e1d182a12592070c5225311a8261a04972821f11c6008a340c1c70746504c340821f25c930e637986fd0dee30e4ba08c3aa4eb0e9c93a530d8e2e4b3a0c5c25303154b1e2939276a4eb091c0fa8739233647b493a948c9037206c44e52bd85d21bb4a8752bb913e547295cc15b0c3644c295bc801049a124295ac80127254abe5178ceca5335fe40fa52938f7e450c3cb8c40a50b0d94ad452718e561cb406d525d807639d2921c72b27ca15cc942484f844e213a26ec7a50e325f8ca98821f0dda1c6492197e309ba0d3c4d54a6b8fe229aa66cccd9165d4916bd587e8a4731eb489546578cae4fb291bc2271d95319e1b28c66a4530dcc1c080da99b3185466c522399b6322630a8b30963b2c7430a8c88a42b083c0bb51fd818e035c12b51f383ea015c97e4e598f62596a72bc7530dc5005600a8e590a86153c72b51e98c76479e39d87eca3cb184467951e38c2232228edc46d323103463d180d0a3830aec9f951858d5a0b8207ec0fd011145ae87993eb03e941467f18e6723b6036a192d3eb064a0b824f7c0c901aa27ba529c2172b6528be52984572b5a28bc212905087231fd431d83912df23cda517ca532d5a294c8c28cdf158633ac3ca8a5304de33ac22b95ad22d628bc4e18be916525bfc61a519db1020f321c8c3910fea36ec79b9690a32b56b47cbc38b1f2d463e12a80da945f5ab422b8a2f2589461612998bea30745ac137c62f04dd45ae22b9191082e488cad247db9dfa18ec3ed4b8781ee02ca530c2273129294e5298a03940633543088b8714c23382001c0033245452e0019454a183000c8604f1d80063c727e8c0031fa13bc60018ef0a257000cbfe50f980065a8286fc003268d436600198cea0b7000cc685059800663ba1f5c00307d5415600198f0a0a7000ca29505180065902809c00331413b160018ec4a00f000c8f15003800655ca800c00330b93ffe00198569ffb000cc3342a380060a8a7fcc0032edd3c660018f189feb000ca694fe380064ae27bfc0031efd3f8600196889fb7000cc3f4fd580065a1238dc0030e353f3e00191849f97000c9894fc980065d42468c00311a1237e00188de9f7f000c92e4fab800660427d4c0032ca53e9600192bc9f3b000ca4b4f97800647927c9c0032f753e4600197b49f1b000cae4437580060dd27bec0032df53d7600197049eb7000c8c14f4780065dda79bc00325693cce00195d49e2b000cb694239800608e2789c0032cf93bbe00196be9dcf000c9e24ecd800648e23edc0030fb53b0e001968e9d3f000cb39428180060a0274ec0032c913a6e001968a9d33000cb3c4e978006569a74ac0032b5d3a1600193b09cff000c98c4e7b80064cba738c003258d0dde00183769cd3000c9494e6780064aba730c003256d397e00192989cbb000c8f34e5380064852725c003246d379e00191e89b77000c8954d23800643e2149c0030525036e00180da9503000c86f4033800600ca535c71905f629aa486c915121929ae26e87e694cf1ce4c32802294cb119c9274a6180061fc4317929b0c825a3a529ca5314af2ca430a8cd494a7322c53294d519d2338c5298be914ae5b1c5308b85186a09fc1b28397243e506c21e989119c9) (q (ReplayFast.packedGroup 6 0x101c16083fb07fe59dc0b694cd1132033432f4b6f96060e843da84070582119c1fd4b0390265d7458185df10622f040118c7b185e2dbcaf78c7497835dbc0118bc1177a541c5be576faede008c3de8da5198625041b298acaedf008c6b18b1baa0e32aa58bcc292bde3172581c8132bae5d742ef88310f7e2504460976f16062acc5b58ecb06ca089c58d9613162d5dbe6558caf165632d2581c7bf128223045818adb2b52541c1b28aa296071efc4a088c1246e56a4a83844306ca468c5815237968e48dc5d35769ab521d14a5d575d8f1a1bc49004f4182b63d0489b55d78746215c20e8741220a00c4017801d0cde13a4aeb95398746441488a88570f1a1eb47e886b1039e1cd42359538aea311acb679876ae934f64a3c95112a0e59e296bd91b194d3d1e96b85249d3f107474f8f46abaf5974aeb82bf3089518e3c0877d0b021464a318746ae3b0aecb8e51cbab8e4b9a462c4ed0f6623145c44875825a0ad2330c423048a472a15ac8a902b644dc1ef8259067e0ad443a88070cc2168c47357158f5a5c52ba1cfc10c5e51a2a94cfc114793a16309952885475b749698e8505453d1e7a3802d0cbd4fd61ce93f4ae7f071c972573995124a845415737882e10141bf8812ad635ac46aa572f88ae4912b94c783074a0e9c7429616ae4b056c96552fb80aa0c8619092faae4714748b252d182ee5e14107848e8e8310743a096c282870a6c0a192d0ae3f088c0c44d2b966a1854695571d85ee09cab8dc7972dfe478ab8ac7350d65102614f8408ae0b1fd422b9876adf754a430a86131a29163e2c785971efa277c31d991915014ab692792ad22f5318e3ca879718c55be64a088c108ee5442b24cae9156a110c55e51c185ee470258ad64916295b4e3878d6cada3148c17256c98ae21cf2b5fc78d25995af60e1803298e71e5c3c98c7283775f1c867832a822304440dd4d31a0c634c2307c1cb0c1d3a560e58e950c161e14b674e95839618320e4c02f00323e3474a82f30392036ab57d6cf25c95a862148f9aac7708ec9d843918fca0e42630c79318c14d86291875ea1af1e3486b9191282650fc9b081c32c755a46a8893a927b15a3e1d8829d2a9a04649914129876204a29e6c3a32b2509961c682e705ca09941aa835327995a2e62993a919555a26167875eacfb5a2414d828d2cf95a261e383cf028a3a7ab42c06d079959f60368e9f079159e6c7b8b46aceb0904a27565d87464414a9c9843222954e61d19105254610caa36c349260546761d2919ca30b461429253d998861854589528d8e0e52ea630c7950f2e3182698c6ed070651b414c8d3106621fc49464d318dda636a5f3c77b27b12d36a9c8be6966f34c459b8611169934c630a86131a613286317965c964b328430a8b24ace75a6432a565d885a42bab2dc29d30bd595e9f582e0aca710a49f582e6ac9318543098c46ac831e443eb562fb22a2d0ab15d5db26460e8cc2d81412c4b2e242f7562182963b92b0ec12b281557d644e88a922315766c7a8b38abaf435c88a82172ce150e6375878b28711c3e22194bb0e1e2522aeac44328f549d620e878d2c36050493a985eab9344f420b958916391c3e387951eab7b007c5f7551fa1aa250446094bb0ad25374ad481ff2a3d56ce89c92cb02fa5372ad8c42306fe4ad2ad7c7fd0eb9569e06282bf031955ee00f841d0f1a0e8c88296c3051a0a6c09d8f7f17113a6e7bf86b2849f106422a8ecd049e3a6aab9c72109ea1ad2aa3c7870246119c1fe552b823e0ff29ecc7810c5e4f6435c55198c222e6a92bc0b103e113fe27f92570fcd545e121814886eb0dd4b7c405580aa01640fa44a58cca4fe42529582aa1f0b9c1f382e08e4f0e3cbf0446d88da1c9cb9154d38c6a1952a62c43d258952fe14e9666a9670dfc20254978752564aa42c29f051e00caa2cd48b28af185cba45455a63a5b643465453a8761f2caf491af0caa510cc5b544f8c621952a26c1190869512e03698e8a51f1e2c33385b0a51b4a3c946543f860a0d14a2b528da51a03dcb6842c58f6a1c8c16286b29dcf57cc0d04293852619a47734bf98c22353a33bc67704852c3e587861517f111be3d8846f0c761faaa16d3ad23da02cc05a85252cae007427f5403aa562cf251cca39167d4fee3799722a7ef0e0c6f24fd59faa4072307cef10c1d4fce2289546a7cf00648be53e58476123a9e6c7ff30aa1d729e3d4db029657c40e0962ea78b4f3c13f8f78a77b1e0430353b18b22166406d539f88da036a9c9c46308ca036a9bad8010d494dae08f919082e70e841f48173022e0f229aac0db0b3652329a3c6b50d6615e4b8a532f8b36164c06d4239847204fc0d9531980ba576298bc1a10c0d4c463228654a52f1eec2f752938046358a940c38323c1478ebfa8a92a21f15b4c4150bd912e0db27ead2a92815391e9bb857d2251341e1d484512966543267cc25111bd33de201811f27e12cd65a58611166933d63f9862f29f533c6228848e99b31ed4160841102ce1e341e58fd482cf0eb40b34c95875255e42338c93823e100a648d5d70c0d323e39a873301b530f604295169873114420688888caf1ec4233865731690ae615c828d05c50f2e14d83ca97df105cb6183a3221e0a3414d89870f1a3fd45c48fe11fb619b409d8b1c97133fd485e4b759002094c20a4b2f85d2) (ReplayFast.packedGroup 6 0xb406a83048e2b089c8d1847d29ba1d44220843f06c60c2494a87152c954c569828654a627089c8d183d503114a4e32e929f0dea3ecc174869d06b60ca4155978ca50f1bd4c5398508e830e8c3a041c9804e0722942c7f329a549d67f29274a4a7215c98940c19de60302471cef311c5483e3fe9906a3ef03c4c1a51f58a025f9a296c77f0a5947061a4991099fb00bcaf8446f945e33f21f9c7f308dd05e61f98178906701a4419516b822a5e2a8b4c06326293b0601b8ec09d1b01a47464ef987423be2739c0e71ce53eae04a8faa91df1e8c47750ef81aa5c0226cc04109b142ee01e9286a00702648014fe18f2e5bfa7c6c35b3109336619a90ee994303b48b44c8583fe494a119c0ed0465318e374980a989703d4be14b898682517a462d5ad1f1900163cf800490eb48145f942b584ea45ac15a94d105cd0ed602288a9072e5e3c43a42df92960f7a15ac1d1044607d40f793eb2d823ae492e8fb683b304743dd842902964a5c7b981d925023de43dd842902963dcc15a93cf2bc65584bbe93d8856b1eec21496931711076608e87bb0852052c7b991b90f8607648318f79049e5444462962e83b31f0c49b8915120624d43dd842902963dcc34993cf27024a8413a8c4b278a0b7c15a81dd03c2076480a8f25076a3fb2625c7bb08522e260a58f73161607740f081d9202a3c947f6953b076b47f41068e68856b0ed40228a9316722c4c4c5812d0f2a0ad24c3c58521a123163d687f30cbd1d8e3098bf48e67422c84885032129059ebc3970902e904760b38a4b023914f611393ae823b059c14a9323220a0e8c42b811d1fb62e24b8e806d0e664a0429e473389d2215c7ed83a30f1a1eb4b4a86b70d6212a415f87331e8e165c06d453d82ce418c14a932310ae04741d18fdb2e3a01b45c4878d30b604f43b19105130e35e4183868110621efc49b893d2ace55b44818915102a231429e84b92ab619f4a97876d18ae351c56a84432572354a29ecfdb0a7930be25b877d0d6d203e15d82728a7b13a429e84b70efa518c7a3453d8a7a203c2bb956b0a492e260b3829526461e3442b83a3023a616c09e8fdb252e1d8e5c491c11fc104760b3829526460e8c831878d185e1d8c37683830662014c8fb9505029204741704763985e059c14a9323130e0e8c42b8d790f1a093c3d690630fe63f04ba8959d1502036c1c0808505c204740a4805b00a61494083983b241d047608e88390ec530be0b38987074635e48318c4b070630ba625c167052a4c8c4c383a31af2418c62586ed06624fac029950505c205243af811d26e9312e1d18c2f93aa093c94b863f2a224f64b179479249e45ec32d843d0de65d9c9928b33044e2b225bad81f29352c5e85990bb0a0a3b5a528d09d1d7a141484d48c5ae722944b698c5885bf0afc1b982de8ec71aac292452d8f0a3284bc4440989521d8a15cce6703dd090e25e8ac882cf059c14e895902ce0a7433296170f1a1eec42b932300b6090c88b962b0291090e0b3829d2bc6090c1d190dd2646215ca1d94bf0f961994b0b84c3049e01b415d827305fa0ae429686b485735bccb6498b325ca079432a424fae9258ba121c7ad02ce0a7433296170f1a090c1d1932309525c2a121c7ad02ce0a7433296170f1a1024261885707464c8c462878704860524ba185b682cf093c0b38b16849f0ae45ba841d185e215c0a1838d227a4d0474f803107465b0c12784532a9a1c84c35875f1de214c472e8606985f2dd420e82b910ae0e8c3a091052c3600c4017801d0cde4454aeb8c2f2cba035439182bf039e56ac77886070c2e59e4a88887b27b130be337801d005e00c41d1878d0f5a499ca9c4bf98886420a5bac2b92b920ae43c687bb10ae1f6c5ba989b17f25a2c533969097f34a4cb3c4b758572215c3ed83a30f1a177c5929143126e240c5ba863f14ce51e4a88865b23c64eec59993d90886468a31fd4031a2e18fc5fc4b7594ae18fc4b94b25acf218fcab3470d82b6089cc5842b9964a1c347f282b92c5d2c96386841d05722c9463187bd126e240c882827516ea357a592d57b0e1b2c5c15c86932eba30bc386973716391c3664287bd126e2454b9c8941118224d44548b25004636a46d08c77198a2b946be94bb29ba110cad4815b0e1a627c115913727ea0f62617d5bd2eba0ae459280231abd2c965928bef968631645decbbd088635d25e0c04905692ef68d18ad696eb4e046b64b6f8cde587a15cd75d05721ed41d082c1080e0fec21e8b6f1fca59e4a3f947882cf101c8828857080e451c14683a10f6a0b040b383cb1fca1e3466c8f7f1e3a55325b7cb1705712c6e8fa85ad1fc12c5e1d087b5080e0b041fd83ff0436215c882817302db0e843da840705820ffc3c6816d2cd63a6215cd75d162e0ae458d8b6f2c322dd4a3c4b6f8746586cba44b1b9062107488282750f7a24dc4818d712702358a15cc2b9162f178cbae885717de2c5c58d8c5300462c0c6254b1ba2861e4458d8b2b22862504460893d102a32bc5d0976921a12c6e8a1894111822c6c5de928519852c5e62e87970f7a25044608d6300462b6c91b8cb496072c5c5b542b985724a5a32fc941118224f440a8365273a57f215ccb030f6a0b04b3b840716de197c5e080870796059c15c885700652f061d087b5080e0b041fd83ff043605ca32fc3a10f6a)))) (q (q (ReplayFast.packedGroup 6 0x2b546a38d650cb24c8c09592811ada630c72292f100923ed426f86ff0d3516ae0098c5700261f0c49b889f18121eec214913912a6346c56a8d470c22056c6a98fb719fa05d2268c35b05d260221dacbcf18a65a4c5b54287a40a310a100d3a10dde1a2c3c1828680271eec00985ee83b354ec73441bd8cba002437a8b852aa62e62039c87517d1004e0de8073023a004c9ec8c550cba31843de893d102a24dc48a81d918b200245b592d318a6310c785952e83b34a043fe938d015b008c62940738026313c3ca8073037a1f0c4a088c1127e205c49e8815121624dc44f801318b22acc5e789e1224a02b40ec8b1318aa04c411391a30e120804004929f2f820bb40c28887284502b60de801300e631644f089dd0f86250446087bb08520ed4629843b16d63b2c1b29613015a11da21dd06305325c6437796dd2c1e06ec1a3c347058d0ed63e18937122a54bc62185490c22642c13c8c51026f315437b974318b901ce3dd989b037a004c94087fd0f8625044608ab313c62f3c5b5969318a61bac39384d106b611f41118227291a2c4ca778d22802701cc5668073037a435449e8815126e24544818013023a04dc6a48d450cba002494f8fb317320ba41ad98091a261bbc78593c11a85061e42b968f1e6504de00980732bb20e8c5198137054e350a009c7bb085201cc86a8937113e28cc600951b22724e0c0998275025a2ce40098d430b7e344c7db861102fe350475c8cfd0a4202048004013946228b43cb865b2a5e09ec47e849b0026344c30885aa80e706f486a893d102a24dc48a8903076a0474039818705472b4c56b865d00124a7c7d98a9d05d20d6cc048ac90dde3c2c9e08ad0830f478c4b881870dd60a74b948286830f2b4409bc78d14cd01ce0ad81bd21aa24d41da811d127e205c475893d102a1e5c2808073026e0a743a8843b0b8e17142b28843148e29246b3985b26460a8c0959787173e4f540c38fa121a257f4112803b0df660f2421c15b21aa24fc40b893d12161e5c385889514aa4c8c09597871f6a061c01d8fa08ea358bc44a8a388877435449a88a90ede44dc21e85a10ea2225421d4751a826355209bc13721aa24dc3cb8751148e356c1d1933d0cb654bc13a892d00920f341cf839d02564dd23a8c79702b6435449a88eb0b8a171c2b2893f102e24f4485870b112a530452a8d5f072a4cf4a97827500920f340958fb4826f0ecc86a893511521e5c3b785a52f1e04dc5238d5b267a2f04a9741378f2e056c86a893511521dbc1ef85a30b4a24fc40b8895055e04dc52a8d5f26264cf401d8a3522d110eea098d50826f225409b8d5e80e71eec0de83b531364a0454b87fd0e86056c86a893f102e24d447587970a0210ec2e385c509a6159430b87510ffa435449f88170f2e500ca9784b90a4a1954039971e8ea3056c32a8223047a4f540c4817700723f4cb93918688770ecc86a8935115224dc48a87970ede1694bc7843b28064cf4a9792a117821e5c0ad90d5126a22a43b783df055e24f44858709226e10fc220978f0b46169449f8817126e245499e952f254204dc0249313146a45ca21dd0d5126a22a43b79137088610f43cb978f0b4216941d98937122a074421d933d2a5e4a8409b8bc08877353c6b1929b21ad04de3cb815b21aa24d4454876f07be0abc49e890b0e1244dc21f978f0b46169449f8817126e245499e952f254201247da880b108604da1dac7bb085206f486a893d102a24dc44f83b503b2074421d85bf1f6e056c4b88ad7155a541ca8d913915b601144be86470c96425480a80ef107d16fe0bb93092f0e083c0f7443b8f7610a4716873931364ea421d8adb12e21f6a1dac1bd21aa24f44858937122a227c3cb85010ea20ed45698ad7155a197438586f527663ecc1cb951b227223f434e869b06d2096402285a50b7e3a342209370876b435449a88a9126e227c3cb8881112a291c1da8c06912b056c86a893f102e24f440a890b0f2e1974385870900124a7c37a8fb330a21a741b48067055e4124176822511064f540c48821007240fa440c15b1816359c1cb9139259653049a28d750b3e1684b5847518f7610a40de90d5126e227cc4d9281275210ec5698a9d155a2b6c32e951b2d2623f413a8ad10b4240a45f38ace837b1eec2f781bd18510a9e14e86eb050f0a9c78941bd994e06f408e8abb0f7610a40ad87511f6d06f66538895037a22046568abb0cba0a7433c83b318561ef449e88151216056c65886f51f660a1c34e835b206a3e84155819105c21484afd4881995a32c44408caa912b1eec2148b790ea305d49849785024210d2143c65d0e164a7c37a8fb330a2096cc8680f106d6225414341bda5021d440de8a978dd65afa0dec595194e2a5c55d815b19565444615952f17be05d40bb81910242048c0de4bdf9fa6153464c4a97952e2de67db8abb02b6329a54bc1771cde083ca4647518f7610a471696df0f7610a43a8843b16f232e4b498bde8ea32aac55e9693152d10ee0ad8fb702ea4c24bc281210ea210ea969d3a125a6416a9e2d14d28594e7637a93b30a8a1d1a548c61115213ed60ad93d5030e089411591d28e13197438484df0d351c2e32e870b1f694dd63de893f102e24d4475815b27aa171c0c3822b092e45a21dac937113e24d4a8d83b522714d061958331219e5e323a8c17502ee) (q (ReplayFast.packedGroup 6 0x4c12384d10f2e1efc095843a89a3502cab6443b926e227c89c8bdc876b004c3cb85eb2672220465542b58d521772151c44122e10a1e67e81c72c6109c6c438aba840305d474141bb8386294c82a40ad8efa42ba009c1bb18ae06ec9ec81bb00260a1c08e82a3040202b414e8843087502b60dd80ad04030a8c0098287023a06ec14a8201108609c4ae18c5918a62cac62e42a3850e0a8c0dd818701590a1e0dd8013050e0ad461487c3127a250440a88c1076a10ee5818c58876b4f4431a889512fa316215ad6e103760ed4143c7bb085206ec3e1893d12160ad4143878b05321bbc831843b24024d041ad8c592b864a4cb098c7e850f004c0dd82b518a61f0c49b89030bbe0a1c4ea42b58f8624dc48187bb0bee4a042d582752702314a0ddc2b5037651e215ac1bb00265a5c9964187853a40a433486eb222243ac0c3970b26450a8e3c6873883771e5c00982b50376047431f87bd127a205415186430a810a8e31f81bb023a0ad415186ef0ea21c5438695071ad64a7c2688fb28e1b2ef43864751860e1e5c31f87bd126a436c49e8815121606ec08e82a30e2a1d4231ed2c72971150615a951083770ad4151879700261eec21487bd127a250440a88c10c7a06ec2a089530cca1ecc0a58f730e1e3de4afe8ecb06ca4344379822320e211dc2c086b3087a0b24927945292a71e5c3de893d102a190e4b8917b255a15c48fe92848a830ad415185412bc609d48a795608a830a8c15a863d0f7610a4009814b1ee661f494698d70f76190c2ef86352ac25c6c2a08151212e2cec2fa909283771eec15a82a30532418c0dd88758e2a093a387d34515ad18f63cb87bd126e227c15a8abb17ba4e0c59042b585461e5c009863f0f7a24f440a870f056a047443a863d12a618fc38782b5023a18f449f48758e2a24fca8383a316490ad638787970c7e1ef44a088c1126e227c15180130f7610a443a863d13a228cca8385df056a303a519c7970f7a24d44548937113e28ca15ad51b227209d409582b52bd128ce6058d752b662b5a4eed1b7259527463cb87bd127a20544b8c93f12a7541c5d380091ad524fe6ba928d1acd18f638787970c7e1ef449e88150026493c8bd843d0de618f49588223250a16043a393d6912b493c8bd92ad087a15c4a6b928490eb1eec214870f0f2e18fc3de8941118224f448582a305321bbc831843b26820d6c38a87972b5235ac9498d748e1f1e5c31f87bd126a436c49b89150546004c387811d053a210c65a93cd1959210e927917b255a15c49428cc92209080614e82008ea31e5c65a8cb113da27c4656961328fe50ac225870b2eaa614238ac6ef0f164802387c63f00261c3c0e885df0f7610a43cb87bd126e227c65a8cb117ba584ca3f8397076e0d6c19b827521f6594c792470f8e1e1e5c31f87bd127a205449b889f002645ec31a8b77196227cc5ee86f3072e0edcc86897d0cba32b2387c7bb08521e5c31f87bd127a242c151829920c610ec6589293195918feb7082a28bef0a6483182010375137eb8990b8837710a41c186ed0376137a151c0130bee0a8c1d1863e8547004c2fb811d0e1e1d4486a8941118224f440a8937122a240c3cb933d0046210c1518797267a43544a088c1127e205c49b89150e8659e49468b9f167e1c545694843a49e45ec21e86f308ee11e4b25830915fa089c54e42a385462fbca8392368ea332ac01195108e1f17dc08e879710861d4486a893d12162054a01952f10ea22544a9870f17de541c9438d6a8e1f435449b8915254224f4183874307061bb4b9096790e0e290c38749538f2e54bc40a890b12a64a1c51c495393a25cd23a8c8430bee04743cb8cab16421ef449b89030ea22206645920519311d4649b890327024f04024893d102a32b42808751196252e4c28861326ad210e2fb811d0026210c43a889512a6356c440928d1ac5254e86a893d102a242c49b89030f1a1e5ca9792051a324a1c68e83830dda5c84383924d1a412256672928d255d220631e955a90eb177c00947518ea224f2421c797195632b432d87bd126e24f44818915102a4f0464c920519161d447858cb08ea30a541c18edb0dda5c8486786f326c20b82386cb5d251a2d522fbc79700261ef449b89351282227c45488c10bee1d443868c05173a2b4489c812b279e210c6b192cb02fa4eba421ca410f5e45ec3f9924f0c6a197c5298e611abd1c363cb87bd126a22a449b8915113e240c2dc93c12702203455680231616089c8d194dd0e192036a8e85c48ea332ac5bb951d17b917de3cb87bd126e227c00985df0bee301489c93cf0e4f5a5caad45f78b7217da386c43d249e303a2fbc7970f7a24dc481938127820c1c49a88a9122a227c03985c580924a8432d8797072e44e413d88fd2f1e126c087880d1016221c40885f704f24a5419e82ec8b570e0c37696530661137e1c186ed2681004e26f801318ad137e0098d47002616ac08e8c610f7a24d426f893d102a436c2e2829d15aa293c6578ba11aca4c8c09593d50446089c5a0813d30b63e948148d6d235243446b885812dee4cb22e2c0130b56137c3dd85ef25a651e226fc5ab023a318400987bd126e240c26f8d5d15aa32bc6a38d6525e209d401193230e1a2d0226fd297002616ac08e8caf0a0231843de893f102e24f440a890b126e240c14a8d5d149a) (ReplayFast.packedGroup 6 0x4440a2813d0282131c20d92c5080a0d2447c824d0ff605e43c68d5707860c840f882170f9e0c8c3788753272a4e943be842f10ea29247298e7b0a6612da6abc41b220905060888801028217ba0bcd8e702210506122814102f1343eb988e789a031914a464b5d9fa614247e34143af3a050a5aad50d08a20fe608f83f892fb155c2a3852e90eb43fc68046a5a27a09041c697d9051a1e341a983a30502622c352875e82cf25f443a41118f1a105c0888167078e0f3c3bf8783009a069ca8b41678222059c5ae85ee82cf2d54088c167082e0b9c14681670222105c68785ee82cf105c088837902ce5d5c8ce8d57058e0b8a6abd64f0bdd059e08881670bdd2b164ea8ac482cf0a6c20b8111272a1dfc1e481490232059c2419190833f3f4c7e3854f1de9059e0888417272a1dfc1e4829b02920464b27802f09f60a74263919f02ce11cc52b819f146b3ae4a189434833f3ae47468a348223105c882819f0f1a04443ff92e28223105c08892b49a1f1feca0f964f1649050e2ce85711f9e033472b4111853a17b41bc82c907160a340a1817b033e51dc400860302f2131c09d81931a1e215c74f8cff100211cc6ab8111262a42e2088d19f0b3a5034323979d0ae214cc58b88ed30da2f7c7468ea11d9e39e47698ed91cfa1a640884e8d8a0a408c7f8922d1e55355e6ab90b909e23b326abc59d2f3a24a42b886b49a1f105c6784d01a6861b8a67fc9d5244532e6c2686dc98ff27fc9b54bc1902643b4c2686732201204e36e86df01361d4a0cfc813033e2f0489e8417185744241e7419f833e204c5e082d930064b025f7c6ad26852f060cf88130bde106c9d2941f04c9220e12a8f3688330c6c21c419f902610645e0819f08321ffc44196c297bf407c7f78f29245a3b225e0c8131782068c89e4bc18ffe094c0bcc41902f2123a5dec50520ad067e1e7819f25812c0e1e383a516052de606f80e71e09010e185804296bb105c4b8d3950efe292402783c6884310649ca81a70efe1082409c9710f76204c2f74aff805e00740a448139026106457f8b5588320b5c95a4813883225c440983c724b60e9408e82e705c60de41634b458f1a215c1d18fd090270a7414a8812965b1bc4735416782ce0e8444a4179879205e40d94b2b807200dc772497d9fba25f2592c2e531161232581d88d09192bfe0d383ce95f70b2cac14a97b20a3b62527d0951d7214248454a4990022cb2521c6f71f3128d67909435201a48b47f5493fa11e24fc9248eb49467096498d97f093a33ae484a85072121260698293432a6125c64b88980930f352c0ad8c5a930320044c08b1c92fb340468749718bda54524accd571689254e4948654927f50842818eb0912b0f1c1e4805921e1220e0cf936c9103031c27e44cb80b6132c017814890eb33fc68548438f4e107c3e3480daaaa1efa3b1d56515f91d460e3915331da3bc4386ce6730e51bee37d861515fd1bee57d861317211be63d886b8825f1bb4097463fa916515c5d84137945e2fc2097c3830582595c1984013802604bc62b40138026178c09b443b84ea0c5209bc12f27b218fcb708013025e18fc614948f0876313c62c8b6b0f2a0d947d98137265110ee3c586ef0e7248044188c5d0f7e24f440a8c4318b216ac21d463f8c7e04bc629463f8026178c31f464386aa1fa231fc12f0026310c62787952a5e12f421dc5eb186904be31f812f002651e40a0843a8c7f04bc60483970f2e4544095801328f210ee123940b26590ed63f9852d0f5a3f04ace864101b50dde1798a808547026404a832e849f1bb404c8095302e0cb2097c12f0bc6004a0ded23b06ee5f5c06d412f825e18fc1518797076a004c12781bd2c5d04be321843b025d190e151812f0f2e004ca01933d04ea256231fc12f1496004a21dc43b00250a8e0978013048e05040f7930903ea0a8c8f6841d036517de14e895883773c540dd80328547004cbe9812f85465584151812f0f2e0ed400985f72c5e093c43a81bd8bd6295cb7d862f0fe61efc49e8815037a28e43d694c70cbe1bcc9cd8b8e8bef0ed48a78275054604bcaf1902914725bec9468be72cf10a8e0978797076a1efc49e881500260a8cb7085f7181617ac5f98be9130e2d822fbc3b5025e0a8cb70878b0dde48046059507181d0a8e009824703a204bc3cb83b50f7e24dc44f817b227204acb7085f70c7e190c3cb87bf126a22a41cb978f1282230449e8815126e222c96a8ecb2bfa0d9486880ef0df61be4151946e8c871e5c3df8937113e44e40958b8f2816546231fcd1d0c22502c6aa45f78f2e1efc49b889f227204ac3c586ef1f4e4804831893f2a0e5aaa2e2c5f7161504be1da80130c8655840bd812f28050bb6174929e825f1e5c3df8937113e44e48a78045126a22a41cb978f122a196ca9792a10c7e4e8c13d88fd0c2a04bc30981dd0b8a168c9588809087e220c46e82ed2c96596494a46438c86301432180130bd61e5c3df8937120601ca321c0130f2e1efc49b889f227204ac0bd81d10c7e004c123940b2ab518fe3cb933d2a5e01243df8937122a4a8432d89351152227c1cb913904f623f4bc7880d0b46169490945f78c2a1d8a0aec44102ba0f722d5c6f7273510ee14e843b0bd657842a0c017005613221dac3b52a21134631794c688773fe414e878320510ed600983b52cb6))) (q (ReplayFast.packedGroup 6 0xa7413a878d0bc20f242638ead303a17343994eada5d606dc3c68f9b07260414756441b879e106cc0e967290871fe43e3472b895a06dc7f5884310ae0e8cb3e92eb25da1cacb2e82bf11323fc435a489981b22264a91472b908612b442b967d0e563ed499b472b895a215cb3e81b707465b0c882829b25da4bac4218feb1ff21cac7f891030d6a0b34bc381d120163c7a395cff9220a0a6c1d184ad25da4bac42b967d2d86210c7f581b70f1a1cac25786a88e575e1c2f7872b0e5a399c8058435211e06fc0429270a11f074478fc43503d23c7a805c5f92ce245f4a654ff9895a0e8c97688431fd617bc1d1843d08660c042568435037e3fac41888572cfa3ed488282752ee613a45408ff90d6a0b3429284b90d0b1ef449b89030d0a556a7fcc857095a0e8c21e8435037e10cc1808a812d8607940f492ed1fd620c43799271010a041c1ad8ff90f8224f440a874915ad3fe6b61978707fd3fd635a96f50e453c7e757900b1f5a5e9478f4ff189d217ba421c7f910853fae256878d10ae0e8c88296c32cfa0a6c09e89fc9f6b071c2d985370c193ddeb9a8d5e9ed3180c7a7c42f03e114ce299857e9dbb0364a724e8da4320d5ca7245f78bee5274a514e5b9ab6358c6c6c6fd1abd30be84e8edd214128d679390a10a9e426a36ac7370ea61b5436580cb14692c768f681ad03e9293e3378c2e8e470d2c1c945f79aea521c6b844ad9d1a17ac39183a30f1a215c746874124ce12bc25696c30bee292c0db85ed034e363435582e5149e5edc1bd965c949f131c0178e5b165a2c743038647149d36362f185ed0f711c8e74685f7149636343fe85ed0e46441413a94031472553ca8a4723a20a06dc39186b505920afc3ae86e52cb9363674685f7098e5b0c79981b71b1a17b472d4d8d90ae1d0401780310bee292c1d181b70f1a069c85c8e6b2f3a191c6c647238e2e1c8cb2e43c999fe0f227a6cebd2142141c84e4f3f9ae61bdc6bb4f059e0a358279dc71700d53cce14d9352868f0b9c1a382e29e27004c7dc8db31996533c63e4f05897a347a746c1b70746441414d8e8d2d9e441414d96c302923b86a8096fa95db2bd457697b115cd3b76281909a9d1b0e8cb618d29941e4b92651cd3d1a4e31345ca8d3f19460d94c034c459a5231142218c9a9cb708a49114d8d963a23b43784d3585ca569cc514cff8452325c61f84431a2133ee22193d897bf004ca8a4b57a4c21772596c0d501860e4a58ec1cf25c9282eb6091ef086906de8c181b689071ebc3979662836f06dc2f58110882f36ac37b8da2878749c435a4321916259e20dbc417036e04441c6859510023a4c8f096ed163906de20b96c32eea0a7414a828d0f1a215c0db806d1416105c2028379049a4b1442b829b14922004088832109063b340f88a810a6610bc32a85cb0c0506debba885707860a6c14a8417149220040888149023206dc16b848d0926084458e843908a63b3454081110a36192c9c786d10d9e15fa0dbc4172eea0a7442b83c3052a2c74088829b0292046421c8301036e2a0441c8a49086a3b3429284eb04ea2c9621e94032c5e28e48d09678960709e4ab886c0946b19cc40991010e7d1a9636884388c0719cc37144f39a6a3632277cd3b0c2a2d5a244c7491abd120e0df81b688b312240f843ff9d7240540c08fb6836f11548c84111836e044420b8a490bc60f3e0278089009a0f3a1e4c9d51a1a340c68891a119f50a4e7e385031f9906de0888417036e0f24962845908b6101447c9759027a0e84bab878d27860a4c76e83232cfa292485480db0ce618cc5969164879306dc0888417258a101440088f90f1a3b740bc81b7082e101496283490222178c47c967d14920f2401785af01b643740b8863309de469a1e4c1b7082e101496283490222178c47c967d149200bc2d780db02e218cc27791650bba3f3c3bd84c72c290e9e7b48fac874b12f45c741b7836e105c1d2880108a212321d2c1b7082e04442f187b707425d5c44a82c907fd06de20b83a5256a20042498255036e215c0888b03051a0a6c24183c91fea0e9a241c111082e0e945818801092609540db92b50f0a0e9e352818c874b0e340dbd7751002105c088885709064ad424982411dc2180c1e487850efe0e9c1d281b71002105c0888e9909e62c92301c48310ae5dd402c8417256a200424982411dc204441468ff5164a1ecc78244838906105cb614483aeea0a7426381110bc6105c42b97750c06120c1bc829d00b20f0c8cf81110bc211cc44a81490232115467f8f13146a2f7c5498e8d1cb63a240ea8e7c8c070164301814902324642789c929149d2c0e42b83c70efe1e141e7880109262c0c8b78f059e0a06da785d79d0c6e1952782c78d05ce01641e1828d1cae1a9c1724efbae2e42e2770d16f2e1205c276ec75722ca18dc3198dba9da717ec7694edba04a141c8114eb5b192060c0c08f3a9d5b173485c4b5d96ba39e274fc7b30cda173435b4d579c9a390c2828efb1dca355c0ea8f3e9d271b943b24e57a92a27f40194e539dc23b747bb4d579e9a14147a74c2b8f3a290a4b8ce931d5a0c247534421a5c658ca0a0d01f1d9206047e341118282105c088842112e1106ec018c2a8223105c0a08111080a0b5caff85ee82f3087c4f741418222050420d8d572ef205e26abc405049a0f3c97d96e682f3) (q (ReplayFast.packedGroup 6 0x14040db80610f96194c0fb84f3146a067c2fc86d505c20afc23881cb130e2a520fbc2290a022a9c2ef84e9079201843e583cf083a63cc01a9881078a06dc3e18935128222a446096792c5e54449ec88b10e061c14958847706ca1d14850866d0bf21b5417082ab057e4a2423881f7152e5cac1ec91d303022582030c3cf083a63cc0298035154e0f041e281b70f1a1f3c20d8435086640dc75e90a1146a3bdc30286cf00c2158c905441b8bf249ac17082bf08e25b3c108865487930f3c1e083c5036e1e3487a86ab05c22cb46804229879e107420f81b704520f2400987371f720e8c26593231f1609d416c8295222a106c5628ed8899706dc11483cf083e0f241d184cb00263ee439b81d1083a0f140a29103141641148138fd724ba3b649f582db01123cc483d85f92f7a429a1e4c4cb079e107c114841d036e0f2416d82d926464fac1e081452212631404480bf018e17e40a2813d0ea6131c77481d10f1a16bc61785ef0b9a3ca481e901f2f7a41d22e6cf050e4e5cd425e8d211886326468c86fd297516be2e684fc8793131c26585af26fa06dc1e7841f04520f2420e878d26460a3414d83bf037619cc75f86030bde194494c96148c0719cc2e6940c8b5f0f3c20f8ee9098e132c09e8145079e0f0420f8229083a1e3430186e907fe16ba301c4cb045204f40a283cf07820f1420e841f036e1e3442b87531d7e3a7c17090cf314610ccbdf80311d1a3b740e383e089970f3c20f8229083a06dc30180130e6e3ee41d184cb1db24fac16d82d905a63cc483d9323208a417c505804d04b24c6c7eb80890d5e17e485344cb836e08a41e7841f0c060e8c20e8013187e3ee439b878d13b642d426593231f1609d414a911508362b16b60817f1fad276e0098fb90e6e141428490bf218e5034b6b92608c070f3c30189db05b24c8a4edc4c715890f264ed83c8958b08a41e7841d083e06dc5628603079e107c114841d036e328c1d1979d1a6a4b9421996c10ca2392468786d10bde49dc80d4ca38f1a0e8c85c92e11d7e17bc33992770bae13e48fe8b319a1e406a58dcebd213614248504603879e10740db83c10c06013404480c31a51180e1e783c1083e08a420e81b70c062b148678b1b1df634d42194875b09e21d258dcaff310213e4565c0d9058d180e1e783c505c2180c02991768c070f3c20f8229078a0b841e0841d036e53643c68603158b2b144ea8cff1a1a325c6888d031662089c8c446038c063bec735810524e6618a301c603018e13e4b6b84fc8c074b84391839301b20d1430184f8879b15b47684229879e107420f822905b20b4c58d83cd2646013404480bf2dea3f6c99885ee879b4fac56581f5079a4df411e824b24e2639258dc3cf04520b640db841f083a0b4c5ef932315970f0475644f399462b2a114c4f3052a4c8c1e7822909e60a5420f8145078210743c688571fb65c74b1245af9cd63afa279c2290b5e2c6c0db8013079e107c1d19323051a3fec01184f2963716bc114813d028a0f3c1e081b7083a107c3c68b1a9d3f0414935930307252c6e00985ef00462c6c27945af9d3e0f3c20f8229083a17bc0a2878d0cda0f043d987870b5e215c75a82bb1f393ba64ea8cea9c931e347354d09998e31e42218daa987f2b146868b31192e344461f8d090dee606a633cee902fe3922560c2bb31252a9e1d188570cda0a546f292a705f60e04c0f927084530f3c20f82292a292a5654a8af51582319c5534229845206dc0098e9f879e107420f878d07464c8c1658e9e9e3f0b84c0986b484530f3c1e081b7002619b420f8229083a1e342658ebf1e3e10f421985ef1cd61ecc2e686cf0d613c7e3c683cf083e10740db8229002619b41e084cb1d7e17bc2e68d3514a13afe85c85cd0bdd3ad61e0841d083e3ab63c68e9f9d3e17ba20bc4171b4d2bde58c861518992b9e5798af728f62b9a57bcaf315ea1bdc57b4d358bf23b742ce4d0f9d6a343c7364d01b0da4b92576d343281a1d6a55cc0510111018675f90a300c24292409caff099d0ffe33a83fe8dab5b2c1c944ad802625621ffc7530daa026440943cf836e1e3425683ff30ca0e8c8828739222a5974ac481bf038e03641e785950bbe34021e7c3a3220a0dec062828d24ea0f3c69a44b79de63bc430443ff895a0e8c9759105096e06dc1ff85e900260a34395cffb266d12de1d1878d095a215cb3e83ff0bd21cac25b87b909524f6c93381b7220a0a34c5196c322060a6c97692eb157210d421981bf06022a0421a81bf1416149404282d701b6155484198fb21265f6c80a928320e12ae62fc8e8d22fa3da225bc5df07fd106e5768ab915ee110c56043ff87464414b6184ad25da282c0db9103053a4bac20d80132cba03141e7894707fe2b6220dc3a32d8612b49768a0b036e440c42b967d1f6a12dc7568feb0ff2106c84785f91dba05e42ce93109d5b12dc25696c3027a441414d88570ea60e8c97681b7053a09d439585e107923ab41e785f921053ab6882829d098e0e8c14698a305ca51b475644b7895a5b0c09e91050536215c3a9967d1f6a1cac1d192ed036e0a74975843d08660c0478f8feb0ff2535420d86d1098e12da440d305281a195225bc7c71f361df41c98881096d3fae1d184ad25da17ba78fc3a3087a10cc18084ad2d8604f4882829b10ae1d4c39592ed036e) (ReplayFast.packedGroup 6 0x1e1a153c2cb2f5908a6c3d8ee48293595490740618746215c0308229054e018411481490f1a0f3c20f81b714ce0f2217fd7a91cd90a16aa681bb30d909ce21c981f30d908a60db814900260f3c20f951483770354182981e82930184067c78d30c901860308229029209ca030c061053a4c8c1d183cf083e06dc0678013037633446dc8c83083a2bd46da87371f7236c4a67865d129a245414295ed06e50a16a6789551182253448a84431b6a2f24361969f05d211dc113843906120c2c5ad81e91e2108a61cf82fe837706dc0678013079e107c030828503760f0496981491f7235dc1d180131ad2129c3cc87d7129a255448a88c12b462f1c5ca95bb0bce0ba42958439038e2eea0a4c061053a616c42b9323027a3e94b0b92d30746033c0db814904510f060db80cf00260f3c20f8d77019e06dc00983cf083e06ec42b8417036e0f3c20f80cf050a06ec1cf80131f72132c25381b70026107c1e044cb802631f47898bc30886503a253c44318b50e7e030829d264604f4c2d83a310ae0f3c20e841f0f1a57a426489fd0bdd06ee0dd80cf036e004c1e7841f1aed06ee253827300c20a1414e93230746033c1e7841d083e06dc8ce839f314613140dd427380c20a7499183a3019e0f3c20e81b720c6052413944a7850a018414e9323074606dc06783cf083a107c17f84a700b60e7e0098a0f086a10e421e82e9073e51d44a68955122a2304add8c8115e614f45ac44a7879e0bfc1d18061053a10748ce98a303770f3c20e8061053a467499183a3019e06dc3c6961721d61e043bd86ef26be283c02681ba87831e64a3a8f9912a22054afe8b8b0b0a2e521cfc01309dd0bfe030829d26460f3c20e97172bd10a160db83cf019e004c20f8cb28453148428a8ff505c1033e8de806180c206dc2538013079e107c7dc841d07820dcc17480cf1b6a36c46d38cd1190636e43cc95d4819f06dc1e7841f083a08a403084a707820dcc174830700263ee428083b305fe36dc6d98a8f1b562a346698c870cba592cb3087a1122e245448288ad121e248c978870b0d361a74c2887490092125c2ac825906d20a1443688c926b62364067839f02b90bfe0db83cf083e107403084a707820dcc17483070746215c0098fb90996133c279841705fe110c57b42ff8f3251ec57382ff231113ce63e8dad0f3a5752267cda31b3a31e432e960522c6127a1b9c29526460e8c0db8b75087203141b9832903d247e2265c013199e332c6638c3113f227ec265894d12a2240c48a881525e256ecc2890610e91132eac99475294e2454225844912466144baa874887830e8c0098fb90782132c6da8db115ea33446418db90f325a7c221822728f62d6c17496a90871132e1e08013099636dc6d98bcb19a60024491990b1a7d132e1d180131f72132c00984cf266e071c87244cf89de133c5ac8b19160a581488e8008899f2e9456c82270c31132e0098cb2895b28e437e962e894f06dc25384cb095a06dc26583cf083e4cda265c3a3038e5abc47144ad80c212b40db95672b861efc4a088c1126a436c9eb948f2ada56a48d483652a322e4a256c3a3036e0a5417d8de506e62dd2253c061079e107c0db96792a2a106eae187bf126a436c51c962f2a2246a49ec43c98026358217fc22716b1018617f81b700c2004c1e7841f10ae0f2420bc681266d0efe338971c85ff0f3c17f83bf05960f140308229083a107c0db8857222a5b0420b88990d6a13a474c8129038612b220bd2a316e90f260db83cf083e01845ef42ff836e0f3c20f80610782008c17f43c18026105c6848da7177e31e46d58cc7281e533a17fc1b7045201841d18149079e10749918273b1025534507808103770b84ad083c90865052615f826916e9018655381b7079e107c11480610292215c991828d0536627416582d90cda06ec8eb84e9037e1adc1e1878f0b2e149425c9337264609d43424149836e0e8c139872d16ea1b3c7248273036e0f3c030932305b21e341d1829b10ae0a3411486cf2e76052417f852510725bec3e7864911d90bfe3c684e90d52049c74c4149a5ca5b3c0a44273879e107403093230f1a19b41d1829b10ae0a3472b8c7f059608a435a84e91d3204a4b7d40159ca600540bf8eec8293183cb7d4061954e0f3c03083c1045206dc0a4808505a647b428d86b510ae440ca659270829308a40308149057609cc15f83cf059e107c0a283c1078a06dc3c6885703ee3ed4881900b086a07a40df8a81020e149493880db0952129c2bf878f0c2e4cdc3e0893521b6559ca4791dd2ad905261e7841f00c205141e083c5045206dc3c682e106b60f240a484cf095214543c786b50de65a0c99b87c1127a20543a493d6829301841e7822907820f140a4852509d207de42b81f700d909ce2749289272e01b20a4c1b705c23c7cc09810509d24e5c139806c80c30f3c03082d30452021404083c1083a0524013882f07865b3c77042738cda0aec13982ff2c7d07de3368ac080c3018402d83cf083a204a030caa710ae0f3c1e083c5045206dc3c680610a4a3c7c73582bf15025bec0e5c1cb0d4a3a52030c2290a320f3c1e083c5036e107c3c680610d560b841ad951503ee5be43e143c98bf249aa030c1b700c207deb3c8cfb2a2101861e7841d04522a9c2ef84e9079263cc029841f09a60f0450583c50cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f20b6c7f508be5c420a2d37f0b1e18bcb7b825513bd04a65c3914d0ec1033e0d796f680c31fd406a80d708c247a202dc17310ae0e8c02d84070f6a0b04aa091472cce045c0b683ce80b70184b1a806102520e8c42b81730f1a016c5b78145019e07dc14a83bf00da4c8a0fbc78d02e60e8c030812900b62dbc42b8145019e59f40fb932330b63f6c036880f05fa493c31a8fc10fe6332421792571fc507de42b967d074605cc74c82a72b810516030812900b642dc030812900b61e341d185ad02e65b043d6917b0c6a0ad2094c1730f5a0e8c42b878d083a292c3a0961b1e665b0c018866f07822d14142405b82e601841d188570f1a04a402d8fdb028a07dc0e383732a5107de3c6817300c21eb41d1812910ae016c7ed8787027a04742db926703ee0a5497596950f5a3f043f992292b3a036c73380a903e20ca421790af0bde191c7a341f78f1a0e8c0b988570fb648040fb829d07821bc20fbc1730f1a480442b87db220a57a40fb86f080b70184094827302e61eb4c408aff0746215c3f986b90c5e17bcace97512a020ed454080331d320214b7b805b02024612139c3a3025209ccc4081730f1a01843d68aff21ea1e1c336828505e60a5433288571f821fccba8840901b617bc5408c3d010a1a9c292412982e601843d683a310ae1e34b61932318fe0a3414a82a70596445409480cf03863a647e5926727b6293a094d32305360a3442b8173168a19bc09443cf832658a20dbc5ad29d5033e0678958830f49ac3f64173830e05cc1e78173030e446a0b9c0cf030e0e8c9759105051a06dc39581b7030e033c0b993368a6750bc39d44b7817e022220fc9d1145d07360f891ed25fa0b720dbc1cd030e06dc1e7c3c9079d07360c381cc87f73c1467543c98f56210a041c7b107e660b480380db0b36020a19dc5770fcd073688d81b6830f0e8c0c3840707f601843c685ad17ce53aa0c3c1cd067605142038061083e033c0c393370c5e03020c3c40700c21e340e69201030e0fec3178a5d253651a4c1686f0830f073419d83c5080e01848d7818707f618bc94d945b28ba43dc35c433b86764c8c0e683c9080e018431781c50f1a48049be841d083e0a3414e829b05aa23b425b86f103823984279d89b0ebd0f260e6840700c2107420f87f326fa0e8c9919695051a0b541e48a17313650fc3af84331cc24f8c79b43c9880e01840e6937d26460a6c8eb81c31d321e34900829d0de2033c20f841d0bde0f2416c8c7f1a1e214a273cf39282d0f261d1969526fa092c1e484691cf62a0439784e70c7214ca1e4c3a30f1a48043f9864b079113be5408654899f0b1cc458642899710cc1408654894f1dec8da4129a64604a474c40b3aa422e1c46780b3016a0b84062801b058d113e0ad8ef4884308443f543fb883e033c99b43a18dba1b7c3398538873f39bc3f541cd883e06dea8a80cf819e06dc6bc80130dd201843c692008397398c7a48e8102fe3e3a067c0cf053a599c067829d036e06ee8d7801282773d5c7aa411d8952255a067c1cb0276033c08e87170dca4e5c40c83cf0f6a0b04baf40cf839a0e7c0e580cf02760fec3db93ed08c60e84882828d037660c442b878d2b121ff414086550c66401c21043fb819e0e7c0e581cd0f6e5b0c88283a1222a046442b829b051a00cc3c693dd24ee0a120e6c0cf073e072c882828d053609d409d9831039905261c78148839b35fc1fc955b1afe1ef449b8935122a436c1fc8d5b1ac629040e68d5c87f31ef449b8903267a4bc46b243cb87f210d21e3c71b0db9033e067813a873f04ec0db878d00c2004c38c87f10dca39ac3ad417390ae3ed4b3e413b873e0e840e5813b1fca0f1c1e587b5058255041fd821b02e6215c0b643cb873e0e840e5813b078e0a3413a98e9028a04f47f281b70f1a215ca25844f094e008c1e5893d102a357c6558b9d1cb657f2253c7531f6a43e46bf87bd126e556c48192f12ad1113e3d8967b2af2119c531952a8797450c8aa8d9e839b3bc431f413b873e0e840e5813b039a0b0444a9540839b073409d839f0742072c88296c31df209d408c8b25086907360e5839f027662d4abc81cd1df104ee1cf83a103961e341e58857220a5b0c3a0828d0276113c25387b529ea0b04444811d1efe499c78e8003087a1aec37988b13199129e1cf83cb03964414b61813b089e09d42f18d7f28061ef449b890309074bc451c444fa20a215c1d0878d0cad105e37e95fc873f01840db80130f1a0e8c42b81cb089e59f488283c12c360a3414d841700260e7caad444f836e01840e59105051a004c42b829b082e5bea0e5c407036e004c3dd878d30ca01840e58a5d0396018420e83a310ae06dcaad844f26460a9c1cf444faab6072c030841d0746215c0db81f7073f55b4a4793d721aa24f440a839f21aa2504460893511d624f440a87972ad2193caa78049090618445c78ac91a26286450a95d32bfa4344892815b0b4211048d885c7118e136c2274483973634542a690d0873f1fcc3d7863522f6120cace86f329863f8a0fbc857028a04f43a983c507461e343d68729073e07da20bc62f2a0223b20e5c78d00c21fcc20e83a310ae06dcb7d862f0f9e072c11881510bbe3184a8887c1128223041e4843d08d22a044f243c990fa10ca1e0c6730f5a1ca41cfd2670d610dce94d81c70006) (ReplayFast.packedGroup 6 0x1ffc02d81490cde16542f585df2cea3a4c9e2817728061654ae187bd126e240c05286630972027c5cb8683033d027e508809f15622f642278c14814b165428087bd126e24540a583f90cfa3de47728ba11f0e039402080a504f119f6aba8f0f2d363022337d66f0292500cae187bd126e240c02d81490cfa04de09b8a110cdd04de5ff8c2331c204da33ec05b0cfa570c340cf7916d640e4ab0467d80b618fa043c423010e0992337cbc50cde2e32334d5c30f7a24dc44f86430cd119bec708b968c871bec69595750b8918f6b7d966f0c861ffc3dd863d042e59d47a5989a8c7f55d4ab0463d871a51843ff866f0c7a1b9402d863e8cdf190c1c694610ffe1eec229866f0caa18ac2f7466f8b360a047e78785085a183204fca11013d19a65748b53183e4e0c63d4663a78239146d746578cfa12f45994653874a193a321c7ff071a4cfc248463f8f76192c0d089d88c7b19443b0412585f60494a1946358e523ada30ccb4116862cfc17d9348827b00bc09e8ffe8b131ba417d92a7303e49c465c41d78dee075a28bd693172d1316b498ba6895b1bf49cd43c1a70e509a1dac61516210c8625e92ae842b3a3c2829032839b2a044bc409f9622027c5ff41bba17206c43994199ae465b9cb4c926e8293052483181bb02921ed433281992bd20b04bc14199833206ec0a48665235e0b04af495db2e2a0c14abb4199837605243da95e30cca08548d781992bd20b04ac786b72dea145c39182e0833346bc0dd81490f6a578c10a82c12bd2563c252974b2dea1324391931882d71fcc3f3927d0ca905260a481bb235e5b843f9816a82d30ea467b414982d246bc0a481bb00b60664b8c96e1029246bc0dd83a9042a555c02d816903320f0482d802d098a10f42cb419987520c8467e8ffb003662742f5814c82d307349fe8149235e07340dd83a9042a555c1e096e1076a35fc3df893511d6436c49e88d5126e245425c95692ace0664ac981688783071cbb58439308e0bdc20096071de1073610a91af029206ec02d83a906420ea467e901d038e3fec23284632482006caed948104d2475c0a68411048e07321dac1492d2e06ec1d491af0643559c3e1893521b624dc48a95692b264cb20ccc61127ae25cc8658d4082d71ec41d4846727be548c922416999ae34e469796011a4905260dd860f02d235fc10a816b0f7e24d486d893d102a242c49b8915113e0524183805b03325764a88956128f258bc51c96790b124e74973929f30d21c241b48a15088e0984824419982920f0493d416b829246bc698414982d205248d781bb28f228e4b7d87c319ea24dc49e89352cf2245448590db07521c1cc34948b2eda22c415585270c2e10f41da860b0efa324a0b4d1af02d251e4b178a390c7a5bea0b4d1af00b65bec31581a124ed05260a4860f037505262f582150376052425687b702d6275cb7d4149abc2016cc1281bb02921bac3fe96d5087a1044b75805105c62be40d986512f921bcc1904149842a1864af082150c3246bc0dd878b0dd61ff481487830ef6498c00b80510822052417396e902d2401c2c98d230332195230cc5e3095b35fc3de893d102a5444b179679095a57f43b14605848a124a10ac1bb08a208540dd85c3881a4b1210ac05b042a17ac0a585df0c0a46bc0dd878b0c32170c3d8912926ee391c1f98cf50696192c39d86652bd200842908b308b8718148d785c28c330e34302460f99ea5bea302c1bb08a208540dd840d05ce61548e84603849a33c22e6c24d276d170e1ad8589a8f258bcb09967887970ea422892f904d20f2a10ac58906fe0852200c60d2b2a182210ac589235e06ec1d4845125f25434ad08269005a576c335868f081a538c3e58cf1042a094c20045af834e2c722cbd3d72ace52d4ab445898376165c2c486908b2f114420698548b1306ec2068a0714922ae4173457f8482463a2b1c45d0f623b120ddc1bb0ac6523a262c4c509863c520ddc1bb0f2e1ef449b889f235e004c2bf858923e2162a2c7d5191721162602d85892a25162e12681ef1002115ca0381bf232a18e414a91648b1315fc8d7826f002515fe0dd91af0026093440096e10f2e1ef402d856327ae15fc49b889f227204acab381ef082a5a022bfcc090cc61054893456380b646bc0dd8013083a093467e81c72c6207c4c3992fd2386101229ec41517e114e660084db17d110261208882837710240dd851f8dde10763c593c2881306ec20495e10dd640a4b6a9665071a5c3c2e186691322014428f84c8881358bc20484a7083a14048d781bb00b659e49ec94790f22450cb09948328fe1bdc1cb914f207624dc49e893506b610f4224844b122a2054454818b07121d1cbc78f7901e2156c41e830911ca1b142a2858a894f016cab0441dac5e06ec8d7805b0f761024b7d85f12ac259e49ec947914ae1e448a19613290651fc37b8397126e24f449a835b087a11242258915102a22a40c5838928e61d1cbc7858920325572204c1bb080f09bcb7d43cf8c76036a1e0cc6300ae53621dfc24703e90ed68a1893521b65beca3c8c9114710dce3728f3a85fb082442642b581525322153d0b90a4a28ba135c97b04d50a767d28fd0853760340de42958ae215bc3f6428d88d20c048fd42858dda1f8c3f289aa84e70bec2538a6a83ef61c48eb41bd8e621cbc06d41738dda)) (q (ReplayFast.packedGroup 6 0x22c431986f309050f0e33c84c707c20e2c09a88f906f217340df80db038e027c1ad824d0f76108c16d82cf2d8217bc3e18633126e45944818581125246ac1e1973517f6050427943e1826a281c95b840508a6115421e813511f2093440087bb083622c44a485ef0de6185c99a91650906031c07c905103e246fca6d842f07c21e043bd866d16ad120e8b2845308aa23e476685cd1f9e15b421796c1280a1b8a04fc135013e0e34140c457256d027e09a809f070e4adc533845508a61de41409858880f008c09a409f826a008c37287ff026a0e3404f92cf0eca1bcc38e8407087a22c420dc4c5181d101e1c687ff2b5a58ec248409f826a0e342bf95c3013e4adc4b18406813f19e404f44078dca4b343ba92b70dba483c21785cc83af09d40eb43b585f62dd21b9c303118904d602d8134869b00bc0e7413580d609d4b43956080d701ac20340a58fe60292097c71922f502961f987b1037a1f9c9ef8639273d01ae02d806b014a183cb3c40a5814a04d403580870f22450c49b8935122a436cab0951128f25a4cb43876304f60ea4ac98a39142a04bcb1786f72906584c973987904f2082c2b09526825f1ce49408e2d082204ba052c06b2ac25a4c3b183a929b2318c96492a51bca029400c8217039e642431685352779075e95295491bc9062e21e835b28dd04d602d806b026a18543088cf5167504d630a95612cf25a4c8a18763126e24f44818915102a04d4a3c865b278248140eb8b29250258ba09ad143127a205435e93f71bca58bc30c835b2b0d04a65ee969316ed01ae03580870316129cb4981290d26004cb17876327b254443cb87bf126a250486d88a91182286409a87012cf1062e094805b010e18543088693002658bc9ec95112ac22cec4c787970f7e24d44a090db1152230409a96790e52134209ad14f072e52ec96595a90886477488c870304122fdc9924129810e04d409480131666184c02d8d2114362fcc68a87f32d262f9c3208b8f321248a46f2413580b6021c09a86152c5e4f6458595111472262c4c795d10bbe0e5cb43827b0506193c8aa8659167212ec2a68937127a24d4993892d102a22a41b083690b4a1d1c0ae86ff22e504d60a489d5097a193c51c4129810e1f4420d40b381da20fa035c08700264fdc03580b3010e004c02d81290a2e284c09a412980262ffc50985c48167016c0c5956080d7021c00993f70dca1ff402d80b300d60dcc33697b70e2e48ccad5863f10320b3c1da903504fe0d32035c0b3010e004c9fb86e500b604a40358719076a5a4c1a64129810e004c0a481291426171409ad6930df504a6ae1809e8167021c00993f70dca1ff40a480b306e619b4bdb87172b5618fc09482cf1e4a154c263908a8167450c49b879100b602cc2f584828167450c49b8903016655d409a8b84816702cc587463f8dca3cf22bfc6e5261913ce57594371549090e1218ac2880f0524a01434d8c2a2c1a11ac6fd2d71069e3d8912a831755d43b1409f813e4afa09ad143126e240caba861531c22c02059c61531c22c22043c1492806021c0a280b302690516206880108a24a7209ac0872eae5582070c4570c69021e0a480872b62129ca0180b3ad261d8a043c0b30292021c070940300b61eecab0968704f60a0c9ec94790f2e0e5c32d87bf20725beca978937127a24d42f88915125a205445492a1021e126cbc7880910162374408834d0b721bdcb3c81450bdd03860a49403094e5a4c02d93d90f2e40e47bc837f1bc9021e043962e8167101c05995b100b6021cae187bd126e227c09a80e10292500cb17864f2cf257ac2a68ac8826b0524a01808700b658bcb3c956114724f64af5864f1fc2153459940e1b0fa2abc89c8ab6816713cc0a4805b0f8624dc05985eb0296177c6308f7309064f3a059c18b09e611cc3dd903501663c94020857f04a6178c80a80e103f607e47db93091fd90386792901501c205ec11a88691042210491f8eb90336069c7db8f730216402409a457fad5a17ba0c5c18b04a613cc04385eb2b861ef449b89030292500c4ea84c7206a02cc80a908b1e4a077c33d865689e713cc2bf808702921f0c49e88152df618bc379863f0b021d1cb17463fa6fe2004b7b867d04aa12040de90af0de252222bfc57f0c7e18bcb7d468187160de4bad80da8c7f200422b87ec8aff108c02d81492b861ef449b8483280513ce211818a8907240c241868104fe5582230c8012b5a15fc2484087810e5bea22fcc052272314a043c08708134dccc2c859b0b2619447669752810f021cc71966f0317016c0a4967928061e4431f8680810f0e343dd808726fe1024129818b2dee117c230932e88134dfc31784f308125bdc2ca815089e70e348bd84f2864319e419046718fe65c1a331c6710cc519f640096748cdf1e8c7a04669812e4d521bac47f23290c9e032916a817f02fc1ba4239802e08e2192c32706490eae07783aa8cc70ebcb8e46438762513231ec7b1192905e63e58178889f23e44fa43f99de623b209bc0c720b1029607b8faa813f240c09b4087ab861ef449b889f0c7a1bcc1c687ff00b6052404f83f90b2a021c0598e930cd202942278aa916e62c1c9c18b66889f24545088f0f17fe307460482e921d102961c687ff0b2a3a4c02d80a487f3016c69595c30f7a24dc4818643026d027e31e86f3071a) (q (ReplayFast.packedGroup 6 0x18a472a41b98bf606e203cc079239e204a0eac1d509b1063e2be80da809b045c026818f142d292e1cb95f5227128d608b96d89437016c0a54a1780b6053250ac06303fe156c8ac88212389283e6f087ce941709d48d749fd8f42110c37e958a93f7103471649f98e6e426220cc1c705f6106217bc1c7075251c421c8cfd2ed60bdc14e82a52c0e611a4fac6b30d6e15ec9f4457f8dd20cc490180ab0afd27961b2955893bf5164bb649db8f4e1ecc2f749d995862ca40988be893af167c306968c93a339fc8a5991691c340bc47044198fbe516a09ec2a10746070cb668419027926ae0e480db039e5c0a348c78b0d21219e20692ee90530ed4952835724a5208e3cd86f72afd172e3d08799190d15d601b803f1cd9159e02d8c0889b312642a5931f1052028a232c335061e0234034855922b6161426c429385263f4a22cc3d102b606460bd850103221cb420584fb281a00bc0ba8b5c832305ec7e6921503225e4c8118f8103063b3a156c05b17d1091632b8a2e84731fcc9ef421d8f26577c8aa413b98ce119409d407d8ace1a6403e82ad0022001cbf784e281730dfc2d7821d084602e411c89d08173108c05c8239a58a23e46f3421da6d2087205cc0b9047103ce07985ca8473108c8488579258a087c9b48f96817308e405c857508460e2c1bc838d093a091475c82d105ae40d482591332131091612284591c9602542e54459904615f41228867091e62cc3e5923324e248d410c845930e64d3a411d2f3244a219a10ec24508460dfc1c583790af208747cb42398aea108c84940b982f6108c12289ab00fe208c435847303a202e412284232029087610f8219043a123c11c917d08b126ae07380eb202115d6122842306fe0e2c04d85751f2e087c10c848f24a2116204fcc83013e31da4c3c8d10afa19523dbc3a908a224bc02d840d130e4b1427285630f6e49dc68349919a7634f4a538d3e930f200497c86d1081a38b43e7406f821601ba4bdcfe70cca1b9c96d4979843e39fa4b0c7f5049a56da4aec6e70f9d25663ce83db2b8e45024abc6650f4e2bea49dc8e3229d241614c814891f758340d6826491e3284447d48ed8e96151436048e384ea052246ec79d23960f6a46acbcd04fe2da2467cfc107e6476c06d44b7802e12da1f1c3e30851231e3df91430f26341244cc2a5052200ca44ad5012909222676d8e8891072cac03b487d866a510242bc1f503e20464bca467d898a004a2c8c5910cf9214ec38884d84ce016c1544843a5921e0c92c484184fe016c5eb483fad6e5cfa417cfd127c1204e2ab85431275203e42288c90b821594c108e548bcb5b042f29308901334dc6248443193d1ffe108821329bd1fc6b9f86448fc71d547c947afa7b653f23d5ca9f153614ac551446f945e11bc1908cdc8eb70d244ca47419ea23a1c0bf8f9483a7390c0e985071c991cb627e84fb018e6102395cf231ca21414790472780c601a4759471d958e2bbc26d8ae085bb016416e471ba60a4d0c3f34215842a40c2385c5712a61180e2b8873e8ac710345aa8801081a158c301814a8ac7114420692c50582158c3858d7f0f7a24f440a871b06b60e347b9870f0d9e1d2238dc801081a1232385c40d258a507cc658f728e1324a435d46ff805a1b7e00c82a88dab14d430346cf8e1e635c37e987c8a6714cca9841d383a63f7c0e98eff1e851aae2b89898810711b404146a9a60a5e4427d84af0c0d1a9e47894a68d4b1fe4a4846918dce4f0a342c6fd223d1a0e37e8da48cff5b2c5e0467d8dca1c6c3ad46738cb61bdcbb344659dca3d5c1878f60878f0ea41c186ed23264a9496482fb0152119433983c6897f0ea495286052592118c3398589070212fa339c67303861d4c86c80ab29b10f2ea9287b7079514fe9ed853e88b7116c9f2467b8c5a5424c764657898e42e230cc3a92549183e1908d208c0b0ea423392a480b3016415445c5a4e21aca2cbc7911975162ea4c8c088aff0be425d4553897a326228bc09931b1142e1548267242113ce0e18438898b016c04f44bb838a0fe2241c4f7244215e48b2433b9e320cea20dc37f033f108c30241998a924a5204fc199013e0dfc1408134813f066404f87c3126e284449a813516d6284422b96ad04de008c31a8b9b173e46ccaa5409f833204d404f837f0501027e5f98135049a027c0cc8c0b179e501cad296ad06b60e2c2118c01235617342c58aad02b616040e196c103d25b640cf43c384ea10f44ae867e8007071c961987300050dce1b98f14839b0ec4b184199878604d40cc837f256e56c4126809f08a6073420d43c3813e04d40cc837f256e10f4ad8824d08a60f0c30b89490837106c1439566883723e437495b505f61de43ba959b0b110f0e09a819906fe4adcad88453013e19e44ea824d080a101c21e87bb22ca16041e185ef050e5b242cb87c307c224f426988d5102a142cb9a84bd0e8e348437b8d1a880f46fc73b81ee87c31ecc2ee878129ed0f0e37495b505f6464c3ba97f90dc1066620383c3026a177c2f588f90836073496292b705b60e2c1bc85cd038e070c0df8a8106ea45942bc85252db206620e6c8f9087a115422981cd12910f0e1f0838b026a23e41bc85cd037e036c0e1809f0cf2275426383c3258a10bc24185e30b5e198409f814322ca15e449f4483887a04d43dd841b0bde) (ReplayFast.packedGroup 6 0x6dc3878f792c8a343c1388aaa836f131c19d416b8dce53520a8c7f30c82091402196f726fe2b9c9bf824500865bdc46881510bd6178c354814f02b218bc3f987d10be209440b5877d0f621f8430397892ff24c240db8a2f038206c40bd92f5098e03745288b17041608847c0907720463cac76781db045908862b2862711ee20844418e6d09b239e20dbc5eb0442031439d86cd25b505ae128816b0a5a4dfc12280432dee23440ac862f14d608fc06d80f92a02464c0db878b0f0e16cca42806b2a2906de13780430c5e1fcc3f5843d2dee16040db8355826a500a19dce6d1ef628147c090bb1f090cce2088e2c84a3010cb7b81590ef61b4c11f42218fe64bd20e0c7f3036603fc97a415199ea09bc02d8245029e010cb7b937f0c5e10a411083552f020b1c00d802d02a22a0428e90011ee6061c0e081ee8443016c1378429048a010cb7b8159029e18bc12880d502a2165428e85df0e762a3c9238221042e3dcc0f78186844308840e0829b830e3dca128c24500865bdc9bf88d100b609bc21480432dee18bcb688150848b18bc3f987ed08d218bc3f987ed0df21ae43be97892a6209149bf80432dee085c5408150848b010c0a7940b0c5e54c40a780430bd605ec3f987ed0df209bc35c877d2f1210bc10b917b2612181cbc8877f2dee17c423484cb1f9e5224bfc80dd01fe09143738bde848b1f4451784c7162e63f412288f71042211c44196091d1239e41c28e6c848b189c31284d70ad242fa0acc62f0ad615c4514414f829e0564398816b00865bdcc30937f0fe633d432088d1143606a47cd41598c5e09bc0a78a0d0da614b402196f730c21fcca9886f90d721fb402d877d2f1210bc0ac84691d3e3e6c0d48428847f29ac39d86b8829f05ac02196f7029e1ae42b8823f1479053eb7b862f0efa181c02d814f29f908fe021862f0fe61fac53586b9042e19a439d416ba53605aa108cdc3034738dc2828e3482d7071c3f980432dee1ae42b88a6b0c5e040c43c816a8207284c51e4043a6fe18bc3f980430206092c0f297890c161df4535833b1519040e021805b0346052a067c5ed143502b6a428148808733d49bf862f008602b406794930bc217a4c5294df1302194446f8a2f01f6195a067c0ad019e040c108805b04de02b49bf872506ae3cdc67c8e7101f65a82067c05b142618bc06786b88207016c0568a130c5e42bc067c77d262d02b602180cf015a18bca6f826f0fe61fb4857877d2f1208349bf81bd0026181c815924f2612149c379805b020628bc11f97db035e10a211fcd6918ae320c6328005121a2c0a081c62f215e1df41379789041a17ac0e38256815b033c927862f215e1df4bc493090fe61fb430390f72f22537c02d8043015a09bc06e82510496040c07d80f50852107c28081871dca3dbc7b18f651cca3cd47b88f6d011a156c19982090b8220ca0c3d8cb026a4f3a067c043015a033c0628251020603ec0c385e10bd22604122418784de016cb5040cf8422010c137937f0c5e033c0c388de819f08440218469019d06de6598d732c8a2e92067d17b0c5e1ae43be86072f225e24137937f01b63f3c067823e815b09bc9bf862f020202b41088e71069206dc8bd86b90efa4a6c30382572f223f3c06741b7842209bc9bf862f030f404c2bb857b28ba095c067c5eb035a0912056c1010c5e1fcc85787ed0efa0d2c30385770159010e137862f0fe65b840218101283a1c8c0c34043adc21e2c137862f0fe6010c93b860b0c0e19443be87850b661fac53586b909fe10bc0e3922b0f9e004c39d91fd0bda17ac0d781ad0536576c34398a305c5010e31787f3036e1ae43f6877d2f12010c0d684691eb6033c7cd429b927e488a021c26f0c5e1fcc0db87ed04221ae43be9789047e0764328804283b3079c0ec423f838e47f2021c26f0c5e06dca98805b08521fcc3f686b90efa5e242179747002645ec9849791038e47f4c658ab732263dbc7b18f651e6a3dc47b680431ed506deb70937f0aee43dc5808e670e76199c29b86cd047e02b407d80f5036e17a496d41b7836e05249bf862f112906de3c586670a5a06dc31793852a02016c1378a8f26fe521456c813b17022dc45b28baf14c22c12056d37f0c5e430446f80ad2f1108fe128823f05352c0631783572dc243dc3f99432948b06f4522484190822dc257fc27500d512eeb9e84ba95f3453c5564af78f6e131257acecd2726004a1f2c3e502e927664ec987d09b62b32579caad15762b6c89d8ab288b3136c22c4aefad8a1a2a575c01f200d2b9e2cd8f3695c318e431d8dba8f3f1e643cf8d84958f052499b4a3588aa12420c9c19314692b163e78779086521064208c789583082c22646818c761a021cfd785073d2ae69389740956f632cb104ab18c723df2557c131179d293e0f8987301f2293a554c21f2d750a969f588568523199c92c8291054a603c29b8032954f1edc604405380a604640f48146901b1994344929131711a763c9880d0d392a8e0148099002e026c15486e90dc12a6e018801d05510bbe07482ef0076463254bd72d1d752a563d393b528761f1cc5c805d23912a3eb608e6f2c4e1822546ce6714d718bc35c8357215d172e3c985ca94c703141a591de94bb175cac044d58ada1354527d8530161285e39c91ec90271d54bce46298fee4e6226cc10b0b82)))) (q (q (ReplayFast.packedGroup 6 0x1bccbee8a468e9f238ca8d4731848a241420e46c5848a131448a809301221b14add8389148e1bcc3a7851f1509107612284c5126e24540498091083a1b14add8389148e1bcc398874f15091cc6122814904ea24541c486f3012256ec52380930d8a1cc44dd874f8fea1eb49ae4731911610ee04680910629107612284c5087626cc9f7841c88771cc402d843a8e630914262893711160234048831504ea1cc43a7888b0122023418a8275048a131444f806b0292279c89c81c7025609340f7474f848a05245374731848a18440a48a228877091426289371116023404889cd08761c5e0a48244828b091449b891513e21c5c95081452d26016c553414593e224dc38b8915254205141228af713691c5e49b87310e9e24dc398878b0e2e4fbc9e14717926e222c122808d01221c5a3a7c915048a024494f83893182291a398c9150f6e29f439283892f9e2a12392c24501260244a2891428e2f238c18a46b98f86091612287170e4a1ae238bc7170e6226a238bca590e2e17b44b747178e821ae452c808f011a024411381310e2e52840f18861225a4e0c3a795352dc2279a3a7c6a513d11ae635c898e8e631cc435c898f0c261854510474d9dba0e82398c0210e621d3430a8a2a8e9b1cc435c8021133d1d0602d89c48e631cc437494d514b11cc635c87310e821d3452c86b901260244362891b1222218c4a896050e9e185435289828e9f296435c808f011a26242f6896900b6089c4e2813103c51d364cb861514491d0652c87890e821ce4513474194b21ae496e861513311cc635c8245130a1c9630a89ea8d731ae452c4717811a024438b46d38dde4ed233fd2c905f60ec421b846b14890be605480ab083206fc0e182fb1bca2ae417c82f70cfd1ae636986b88e470084adf46d38bd21b4a35cc05b0d711be63088a368d7353542f686b90c961be238bc3132cda3b2a37cd4d51432184451b81c728ba516c4bf8f008d7327144d48a190c2228dc0e386b92c6228fc3738cfc848b29642f4824513521b4eb638fa31402293451f8a19254212f4a704245848a263c30a8a18848b17a408885e1146227140498091049a28643088a370042297c3cd86b9147e1a44b708a4d14aa0914a3e46b9811a0244b0e94a08d5356d43bc92a48d4f016c5ee429b874620a2132c17b0536292496093f3071a4e948a285e904ca1dfc0c6930f0036628a14dc17b2dda5b840a5829a8c83005cc6a40998132026c06580cd26cd139e2738740869b23141a6843685f300c4374867505f21902335c0331d2e5f42334d0b3218a142476b4663a5161ad2320c6dd31ba1b82317c45d081a24c20c7c213031d0486b1381210f0d0f061e0951c8c4f2acc5578b128c4b3d3c1944171ad8247ac0b893e703d9172627d84fd00622b2a2b5ce7121bd14b63d890ae89ff0b543af44dd80b6302a26ccc3d119d135e72c920088431fcc31d84210ce10d2e1a5875a89a31fdc37694f88997016c603448b872e45b489c41d983b2079c8fe442980b610a2234d2dd15390886332822084df450c37b9613127a22c475483370c2a20541378746883f4f3c28084bd04862ccc0988bf28803168430d86a7229108c638b823087ff1e5caf241d9841a076209ec02702790396072932087971edc1e540bf900202fa1f2c02109b9048609083e4876b1e4c3cf428b8516198a19dc7fd1dbd0a1631d8284853b1e2c14e42f78cda0ffa0aec7a302b902fe06180be85230ea414894ec82cf30d467186a506760bdc0b34385925e5af4aa642f787521e2c52b892f070a336c1da861119e6071c200877d05ed0ed666d83a92bb63fec8f243858752295c0a48905051e0e120b3cce3186a0cec1d481670d1a5f341478a57070b3fec4b9416786761a941d4866b2dc2059c0a493fd19b618446798ffb1911098601d85c910f9059e332833b0e6e059c352829904c2426416a907a84c31cdc0b38ce92132103416c82cb070a231c85a8ed920be24dc01e9745066a227c40e826130950e1664b836517150cee3528ceb02920a6414f828f029209d4c0686670f160ea487c96e119d2337c3ca87b7170a0644645426f81e2156c470425185f61de4a0c83b4848b10f421292c4847f19749bd41c18f421bf40e042318f4e1fdcc1186e528c908b63d386e724862032110c7a7094a1a320e0c4432d4506de88d89f883231efc49b893d111620540acd0cd091657f20a8c7f52b2212441098c8e829f136c0c841038f16442a067cf870a123dea021c3971e1244e2010c74d004218bc3f98043046209bc67a8bde80433a2c0218fc126fe17843d687890bd20084546852d3106134439a810301b603ec734862f0fe661dc8098223029e17b411880cf323a446c02d8be7147a1adc21782cb065205447bc82ff153100860218fc10c5e1fcc1188a3d038e010c2f6911b02061e249bf85e10f5a134439a96f717ce00847e0862f0fe608c451e80db01f203fc0a785e930ee14b43c3842f1436572c16583290ec6054609d91e2829f040408296f68207010c2f4862f0fe63bf43ff979d289d010e9bf862f00865bdc0ac824502a21e94a6f942f029e1d3c3aa859b1f7e085c081414f82a2010c2f4862f04de5bdc2c0814f26fe17840ac853304a2537cbce8245285e036c07f816b01ba17b43c487a5004210f44c087f329aa41440aa86cd00b6) (q (ReplayFast.packedGroup 6 0xf921c8c05b2a261f4404383910b1e0cec070911b27fe54d42fe827f0bc215722fec33b0fa203849c895350bfa2edcb238b6c8bfb1f441c880e12a6a19642968c508723163c02d8c190fa203841c8858f2a6a31aa2c7c7d10b1e03821c8c7d101c20e5c1c8858f9dfa1c7c323875e87231f4407093910676021c6c88bb504fe0e4496c455d953e2db422c8ba88a5b09fca994441842e0864a6f43e58f4a3bf438f934686771f4407084d10c8e1f4407083e50f121bb477e953124fe0cea1a1c7d106850e4625e8d2c86eb1e948a28efd0e3e191cb44934685bf23ac45487a302b6582c33740e1a7ae35641ba80e1010e0b7c1c884bd1a290b7e0458d5900b6300c2f68acf0bc2350407080870fde240448489032ca222a445b88a712460da41b084411aa651cc0028e8b18a20e5ca8d87a302b6057413d82de88831e240aa43919c8a4f046a887011aa503866ac805b180603845cd4375aada0d0e9e58d5881c30d9450888f11176647a043cd5901c2021c1a18d990bd233a21a1cd5901c2021cb708a2f0bd24cda081d6fd280d021e1a181032dc228bc2ca808711f245941c88440810f021c13a837488832b84a304375adc2016c22b95ad13861314634914f182d0d0e1a18102869b115c4b04343868613146c5814904ea31bc02d914f18350d0e53c89c284e75b84aad4103820609ccb7093d684e7556c02d8c032d26163a11ccc1b17725a4c6c5410382061c5411c801304e64f5a11cc7f308ce1814abb93df05d21bcc3e18937122a4a046c5964b1b29040e5018ce881c303840d389051ab214b407081a7020628bc3f987430bd6177c11c82bd8fe61ec4233860529f605a49ef863905790c4e32596308473004c2148e2d02a9040e08197c5098a353a0d3c52d266d038629680e1266d048e44790cc81c3356407085cf0b1e5a4c0d382390de6048c0a88cbc8247052413a8123069a004a091c7b10752119c1fe95770f1626941a887872546048c80142398626119c11c4313ad26004c35e8375197a31a413bc08b0f2e0d94b498a6d229e51bc81d87bf26524c9c13b8343088204ac49b89410aba222c4608ecb044603bc41d888705e20c4c04e81db03ea2d2a1bac013029209d41a6d14f185a2d240c841a7991a0d9451781510de6069c3df946f087a08e43f980130cbe1b9ca4441a78f2e1e4c61b958f19dd05461b28b49265103862e7852d1ab2038499b84572b5a270c3fa814904ea0a3c14f95b72dfa09341a682e9034e0c148a7816d02a24a7c63541a78f161fd44ae415198da29d44e140e19ab2353c0d384c518e20e5c5dd827f14f61fd4a8e941b114635a448887ad01c2365c22b92392b2e567c3f4857d04321bcc1ba964b02a20ba404641a7881a069a2e7c05b2a2514fe38080128a5b17a467044a98b9e589a185c30b061a0c3c710430b9c020c2c701443b9e2e3e34186902c883b1f24248920687df58c40a542c5833a14642eb82c5005e0fbc1e2c7890bdd083e1078f908713448c1e29216858b146452e4121a40e0482148c76f2cfd091618e884c828b1fb446886548127498407f9840812311540df8a3503de07c49a88436811f56b44d5408d839e00641a6408b848a52ac046808b011e091404886052286297a048c08b048a1f04122879713c10236445805b011a016c04782751352271413f91af147d023621d808b113e091486989a081172864046889f1116023c122808b147e052413a843b1352016c4e2951b05222782046c93521b6222c0a28245011a0244162813513c2024ca6787d10de60e244d494090e810e26047814508e61ba417d938908321d32162c9411182023c0a284730116023404883a90df218544c784191f6a071c7ea89a9087204aca50830300da2712049ca5f00421be2047ca4d011e091416292a0811f024c53e808f2dc22a22047c245012629f40a48145011e2a2c8a18937111602340488313053226d2049c24501260b16a5689168127023c122814508e6004c20e8a4701261c941c498c11509024e20e8a470a5a28fc122814508e6004c3da8093011a02443c586652bc60b141d484a90a7e41b4796831b254512a6375866515de511caf1878b048a051423980130f6a022c049809107524c2c2548fd11ffa3b9c133906c8a5b09140a2847300261074523808b012602445418a27029209d4363876d0c2229dc1d4930b1ffa52c44e7441d81260244296408f883a1e2c0478a470d7224dc48a888b048a051404680910bfa0c4c94f93ef240117f6b70809301222a24296c65d0d8d10760478a470d7224dc48a8245028a11cc0098093012229f494f865d08ce2a0c9fd86c8811f1ae449b8245028a11cc009808f14fa119c20e408f848a051423980130d5255e4122814508e6004c1d4930b0b3e23d404780930a5a185c30085fd083a29ca296c245028a11cc29680128d5309140a2847308ce004a20ec91507121bcc75b4145848a1f0c4f88937122a051420e86a9048a4fcc2628a3e8d5309145418af72e71107602d8937122a227c20e9439048a273c3a789e8883b1edc9f989cf15121c5c13a8093012253a41db4145926e27c41228145098a107436286a902061fd418393ef14fa115c17d8ac48d5324dc20e86c5048a131449a90db0e62279c53e8a850f2e0bec3ad843d0d511d6e3eb94750eb51e7e57f951a8eb7) (ReplayFast.packedGroup 6 0x178455d8ca72706053c2008b21036e21e465443f99932048465683e7191604a465883ad196a12b4492890f18521e8437e835f19661a842f08ca686bf0f9c6458121195a30a43d087bf126e240c64c98e107f232aa090c3e71916048465984491956154c1af8b770ed21a9a1afc1291962112465583e7191604846598c290f2e32642c2932706b6154c99d8275026a0d7c65a80130896185c2bf956c88931a9c0908cb3127630a21afc121196630a43cb87bf126a22a4009805b17ba18d421e95cd05565eb2090c449024232d43fc87a70bda0d7c3e34121825232c41f38c8b089232ac0908caf0cb61bdc24cd767193104862f08ca7185217b455d815b0f4e1fe43e383e7089219b409096c700b62f746558b7704fe3e8454d8afa889312643fc85e1089112660948cb120c62ddc614805b17ba0e5c3498caf075a32d43ce86f70bc2329c2f68abb02b612643ea96a7129a253c3b585a30b4a227c48a88ad093e546c1ef827d1439126609483ad196a0f9c2f08ca70ff2185c30d8ca92a224b0c0e389ef08b31e149724449845a4e621f3c3e70bd232ca1f3c3e718520fe60a4827500b6453c5ee43e780b632ac2f48cb30cfa0f9c65a83f9195a2f74b498b770892112e2258ea8889332ac2f48cb30cfa04a4658969316ee0f9c65a83f9195a30a43cb87bf127a2054224874708971bccba044498bd232cc655812919625a4c61483970cfa0f9c65a83f9195a19b43cb87bf126a22a464c89ed0ab6161c2f58abb089222c489b86f32bce329a224c44908961f4c1c7932a87f304a46588c290f2e1efc49a90db127a20544f69585294e51d4ac3855b01e2082c224805b071e55445ee43e78bd232cc6558c290f2e1efc49a805b0042177c5ee92d7072e5a4c4738b770cb214fc656412982524a0464583f919665b8465583e7195a154c32743f98f121ce4094d6e119562ddc02d8bdd04fe04a465983e7195a54d4614951d1146241c97843f18bd2322a094c05b025232aa1f3c05b07ce32ccb708cab17ba0fc43e1893714224a045bb43f187ce32ccb708cab19162f744f983f116ee55d43ed8cb487e30f9c65996e119561ff44f986ed0706206431f8cb5195e154cbd943e7846217a402d8caf2a6a30a45ee839719161e24b708cab0aa64b6413f873916ed0eb6010956c873f0b4c110439b8b7211621afcabb0f4a1fbc2f08ca7082630a41cf815b0bd2322c65584c70aa63f1a1a1d04f177a3a8219dc2c124aa047cbef429d853a0ea43c587b505825bbc93393f8862b1d8c7ea9668853b0a743da9247058214549fc429d853a1f0c49b889f029209d41db839907361db41de833b0a0219e43da89150686563c16082d90de64fe428a8519062a42b486186c10a9a346a18ac3151daa3a84764854500ce011c1af431580c600e41d6831521610eb62a4835f8932130218ac5452fd90c463c883650322584c604429dadc20a74188805b062a302c21e835f181251fc607435f8cca1e2c3da86e7248e2bbc25283f124c50c5614e831100b610f433287b506760f9c35986f31162303a188c05b2a264074ab0429d80b60084a894267807e05220fbc8b50b1d00fe13a840f124a22340ac803f075a099c3d88667301a1e2c14f81f7290a3a74aa341f78f6e1ec4c06802f07520a74ab6403f84ea103c446892502b2199cc06878b060e0a3c14f87b7007e0ba4188831506be1d142a881f7290a0ea465290a91d52326c30b861b07f232720fbc7b704ea4a3c2cb87bf126e227c1de812b03c207da1afc7b7301a09d420789250e8e1bccac78fe706be1a24a42435f813a103c492928f0b2e1efc49b889f077a04ac0f0835f2b0a539c593435fa9ce2c8a0fbc7b70aa22c7c0e181f685e3417c1659098807f09d4207888d124a05643db980d07a25d1c91586f30e921d1c1af83670d12521494785970f7e24dc44f83b7077a0e6417883150aa2078401f80a3105a21dc15990690596411a178c275081e223449281590f6e48acba386f30d121d241af830705e25442344c6e729790bc63db829f301a1af413a840f129e0f44a42928f0b2e1efc49b889f076e0ef41cc812b05e2221445986892c822b047544689b13a559a1d6d74724561ec42bb86670dce60343c5828f053e1a247e483ad105d103e896933284df008499b408d839e103c046408b811609ba405c08b220d130604584c0900f022c89047ed8116547a3f0c08b22e11dbe0458ca08eb7022c42d474f811632123a6c08b205d1d06045955c8757022c1d5432781160c9a398c08b22e51c9604591d28e3f022cb2f4717811657e237cc08b28511bae045935a8d93022c9a546c7811620da362c08b10151ae604588068d53022c41e40bd811602f2337c08b1069180604588d88bfb022c8cb458f811620ea2aec08b12950f96045915a8723022c4a2438f811645721a1c66529e654f219dc6650f161ed400f833b05825acc9fc84e9290906ce74181b315b10ceeaf485152a7d074e31c89d082470e5c1b2921f25ee048a0a3cbe901c312f45f940278bc21e943e880e100b60cec1c880870a020d0c1f2914527220b6c1c793ff13021574a6f953108d61d5479b8023012e005c0138095028e095c0e989928abb1f44043850101c20e441f289810f4a1f4407086790722021c280914505b6191c32b43e58c520b3c38f8efd1372))) (q (ReplayFast.packedGroup 6 0x24dc4818a2f1a1611bc9e0408b99d602fc67581d7011619e449d816681175b84674805b137a30241338b090116184c5f8802117d5099e02d8c092dc233a413380611002093429e426780b624145af8c09137e5b84674801317b61f0c1b2893d1f66584c40a8bed17e2263414e424f8dee0a520ebcceb04ce093c4ea87b704ce093c67581d713a909469f5971303e9075e1d487c31282230402d8ce302522fa4b49968703ae2e12127c26719c628bc67586e5049e131409a92cd2d7e1ddc3bc8251052e20fc4b6429798662d345c1424f94ae33ac133829700b62e1412783c6852f1f0c49b805b19c628445f4426799d6016c14b838704ce5b8467442678f8624f440a89371116099c0a4827502b20aa21c3c29707a219e41c38167017e33aa1c3cceb00b624145af42a98f6e2f6a14bd6e119d633a414b8c350f2e0aa40a4827503210af68d483f8855333ac02d8c35029209d414c914f16bd0a5e675805b052e24dc44f8c35029209d4a8d869117b50a5e67590d518690a5648b894f2a6d038e071830f06d509ae14f8148837f61c415441bb875e6062092c2fb0dd206ec197919307020a5c0928843013619fa092c2fb0dd206ec197829723260e0404b81248377025405480ab0cfe04960e181bf148902fe05f85eb024a0af40dd40bf824a06ec3f9941d017e28ba0ddc12501071fcc03087bb052a05541d085e3070e1cbc030826b010604943f9829502aa1c04a0e87bb079e275438d8e371c5a10a42638e3503761414b868dc2879f1fcc14a815500c21eec2f583a1885238b21c3c7f302aa1dd495340bf817e049415ec08314ca0af205fc4110bc614043f9941d04d638b4263846729f60ea405f864731061cca146d36527a10a16030802116921efc3f996930cbe32f20b9c78b0519049601081252cd104be19d8bb4824b04943e187f300420184135865f2ad90496041802127ad020e092826b025e1f0c49b838708da0fcc135982d2dc2016c0b9824f1d86399c06d828500aa60cc054864301060532097d82d0fe6008414a812f0e325f8c37287e7074218ec21789d10496266c9074387adc200841bbc05b069b544caad8a112cd10c76a3b8654852b0184009426b8f4a09bc13587b10ee60184009828d8dce4802135c0210f4a4cdc010955b0f6201843c787c1126e004c3f980210f5a1dcc02d826b02aa28bc1468a112a250a363298b9e84d71fcc3d8806100261dcc0aa805b00421e3c3e88501010e1efc49b889f0c22544cb1c948e833f0084aad41038206501a0b6c26b099d051678b843b1e1a3c6a030c12500c20d340a4412580425bea081c021049a5bea05fc7eb0afa1fa2030c02100c2023e262955a811b093447c87f5256e112431c814480c3018422e85c280c300843fa845700c2023c3d6816d2e0a1fa4394959f04320232047c061011e567c22b87f5017e035406b810304320e348f340bf80c2016c010808f2b3e073c37f806a811f0184010805b011e44acad2877f2dfa63fc8898303039e1b7c035408f80c2115c010805b00d61bfc16a82cb02060a340e784610c7253fa030c0bf0fea115c092831d004201ac0309859079e1dfc0cf98fe80c3115c3fa829500c20e1c2cc8103011d018622b87f5024a56b41e7877f31fe01841bb444b9abe356cadd8d5c879f1fd4877972e863b008418e844b098a008459a83cf0896131463987bf126e1314010805b162a637c44f879e8897016c4e18029002e0aa403543cf879e32dc7e0844b005613dc317444b93860f3a18ed7c506390f3e010831c817f3f040b684572e0a56b405f83ce863b1314695419f863a522205cc0b9033d11268ca8490840305ecb6c8200880341ac837906d00f23a9a1fcd4cf23ba15a422183971182229c136847708f2546c88c80ed03fe1be2190c42504c9053ea6a95148253053c65683f120c60486a888cab193204841f38cb30f8624f440a8937122a04a41f8814f195a32c44f983f9194e1e542008caf267a54bcbb28275064232d416084d888030fc4aaf841919510fe6b4b956c87e3048435283f119562ddc65996930d4d0fc60a78cad024227cc3c5866507ce32cc14e83a905db16c485480ac829f04840948cb105da1bf465a814f1d1632ca0a7c12919620fc45bb82ed00b62f740a78cab0dea32bc133812087e3053c65583f1120a32ca1f8c12919620bb437e83f087cf1a9409042ed82420bb43528cb286cf03c42ad858e85db0f9c65a812107a204a465889ed0f8622c449e843d102a0ea40fb8b77254a10cc1768cae83ef52dc10595872b0a0cdc1b3855b03ee11321f3c129196204841f38cb300b62f740a78cab07f21974657890504ce2dda1fcc14f19561a7415588e302421f0c49b889f00b62f743d883b7072a119c532915f0c79053e09083d1025232c432c805b17ba0fe465987c32a9e5a4c49e8815029e1a743a4874701e221f419a910c829f053c65a805b17ba04a4658812107f232ccb498b770dea181465743f9829e0fc665a83e78fde5244090414f824204a465883ad1966053c1f843ad8dfa19641e887c30d3a52dcac3954f116224f443e890b102a21dc9df95850ab203c4364414f8cb204a465886fd0931048664c8121195a0f9c645812919620eb465a84ad1246227c61487a10b0a1a1430b98af0dfa0d7c65987f907f20f5402d8bdd0bda) (q (ReplayFast.packedGroup 6 0x43fc71c40a38f1645e203cc335056e5d12025d5db068d01061e78dc30f16028c2638041016243fc06f817b00960f3403c404b8146037c02080b121fe012c3e487890f9a0e0c1c68aed2f6e05bc5d240799c7238ec03c8e348163028c039878b014b131c0d1404b814601cc020878b0eea1dcc3c6830700962a6c16b943d0592560c27d821080970c1c05280c9014601040259221003a02c46e94105807a00ec703404b8096028c0398dd315c60842025c2db1b9e012c05840c9814a374c18380a300e647b406497fe81bf028c02083c4819303dc05180410f1245f45c3801d244e17bc3e498aa814b032418380df014a38dc1a297eb0146010491090ff12525034018979d2f6e0c12052c0a300e601043c587891c76131c71a850907f6370c052806a81bf028c03981050a0a037c71a4105879e370a080c0730f1638ec075c5032fed037e05197e8819338341868e22814b16bc2f740a3afd617ac0518e2d05b6037c02087c90f9a1e346fe8dc30192060c6f58a0f023e029206fc2db0f1a01043e487cd070e37f46e180df03a2052c0ee8a0e81bf00ec73a8fc51bd607e408f8df2814b045c1f740a39c5a04042f587750ef21f243c487cd059e121c214819701465b2c0528164814717ac16781970eea1dcc11e80a3020a1adc2758e6681471e2406f826f01be17ac1678197047a0b6c28083871b86028c01d8743200e0dec9d885551c7603ac8c340df8bd60b3c3c4848708520f44111850106b602fc3e18e1d128223043288e3b01be0cfc1a0847b116232d20cbc789090e10a408087730ef2065c934840282cb399c0b285890725064e3e487cd0f1a370c6fe81830302283c0c98dea82df0ccc009416581ae031c2c840fd8eee1b52064c18105b6370a020c267008101c611d8090808301043ba877301fa01c43bc80c9125e3e5a064c04100e203243ba91570f92090478540c9871a01c603880c91c5904163ba8773020903262f1920680e301c40b780d7019201043ba87790f920b04a8597df1ce2087c99888130ca901c602087750ee601c4065810581b2298a038c07100820b04ab98aea80e301043ba87730ef21e3403881010582200c12b93d101b603f627a86b680e30104160950b01fa1f24038865481fb041407e80cd0b3903f63ba877311a21c22038c04105821dd43b991d8808301c4020878b0f921e243e6878d1c5a11fc2438e2f1bfa0dfc2068387059e0b6c21188411c3a370c56c83d5030637ac50781172d820fba051c7890e6e3ee472040718bc6177c71682db059e01043c48ad91b8601cc1d085b90ee61de43e487cd00e2100c0518a0f030637f42eb86512ffd028e3c587890f1a13341fd8e3480e31e241d083d10f921f343c683e91bd605fc0c08a0f1bfa052c125807103a205946f9404186420fcc02080bf0eea1f34b658cb9014602fc3c68d6b180e55d417d8b9e814701043c58d5a808301043ba80bf06420fcc3e696cb1972028c05f973b1c821e2c6c6878b1ac5037e716838705b651046e191750076207481f40a38f160c8402087930eea1f341f9835b0db61bcc3de893d102a1222020c775017e0c841f987cd2d9632e435e85b900823904301873f25e615ec2bb8e3b0aaa3b1c71b8e39093a028c46588cd0a5e151c6e983190875028e71b8e3b2e9a48c428097ff1c6a01440cd80fc808319643ba80bf06420fcc3e696cb19721bcc36d9155126e240c05180410dfa3482020d155126e38b43c68c0b142201045d140a3a7760f1a020c319062e374c706804105b60b3c6e18e1d01be1a6471b92e10a0201ec40f882b0146074409a443b8eea1f344af89fb09890f9e1f387070dea36a21f9c321017e1cdc2fb8e4087cf1a0c6d0432186420f3e16d8e2c878f177c039432186420e1e70682d51c590c861c685e304ce09d417192071c3a019c6e183d106421d547208341288221dc32386511c7a37f42b481ff01ce17f2190d0e30bbe0ab671d8dc300e65ffc90485091c69099e1678e2c83af016c2b141a79d223fdc0c08f9e82cf110c45588bb129a446489b815d08ee4774a67834101da187c3f0407380e65354156826719c6075c0b387cb283a0fc20b3c26719c61f2ca0e8b85034e1f441338ce300e6563467486e706ca059caa18ce6834f33b403987bb004229a40d342678cf228bc676826703ae01cc1908ce92a6a17b45618073170a0f9c61a827f0bc245840ad8cde86430c843e580732922099c5c2836504fe556461a432183ae322a154c15b052d099e03982670f965242133c07325ba33a433c8a2f04ce17842f68cdf158633b40eb8073186a056c1f38297ac0a571c96541d78642075c133c6e919cd075e13380732c9e33941548ce3145e075c14b8ce900e6109408887cb070e310446a93aa870f0aa46718397247a2e12154c1d7052e33a403984252c9e0c8437393b918761e943d487371fba0aa2190c1d7052e33a4039964f0d7a109488d8fdd0e6e4ee43d48c35055317b466f81d70f962b0c968949e852f0444039964f084a0c8447d8ac284cf04445f441d7a83e01ca045c0a9015618641d49393259264240e1875280e733ac0eb805b0116338c3e189371206099c0398c0884cf33ac0eb808b19c6099cb439693170a1e4413a8ce30f8624f440a8937122a240c67393c119aa5d942a48ce9257a4a52133cce30f86) (ReplayFast.packedGroup 6 0x1ec6e9803902c6283a008c33500c6004471e855b0e9a45fc3008e2f1be6082473b8dea8023230c8ba83350ee61f243e68213244a15f4717806f141e00e403d8825113601fc1e888db0566388c0088351274e43dc9228e691c721af44be8dd280ff084c19a878b0f121e34214818708e609241b5914b060e388c37f825f24961abc6f5406f80821e2c3b987790f921e243e6878d02964c741c481eb27a2045c19683fd06a23ea421440078082014c172807f0f121e34605804100fa370c71280c901d2014c3c587c901760cd40378473081a108c248836f013e10f444b8397104221dc936807b000e00e401e97f107761e8444e88a907ba471c6fa8dd71bf2536cc14406f81d201f402980c91b8601fc05d806f240e38ec6fe81290f1a302c1e88261066a018c3c583ab08ea601405f89492d0e36a205dc0411c4a38646fb80bb022600e40bf81a91bb5044e03d881d104a209c422889b11ca212c4998e131c36044c208913523ee387a089c7890f1a302c90383d107d2378c0fd8181125660bc56c815f0f2a044c8a840bb88e6108c0bf807b104a209c44d88e506de02ec2c6417f8f161e3401a8039007a376c70a8839029901fe020807d1b86389406480e900a61e2c3c4878d032601fc239840d0846120404f817f060e065c709833706de225c410977100f600e401d41978f161e3419a836f112e208443b926d2ee201ec0038039015e37646ee86ff07aa47fc6ea417f808238943e487cd06e2225c41088772ee201ec00380390076283c057c78d029645bc0f58dc50d5e374201dc78d1b92058c6ed4037807200dc01d8dd9015e371a03fc0531c3a064c020807d1b86389406480e9066a065c1b68897104221dc03f8cd902f605fa0cbc78b0f1a302cc0296931abd064e020805305c905fe1e8920682cb0964033878d17e62b24096880680df01bc064cdc300fa032471d416383d6052a064d1f50163014c058406f8bd601ca029c07d1c7601046e180c90ef21f243e6878d0326058c0b2817f219e0f44206950f08220fb421a8e271c1a38bc6f5830f040e374c02981d9141e343c037417f8082389c70683091c4505960b181930082370c0648165219e543c1f6804100fa38940318e271c1a38bc6f5803b066e081c38f8e4121ee0ab471c85010aae1c920b2c193008201f46e18e250192389c7068e2302ca1404bff82ad25c239048d28e3882cb01040c98dc31c1a01f4712926d103a21fc0208e271c1a462c71141638326010417340c99b86010403e80c901d21a4c3e68e3b02fe39043568e372ffe059471682cb02c50326074807d1b8603243568e3b1c8205fe0bf8e0d03270b2c716417f8f1605fc28085092fed05fe01d9745104e23948fb40c9808201f46e18e25057603a4349878b0f1a38ec71b82eb2ffe05942ac86f309725dec7ba8e0d00765d1440e881f119221bcbcf8e39304e03247118f0f05de4b7c1444165affe1494039416386623834c13803b2e8a38e48c091d481d3010471340c98dae09a2052c2bf01b5028e020830b1b9a371c1848dca80fb02942808dc300fa147405180411c4e5d1440e88c90192191c28c8e370a3a38d424b85011c7a159427184e10d2617046f5821b01d215c490c8357017e296c54040e98d261de4c1583f50bca433c21c40a59b8601cc064807d00820294a8782e1311600c4aed92610345029605281631b86194403e80411c4e38346fe82e705d6390407483390ad20e446f540a58192370c03e80412a1e15c403980410f160b8405286ad251200c427c41638c8e38f208fc35305c104163c485ef0c8e3b1a074c789033a60fa06fcf3f1add03263e48e2f0082389c32884911bfa11d409440b180820b82051c1051b7e01246de407d80821e2c3ba87730f921e243e6878d1c5a01f402e80a32fe60b2c35b80b11ad260ac2b880c91546142c3709899060e0bd471b8e391b86389c70e80690abe03a419a80df0fd638bc72e8dfd03fa11d41c740df9c5a01f416587730eea017405186b701621e246b4982b0f1a1e2c0648aa32fe61f3428586e11b860c6c6e98e1d0082389c19a8e371c72157c91290131c7a37f40ff819302c503263e48e2d00fa0b2c3b9877500ba028c35b8789016235a4c1587370ae21cec1ab86470fd502c6716807d05961dcc3ba805d01461adcbf980410f1602fc05887371c6e38e46e18e271c3a3904714855f01d21a644028501098d02c63ba87cd0d561b6a03ec0b10a3202c42808e2d00821f243e68dc31c4e38d471b803d092e0324507807d1bd6067416580df103e5d1206fc0411c4e03a471b878b0eea1dcc3c4878d0d6e38745c48e4101be388c9068dc107a204248ff96c12c62061a06fc5710f124e9c10780bf1bfa060c56c40c98082389c074878b0f1a0b2c0d4838902963874891830703a25d14084881f1b8220ac71180a10636374a03ece37019201f41658e1c80fb05fc0208e2701d25ad440e880f1c7a2114085807d24f239049128e2e81931dd43b99602816301cc1088e2d1c6a370c13a87750ee61f243e682cb0162390435992e1260e1b6c3f385f68163387401e80411c4e1e243c682c51bd600343288dfd0302247457c8ad8801b01047138e1d066a03a403187c90f9a05ec20896e5035e108c0068077141e37f4717881d021607ec89a88450c0238f448f85610b72))))) (q (q (q (ReplayFast.packedGroup 6 0x24dc49e888b102a238c0ac4053a66e241402d8797029209d40298191229e2d8a029d3371276306a026d7411831012601b8c69008232f499b80831ab20a6c8d483f9182d010602980410f6e0132020c04100b64cdc0308d590f2201248a18395075224dc49e8935098a227c48a890b21b629b46348c171b0e363c6c4865d2b9e522c5d894c12272453c34d825b021e128c02285bb10221b12026c04d266d014e99b8c39009b1314020955a8093010499b80611ab200dc1269143100224dc49a93c9122a436c2628d872b263622020c69100824cdc01b805b2dc220041268c1b279224ec6374041a66e01846ac80371002093420a805b18124f2449d8c6c807b1614039403b81da0f9201bcd150c2a2cea00cc05b026a01ac13a914f1619004600982fb0dd210dca6c82f900d5003607681ff07c9001e00880410f921f343ae800d000e38b416c80070a36148428080111c82001c71b8e351c1a0b4c0698e1c801b003400880070f921e243e6878d03364fac2f7917b0bae0bac7208e37020261843288a0f03ea1b3a006c00d0032191c01b85010c9600440208e411bd6389c71d8e371bfa01940fd833923ee03c42ac88e50d5100de3c580731c7603ac71b4019801a001c3c4851b28865f542e885ef036201cc02092b50f9a00443ba86db0f161e240b78f051c55003600880070eea1e240068e2d0032148c08285ef05a64cc40494019806e38b2006c03b007a0064763800d002201043e487cd0ec21e2c7208e271c7638d43a28f76807b001c28d8e36807738b4269801105d63b1c00382d3305635146f585c11c79006600387c90f1217bc0d686548023001c71682d9000e010400887891c4e383400c8ba5061e47b46e940198032001c02087c90f9a148c3b2803b1c5a06c43ba85210ee6146c7a382d31c3a38dc71a8497008e38ec7068501065643dc0b285431c7100ee0088e2d006e001c00c8523007a1e343c4804d2f2a052c01d864b2f724cda01dc7c90076195201bc1b1000d00667168007036200640088e2d000e1e243c682a5319600dc01e401980e60044716800700821e2c3ba87890f9a1e3407d81ab05b2442404484b727d6006c0288331007a2e94c6580a310e60d4418286d7041a414c7ae8f05020238ca008ce2d000e01043e680bf002206ac16c801900924fac1988dd31c4e38341878ba68093001c7168011003202041698053017e01043ba87730f921f3471e806f0eca012428d8e2f0d6e486439b80fd2acd01be87e8006803338b400886f31d5222c400c80498416001c16c804105a6389c7068e1d21e6148c28d833700ce096471a8e3b1c6e0124078855b06ce125c33791670d723f0ca2081091bd60f440ca40198de638b4458843d000e004416c81ab01f602249f5801905a601bc0ca80411ba6389c7068e1d315237aa037c00700821dcc3bc83d11126100a029c64b002302fc379878d0022185c029812b1d5201bcc6b81ef0ba600ea037c5eb00a6004430b80bf1c5a1bcc0038ea90362001c3c682a531ad014e0088e2d000e1e340d8803d02965e5408b803a807b1f243e68a0e807738b400380410ee61de407998c7083900de003878d034a052a008ce2d000e1f2432a80ff0a4606c416c825100d50036003878b2399001e01b878b098e004471680370ca2370c0038e351bfa1e2c3c480731e0a02fc282803d0e8601043e487cd01ce03a43ae8e370de60b146f5818100ee39d441281d1113601ac42582cb116200341218ae8806f00442ca80068023001c0209800800f032403985eb000e010403e8dc31c4a03240748053002200dc01c807b103a0b84031878b0f121e3413a8e3b0e8a37f470e8183066a2b64556874f017e3aa4b438ae8806f00440c98007008201f46e18e25019203a402987890f1a02c401b8e191bf6377c98e81171bd224741e983d703022b648a88aac806f1e2c3e487cd0f1a1d146fe8a0f1c3a39040a5931d07124f44b6d8117063602a46f58e23288a060450a8e2f1c9638f2008c07d1c76064c6e180c900e603a402980410eea1dcc3e487cd0f1a004434986b30d6e13ac1708e1d006e283c0a593d1047a092c46f806e806f1e2c3c4878d007201e41e88429049a061a008c0e9000e1d140c9804100fa370c71280630192014c3c48011006e01ec40e91750076387c707833504c20f4421484811c621d347e18e3f311237b201dc0411c4a01ec40f882b103a21543c6807f1bfe028401d8ddb127207440a540a19bfe01043c487cd2fca02840e889391b9203d40f38df1021a02bc708832b05de0c2435e8ba5017e1cda057c35121ee063c70b8e1b040a06e2050c78b0f121e349e798cb043a61f203fc0411c4a01ec412889b103a018c3c587890f1a0cd403f80a1015e371c6ec80bb279e632caa7987c817703d404a917510aa07440f38def021a02ec700835121ee063c7048e0b040a4d6205dc78911b6080c1e88e05090210a2057c335008238943c4826107a210a4239836b060e09343c587890f1a061c11440a1866a01ec412889b103e20ac3c480a104c2038c1e88473085102866ec81e1013a028407280af014501fe03d881f105620748ba80410f121e340a581d100fe3b04050830b01ca02be87b8e0880ff1e340a581eb0f12371c12c826107a210a424080ae80231f243e6878d1c3a3904008881d2ee2) (ReplayFast.packedGroup 6 0x7fc34a82af01da17f419388fc80830024020807980b63012020c0bf00ee24d44548937113e010403c830700f6314cad9812880f701dc4a088c1126a22a486d8ab512ea592455e91dd057a5734ad483350fd901e605f8041076601dc49b889f00f207444a088c1126a436c03d8ab512ea59245508abd23ba11dc458932503fe0d8c1ae807d8ad21f8203dc0bf00ee25044608935115224dc44f83f118a64b2c9d7817d2271010605f8d6280130444004804100c3023c262806100ee24dc44f8079049a314cb0e903a80f34f3c22f4077a2863e0a035c42309c9010603587bb0082001cbbf84231002101496285e3149202e42d78349063a1734330842f027e04e49e181430de101ae0038111008209344008009098a1eec0359143126e227cba787cf00ee04ac03c8415013e0eec13a837f2b6252cc95b8625015607a418f97be80f3001c09595b5098a44e463a4077800e5d3cada824d10020184a0581f5306600141bf80ab080a4adc21e95b1129222c420386170c361bcc1f3865509aa357ca3f8d7b07c2366a035c041098a018403980531b5234dc0038061098a31ec3cb95b5049a23e44008585264e0d6c95b8611000a071cc92867b15e9014e003873880830024262806b04ea453c6294037800e56d2004c111098a3012002c009000a32a2004c037001217b45674037806e002421294b30ff662ec2e6824d0082014c0e192c5085e17b42f085bf02220a940398e830402536cb16931d09061cac8338215061a2e6a037c93f00e5014e2f48008804f1ba417d861901160f0c197400580b6544c00285ed0011001602980052dc2353a002c041291e01bc0298027000a00243fc8d4f1aaa4e641b295430bc208b46a9406f8082009c0028d551aa20704628405380a600243fc802704fe00146aa89e529223142029c00714ce00da026c39708862282013cb9b004e010400485e9000e556c00487f902aa4b740398005009a110c6378c470ce631b2026c073000a01340298c6f188e31b462f85850f36290a029d3d7000a2b3c6a082a91aa501362f08008804f01340044005800a0024013804d9f462e6a002c04d0012009cb708d55159e356404385e11a820024020948f072e0d943d2815b0f4634542c28053115222dc16f83df000a134c15593f91aa1014e45c892108ee588c3a5404d809a009e0048d59004e353a026cd5302e63562024c0ed0e8101063528009a66e01dc99b8041001255d42e7400984e60022020cb9b000e1ce4004d33700122414020804900b6305a024d337009a35643c880410f8624f440a8937122a012402d8c1b2eca2fd2024c0410092159a026c041266e01243e1893712061f4402d80871812305c9028bf480834cdc05f93d70092354c0208049266e004c3e188ff1ab21e44026961306d2556c00493371ab2584c3c887c3126a436c973893d102a5774a15820b0ab60c1c49b89152d0e09ecbb29879143e4122026ccbd197e1bdc1d4829480134cdc024804d00de01e40048bb700a6356403d961280a72edc99b87c3126e240c5d9865b0fa2021c9dd8b9080134cdc02087c31282230449e88152d2632f46c495a300120d940a8843d00a6361a03cd33700f201dc024804d266e01fc03e961280ff4cdc02080130f8625044608937111632fc5db95a3219a0ea4980407da66e1e44020804900261f0c49b889f00de013449a90db122a01ec1b28cbf076e4b9c1d4876d087a2cbc219407ba66e1e4402080130f8624d486d893d102a24dc48a8b7b135a2edc1b0836925ce5774a1583a9087a111c2ad87412b2610d42dc812e80f3238c99b406f809a4cdc02080490f862504460893d102a016c5f08c0916c6568c00483652bfa10f460c8053ac261bcc75b8d58809b013402d8c1a809b4cdc1d9823911c6001c02093370092365400987c3126a436c49b8915113e0edc3b68395009a364cac984d71ab1013600393370082012400987c3126e227c1db8395076608e453c866505da0a72024d33700b6014c0248239009229e401b84bf000e1ba499b80410092330453c80531b1631bc3cb9201009a553c008c275002101360038049266e010437492011ab231bc6608d932e821bcca5d404980a60104090933700920134b498079228624d486d893d102a250415e806f16da26b41d68bb5075201f445887471d521d2421e8445088e03c42ad84350e8216e419d406f80de00dc37482a3097e4cdc03c806f0dd20a8c3c887d1008200466f2818b0021013699b8079228624d486d805b00822f8403d807f17a652ec8d486f3009901fe03c807b00b6272425f803680fb0b04379976080f7001c020805b17c24cdc8a18941118224f440a879116c60d9420b95d32bfa56a460c843d0de62f4c33682c107521ed43c386bb22be100c2ed816880f34cdc03bc0bf1ab1012602980491ab2016c60b8041197a1af499b8037024a2ecc13b8c690f620a12024c05314e24cdc01b9143126a250486d8077097e012203bd33722862504460893d102a010465e8bb306ca054420b95a90de6361cbb18c6880df09d4029805b266e300cb43955a80a70104ab68d55266e02fc563828f04ea4cdc029806f1ab21e440c88007266e199c135980d006e24145b687c3126e227c1db83a90eda43e414e8ba9176a52d411a843d00e60dcc261924680df241402d8b630f86)) (q (ReplayFast.packedGroup 6 0x448c08b401f803e194407f96e101f903fe00f8651033e03ac07ec10903e9007e00787a50c8e42bca98808b0ca217842f68021223627fc07f8107021a072c00f80fd27722cdc1b298d281fb191ca988571285e1e94857859b01f9041e00780210df503fe2f687a50c8e42bca988571285e17a425b80ff01fb11ac06d40a59eb23d7c5198f668117115cc094017804211040fa81ce801f005c00782d92235003e00b829900b617b400b80a50ca21fe404596db0bd2131c3d280a50c8e42bc00b911b05961fe401085ed0bd2178432880fd0116041c2f6805b029617843d28647215e446c4ff86510bd201cc1a18d0f162e107c7648fc72156003c794410780b617b40a587f90042005c2f485e1014a191c32887a5215e03f40398e6d1ef614147c040fdaa6215c4379808b00e600143d2805b1302144c87f922101fa1a8cbe58efd29b610b4bcb96db0b3a03740838ee51f123d4c7c28f451ef615d40ea4107a79e107c8dc92df12ca42ca052c5e10bd202944c08fc130921b4c00b85e90bc202944c08fc10f4a038c3c185ed00b613dca6d802f005661240398021000a1c0488d80cf05960b54c7297150de602ec192842101b6041c125864b279e107c8dc81cf25be3fbc2fd8668823b022cb6d40a58bd201cc32b8299002f02941c080a5002e033431c811c802f17a403985e10bda048400b802b096e13dc26490b90c8e16743aa9530824317a41a587a50ff2036c2b586710fc6167208ed42f2a621e9485787f9011250742f4811d01b6237cc298670823b54c42b8857b023a0b6c88d411d8bd2131c089d0b900e502963d287f9014a0ca42f0811d024217a4857953100e617b408985710af61954acb842f23fa3e8c0f984c709bd044e28b80a50f4a0ca42f0811d024242bc23581128243008431d81d2823b016c01085e9023a03ec2f68005054a3a1208ec5e9018e02942f083290ff2047409284c7024104963d280e3292210ac17090e11329048605285e10bd201cc2f68329004200143d2805b0ff242e43238651215e10bc15a814b1aae5244c8e8d0f1521044e06d8e7f2c85029628b87a50ff217842f685e927d601cc08e84c7022e04240898421217202a44c080891f820294192411780421e943fc83752a6a045a089c5e90bc217b49f5811d0ff20424089411d80421e943fc86a520c6045e00382e08227016c0a5807327d6131c85c90ff1bca0224170831f17de044c067c0cf1cd9044e20f86bf237104462f48073003a489c85c410d8bda008480d41098bd2191c07c870b0b39001e003816c820b001c33b4101800e285a07ec007221d03d600387ae81e7001c0aa40f1800e0472075c00714cd03a6003843081cf001c1f540e5800e1212071c0073105038600393c281a7001cc3240c9800e0b0a05dc007240102ce0038f9c8163001c96640af800e16c2051c00724c502860039598813f001c9af4093800e1d5a045c0072439022600387ce8107001c3c3407f8f46625a027cf7b1ebe3e047ac80d31f150096027808300fe0024039802504ea021c13a889104ea1f0c49e8815011216ac8a7869118ad022605f8063a29e3172012c07f00b6302c3e1893d102a02fc0048073179e303c5f987970b5600942568c090de625ec603404f8106002414c808304ea01fc02d8089025202fc3e1893d102a24dc4458013010609d40048159174e1eec03f80bf0f8624dc445893d102a004c04182750012056402784291d72018c2f785b916d62fe422193250bf249ac838836906c21e44c4f84751162252438187410c220042027c7bb085202fc041827500fe016c03982d7059a4fac02798032096037407f85f900ce1eec21480891e4a41c484a90152106160c0fe84750ede077c43240899816021e8a78c5881070524004407fadc20022008cd1d03222e3a004c05b000e01040438791001202fc03d801300fe020c5e789e30e72004203fc0070f7601cc020807f010e450c49a88a9126e227c2638009085202fc03d813503a2110c04480e117e641f476e85f914ce302c2ce8585210d022622187912a3644e414192cb28de02cc95940878082002405f81350026303c69096930c22022c5d3407f80f60104004817b00fe04ac04380930112020a049c13503a2450c49a894121b6230404195a9207621ec22194cf06722d844e084790ad20d8c0ff87e0810f001c05f80090026010409a807b00fe04fc37481390e720bdc0958093228624d486d8087299e1bcc9534093808200240438089817e1e5c3df8937113e44e4607407f826a091c03f81f501560224043408b88320012044c0070f2e04d414680130e7202fc0448c0f00230044b4340898f2e1efc49a90db128221eca6780890c2e1bcc25d4089aa260af49eb4087802604d420c948e80ff01fc041c0bf179e3174aba8b6a80ff04d4123807f0c22020203fc7970f7e01fc49b4081a816001203fcbf314222e3a03dc009025101de86a8397088624dc49a8941113e436c45488c107f2533c8ee83ff2b5211e43888713236e08241b187e080830024020805b00ee00646294077995607440bd80bf00ee272c5ea8c1f088643549928949116225040ff8569118256a407683390fc101de0bd80bf00ee24d44a090db1152314c05f8d632076453c02283970f2e5e3c46094dd2976110c4a4936f07f256a488c85690672) (q (ReplayFast.packedGroup 6 0x24655801f18a600640e88076803f000ca0181d10f8625044608937000600246558b9d147602fc6b1805b003e22c44a484772376568c2b4836306ba088c0ff8d5f0fc2034c0bd82870699007e3e1893700b610f480e834c80130d54007805b27a600242f58060801f129c02d80bf181e016c00f890516c2003c605802718121bdcb0988b106b60d9421e92b70251009e02d800f1816007c4828b610dce1a441f883652b0e132ca1d82750621007e02d80031809003e00196e100f1000e0078027000619f402984c5017e0d7c6218d1d1a4252ec37e86f32e823462007c027026a000c33e8053017e1ba404c801f001d009e02b80271a3a02fc69083ad1a321e443e188ff00060ea41278d1b0c32258cba04027826a009c00180bf0f8625044608611000a5fec0e3901d025210f40368d711292185c23c80c1044661ca036c3a9038e10e417487c3126e245448181992781009e0018e4f017e1f0c49a90db126e240c013801f2acd015e029800280a3181c002400380061314010c40d08a213941e54003826a000cb4b8050800704d405f95570046008433c800300a3016c3e189370cf20d32001c3a9038e40740018fb531f206ec21c84631cce0ae43a8987303e201b42ff86d926a247b404180e707ee0b72010c135017e555c011883100a2071c001863125ca0ec4325802080a31efc49b867906ed00860e38fb503760082001c1c731f2516c00183011ccd013e3c89150808f0cf43f040378a3e52cc023824d06fe4adc203880110ce11cc01b807b00b6093415284c7084a0fec0a08ad8806f0dfc1269407006e185c1bf92b7087a0934400886700ae0934400804700b60dfc027811d256e18940548037043e23e4028862d010b047c06d405180a252ca01bc801049a011c02d886706fe013c08e803729664adc21288f922ca0b841a98a8114a64f1c047933680a3109499b404f809e148c8b2404f810a52cc16982d92502011c126837f256e101c212880110ce00dc47c86171fb22ac40429799087a016c280824d0bbe146c35a87b900a2015c56c8d691f72013cc87817d1fad015e4a484c51ac501460829794808f200420d402b84ba1cc2010d8730065007e0e382fb083210dcc9281371d99005e37b84772b1622ec45f8767122a2054476400f8c220012003c5e900e6007c02880572172015c02880070c9618e431d801f0bd201cc2f085ed001e008402d93072faa489c9178693006200bca6d911b019e005c92395e925560b2c3f28735163644bc18281cf03a2343c015804716ba100493290051cea3a82015cb5d203e21248274017801e17a42f0800700ae005c9838639244e016c3fc802b0fb65f5454d812512ee251a00bc05700a2001c00f85e900e6178485c80170056489a00bc34b000e18ec31c80db01ee015c028864b003e17a403985e10bda008402d90b9244e48bc01794db002e07b40454057800e18e431d85e90bda12dc02b834b3071015e02b85e90bda446c16c93eb000e192c2f0800f00b64c1c913869305a600c401784b129b65eb400b971503da0c147878f79014a3b9202bc5e90bda446c16c93eb00a2007c039800f0146015c05a83a520f2410c79780c509420b4c12c905c818b014400f854b033e430c9238722816b015c00f80512161015e2f0800f0bd201cc00f80510bda4fac88d82d90146001c32580570ff202d483a911b05b24fac0398f29207a42ac077911b29220b4cc8e904f052607ec23240b5874a140c795904120ee153c250825905a6415a051c0a3016a140c7959041061e41da05ad0751e520c3c81e40a3a0f2410c1878f2e80af409480f8503204501462f485ed016a4fac00785e92bb61784263805102d602d493780c5060a03743d28057014603dc0e885410bda001c88b983700b6623c01097a72886192c31c801f00e60bfc4448d0f29aa1a1c15c842d1e9a07f41178869104263ac4b882330f563aaa05ac0510bd2016c2f6988f222e001c325801703d901462f680070bc217a488b98370c9618e431d800f004203c402884ab018a4eb42a084c72bb602d4c1c911b302a0b6437383051e1e1d8a028c4c900a202d2078c0070c9617a42f6911700425e642f09837016b016c045c14b1661001e0458007248e17b43d293b92dc21784745991d285e54c4857801f0bd201cc007805b0ff21c8c07890b90e3656042bd80e32bd200ac00e94db1fc610b413a80cf016a1c3c3138f7901fa2ab400a8bf281fb048c13840f18116001c88d85ed0bc23a2c2f480730042001416c95e90c2255a4a478d1307362b22003c08b223617b43d296e10bc23a2cc8e9531215e50bc00f85e900e6003c010805b0ff2195421091c121e6445cc4780fd05962fbc00391af05fe3f0433282691cd203c421681f31ef204ec80d40fd85c21a1c044408b8bda1784a1787a5215e007c2f487f92236022cc168efd1302131c15384b71fc603f2045c5e9098e17b4a98801f001e016c3fc80ff0caa092c9e8808a81ff1e942f485e1001e1fe43dd80ff0e365f2c378814e81ff446c3d290af003e1fe415380fda35a1952045c7ff037a251a00fc08b0042007c2f085ed00b6536c87a814b0c8e54c42b887a5215e19442f4800f29aa293c21680830d9614cc33286f08117007c2f085ed30c2003c3d28647215e54c404585e92dc23bf438c911b020a) (ReplayFast.packedGroup 6 0x4ba4246835b0e92248c492889f121e05ac9e786e7036d05ae32c951d0a724efa098c08500b6044412980cf2c9e61f4080870f000e635c3678799023e189c21282550fae254440a874906b6256c155818c822302144008111084a593c00385ed00b6635cc3e87992582124c24786cf0e1e0d6c21e89270fad047e042805b0bda4de42f081d68223021406e410180b602142f485eb019d03fe0ad80f7852244c2049c147048604740988b32810b04acb73803710020934049865501f2021407b85df0bc2178c8f6979d01fa4f4c0b88d0e81ef04acb738801049a024c32a80f9006e23e40e8847323da45f401a80f726ee103422d87b703ae1014227817b0bda004480b8e731d7503de09596e710020934049865501f200dc8be801b233647b40f793090cc203dc10b810101fe593c1a341019002093432a88f908fe10942f7811f150103de09580372dce47b4330824d03de4c2496284251a1e03f2049c12b049a07bc01b96e71002086405c80a701264b142488449084a0b6c07b856f0af218cc08085ee814f200405c88f9081a10147cb863303ad024e40080b9010a04ac12681ef006e5b9cb60809301fa47b432384e7014e177c051803d0049029e09588010172093404980372dce191c05385ef280e47b409581ef1552031c2bc8101a4de149202ac05505c1029e12681ef0126200405c96c1006e5b9c23f91ed01fd024e40080b9006e5b9c21285e90bc262ec32393eb22fa49bc0884085825609340f7803711f25b9c0428219071a4adc08080932336047c72f4093900204acb73824d010a0e3424992b711f2024c0538e4b1285024e09596e7006e09340f7808522fa031c10c96e1022e03ac0a781090bc205aa042c24d291a024c126948d02565b9c01b91ed2336164c2cd81ef11f24adc10b8084833b3b5c7698e7c8337093406e4199a56e03720cbc8ef129d065602d8be2832705cc84a41918bde1fe40c7c5ef13b61f1a039c50d00e5062e2878072830f144403941818a0601ca0bfc50500e505ce283807282df1424039407580ea01ca0b6c4db00e505ae2f8864482d317c42db40058c1600120b3c60d0009059629a800482c714dc002415f8a6200120acc62d00090556318800482a318ac002414f838e00120a4c5b30009050e2da8004828316b400240cd81ae033209cc0370b9904de2b6925e826b016c132412f833e358a092c0651015033606689868247531406e4121888622ec0b38478823b12f40394117800e0412086c3b109e5000e001952c8213000c6b0410780065a92082c00304dd03fe00181b281fb000c56c40f1800635a2077c0031321039e00189d681bf000c1fd40dd80065452067c0033195032e0018fb8818b000c4e940c18006267205fc0031a9502d60018d82815f000c63240ad8006304a052c0031965028e0018d1e8133000c626409180062e52047c00317f902360018d268117000c5eb408780063032041c0031add01f60018c5a80f7000c5d2407980062f2a03bc0031b7101b60018d3e80c7000c6c240618006321a02bc0031aed013e0018c268083000c5b8403f8006320a013c003175d00960018d728033093422b80910119004eb8180da8023000c1c680de801f18240024009838a0012001c003120a0042001c01300062b4405f80031ac61e4400c801100a6450c00780031abe002409489351282436c15e8c53004a10f480e955a80330024001805b0252004c00793cf00322cf462982270f864acc8a88937128210f41cc885f113e23049f883bd08fa06d430a84a103c5007e076833900f9004e008890500260044001804100a6007a009c0112b6202fc0018011120a358c520800f2502007c629801300320e5c374804f229e04ac13a8fa705f20efa00fc0031abe00941d4801e804b1f0c49a90db017e000c6b1879100224b9c45894b51aba1bccba08d5a803f1f0c49b89150006004421e92a524aa10cc174844a8023003c05f8011174e007cb708d7502920a3c012803f075259e47fd9566804b007c0a48275017e0044031800e8023007c00881290d2200440948021003e009c0a48275053e0a3c008812900c210f445886f300da108c165802531ca1ad402b84e9070901b6030843d1292185c00f814904ea5b84008812910021e440078057049a1954202858106b64c9c0434057a28624dc44f8057001d018600f814904ea450c49b889f002204a40078061258a015a030c01f029209d400782d5256e015ea8d93d8804f450c49e8815126e227c008801f2dc2003c05f87370bee22c4013814904ea0bc4033951b18b22dac0fb8c54804f007cb7080bf0bee1cdc0088129081a4262008c0bf003e5b8423980110026450c49b893d126a245440a90db004e1e0433285f71d52018402b8d671ada277c002402788e6004c00f80bf004e0a74ac782c12dc65d2c27a80af0e7a032c0564027a28624d486d8937122a02fc23980130bee009c030c8b1088e11147549143127a20544858937122a11cc00983d10f2257f49948747134e2e7c5d083670cba61a43ac86c280af24542fa80272bfa2e7c9d98ba0804f359ca4b8d6c8023007cb708011003e003c3c8814904ea453c043819116d5004600f814904ea003c3c887c3081e004449b88bd0c2a184444f8005077a04ac18a81911faa2d0a00fc00f017e000c5ce8d631476)))) (q (q (ReplayFast.packedGroup 6 0x35c0ac800f007e1e043c2814102ca15cc2bb843508724b9488a954d087a0ba4064868b0041013e0a4816302cd004e08b801280831bdc973916304f1004e0098003029d00de1f185a88043020c08480f101960ed4a3d80568027000c01b955700aa004c0f881f3048e008401f8009001e5b6498e97950efa1e140a094d901ea53cc29285ee804300dcaab801303e2008411e824b02b201049c9845902cd008621b843505e61e147338159001d004e01b9557015602a40278159004205540094021806e555c055804f02b202a410f80412726008482a404f8012003c0a4866a8083149c01b95570082014c08487df02b257cc7ec821f010653cc9c98979096a036c32d92e5009e0d4c3bf807700da1aec06594a90a9a4b7a02ac3a323220a8409e84390cd60bcc0a48167001e057c10f8e672b8a39ea027c43d0106053c21c87850efe1e0c1d48167001e149ca798043226a179c1a986bb01e101060018040808710e421b821f25fd010638a80372aae053c020941d02aa0564326987303e202a406d82f3021a10e47d28785075e059c77797968083053c01f8009001e026c3c084b30dde19ac44c96070d1d00fe0a78004804f12a400740218292059a00cc03f004200d40208691004e20040708019256e459412688f900b601c42298a810086031c527814f010e021408486110122037c8cc4043900201c4010916511f2006495b845315020104202840d049a04e47668fcf04a2070c21785710dc619d43a9866d058e0152020c0190206008401a8041004a020c00c92b7087a45942c08405081a093420388f9100201c422996c91502010c2b685ef07c2013a021c80100e200848b288f900324adc2298a81008200d40138043004a10f42c08405081a093402d8ecd01f25b9cc47808300b65b6caf4804f81e2172c52180568087008c084404180324adc010916511f2166c2c98ecc804f00d40134021806a0084013c03701b90086010840d006a01f40428035004e5b84084804301fa0104a78889d1152013c00c8397226e10f40cc4041806a008420680fd0086013c00c8085100201041cb9139113a22a489b843d0c961242027c035009e054405f404f806a023401a810701b9010e01a805b010d009e01a805b010e00d406e80270042103400c803501fa09340219407009e026403080ae809f0e5c95b86911fb210f430b80852272227486d88a9009e01b403180618c220542027c0830f3a1f74afb83db019602d415586652661010e95b843d010a010c03e4027806a0064013828101b9009e02d80350042103430b80fd00c210f4013808f009e022c308815101fe02b2013c03f00420184240843d006a103430b8085004e0264036879d103644e2013c021081a185c01a80fd010a18440a8814f03de07c4c39809d012a01e402080ff004d025608494a105d25efa030c03500320662010c019006a101406e4019806a006401080dd00b6023c062838b027208647cb861102b1008601a8021003202541c580fd010a01841cb9139113a436c45486170716037447c8139258a086421e8f97228244dc319806280c3037409c8219014e039404c4019806a066c00c80610f6600d41c68801187203040a985df0006050432a83cd0bb9030602d8035010e030404a803500fa02143ce839722722274454812307b90306010803500ad018604a80cd00c22004247845506f213bc0604061806a016c47c8060811b184404640cd806a066a060c0350bdd025601a837f071a008400c83790716016c07e8801081a0b3c16a847f090e0b6cad6809501c2030406b80cd0e7a1b2c36691af0212033c32a859d0a321adc3be807b00a203742df808704fe069c02b861b017d033600c82cf090e11fcad680c101ae0e2c1c6803510020334067c21902720372066c65528921672060c37910023e5c06686b50af2254a04ac47f2b5a121c1678019100202547cb84f5019a1ad204ac2d5059e008400c838d00b600d404288010c6e025433691af22ae131c4f780df02963dea04ac63710025bcc35a84ed13de0372030c097012a030432085d4804300644008fc108ae1a04c3b4019804200d406e8801003100fe01a80dc8043038401a805b019e021c078837f0042172c03e80f10dce020c32e838d0196021489c839711462274473891121b6167c3608527007e014411f80a2807f1b9c30b80f1010619741c680cb06fe021401085cb01de00fc89c83971146227447389110d8208fc293815102b2055407380971f2d00fe01f94a700c10396308814e819f00d41bf805b01e20214043810900f6196484f404784862b4201ac42500b60214400803527721dec7b9814b28aa62ec08c8138806b033c2f085e92c9e109402d8085100204040e8824d11f200dc1528405258a62ec07281d702f216fc09c86f1098e3e5c0e1842f0d7a21d42aa80cd0e4e00d47b5900d1d623ebc771908d20ca58b40fd8b79008d00d602d8111029a4c74b16801b006a622c825811f1d4a2a5c7478e51061a246208fc17f201e39d47d841119cca05fc7b64101884a016c0428092819f109402d80852dda024e0a58f72810b021402d81010222094c0678425023e189c09896e1026a10249e78aad1ef2024c1e04131810a016c0888253019e047c313800731ae593cc3e85e1084a040440086cf0e1e04c421e929d1ef2) (q (ReplayFast.packedGroup 6 0x29a00cc025005a043403b804b005a009401880190ca201dc02e810900b10176012805d016a02543bf800308661a1c1224059821a01ec03b8117017e622c00191f3031900c603d805b00ee623a012c10d00c601dc016807b016a016c0188119012a0094037877b01b2046c0888e832c7a01641a3411b8d1a466cb6d411180ee01ec023908a81b301dc031811900de191c03d8053019a030406c8111008d046603b80b51101044608b87370bee0ac206cc06300f601dc08b8ee31f5e421484485c10e3a351456e8eeb15bd00c60168651212a04340318077022e009401880cb81ba13f2018c651212a092c086806300f601dc05a8095004a1dfc27d84fd0b9200c406c818d05c6000c21980cb06460c12016c07700f64fac02d802d21e6215a016c07700f6018c086872d27d6016c42b8651212a00b4845410d80c601ec03b8190805b0604848401980c601ec03b80b5031e0062014c0af27f1006e016802900361d4c18186dc82130a3c90d4035806a0652001d4d50005041e1188002820b00d49344103845a000a080c4d1000503fe314800281fb088400140f988d2000a07ac035138d03c654a800281df00d457940e792ae000a072c0351011038601a8c4481bf00d459640dd806a3b7206dd1450005033e01a91fc819b3e8c00140cb806a618a064c11b0005031e4d18002818b00d4a9d40c1ad8e000a05fc0350bf102ee01a96708173529400140b58ff2000a058c7a9000502be3d38002815b1fdc00140ab806a330a054c035194d029e01a8128814b00d44fb40a3806a3312050c03508e1027e01a8abe813b00d45f24099806a333204ac7c70005024601a8b7c811f00d45bf407d8f8a000a004c003212a109c209807d00c60024b70962f15ae31640078d488013000c0049095084e104c031806b18a62b4459e800f1a8501f6001806b212a104c213800900fa314c5688b3d001e17846a1407d806a000c2f09095082604a42f4807d20c608b4044907906ca2dac5d08443185501f601a80030bc242542098129011e62bc03e8443189d023e001806b212a104c213808f18a9023600182d9073d022600182cf05aa0882004c0030112002484a8427082601ac045808d16862b5c00785e11a91023601a8003001204a484a80890826022c22190e70119023e5698d45001e2cfa046c035000604a4221806b0ff230ac046808f01e62d02047c003212a109c3fc80f315aa003c2f08d46811b000c0359095084e2a7457e800f0bc22e62045c03500061fe40948c5901162dac50490d0811703cc62b86f7009e310a044c003212a104c035808901d62c4a044c035000601ac2689095084e02240048129072e0234007896b01162a72007c003006a04a42218009072e425420984270b720ecc3e8815b2572003c0138fba811b00d41cb812913162bf4045d2bb024101ae0e8806a8113002484a80890006104c2f08c4e811300d40018129088613442f08b9904fe487caa2913a810f053c21c4085829e10da004c05b0006425420980710011020e00187f93112485432a4071806a04a42218bce8013000c2f08008804f000c209842710b26224013400f800600d43fc8071029e1954007823d08b101c601a8edd0bf2087c325897900e20434216963080e300d476e87f0801301dc0019095084e2ab42098bcf1802056c3fc8071161603dc30b861b0caa0024ab78fd280fb16e40b686fd320101ee2f6800280f30f24001400780d6000c00398f680d7000c2f6806b00ef17a4001406b80da01ac03891e3006a01b409494af27b101c601a805b0f3604a45e78aad0886056c11380f7275e187c31088bd1172214445688ef21b606241ee83d902da533c03a839d06821572011d84921fe13dc00e84af261e008c028406d8d4a000a035c6151a26018e2f0800280af104c0014035800617b401a40198816006202ac02d0dfe0d1a017d03d208606048204023a1fe13dc010802f0045010e3c080a0804b009476481811d9d00860ce896702de0082012c16f02e642aa00cc0432121004e0a784348023102ca06907d02de4202001c0dd020a004c0128743000620043488019140e01ac05c938b3156020c2f185eb06b60de4008858101c205e47e780250e96248486d80bf007e208c02b401381ba041402b8055014a0094036836500260ea4041801701450096031802480db018c01281170026020c02a80570252584403e406381ba02c400187cb271901860938168809f196c02787472952248c2a49414809f1534810404383263ae201bc14f001d00ce1cb879d227d008e10697a080433fcc86285fb2185004e00186e70085000e01180030026053c010804f037600dc497843508720d3c3688853007e059cb42815902860ae47338033027e58c201bc14f0376013c01080d300261e141d183b1001e059c0df815901361b44019843730e621cc12682471cce470401b40238212004c0114055802601ea00bc017087a039421a4043800600860a780bb00420384aab40218112015401081bb009e010c3c28143086a10e4019834f0e19010e324800e8043004c01087810f061dec04f40218026010c01f81670f0a10d421c9115002609a4174843d0efa054405880bb0d1627d4010404381c2022405d801300c2003c32681f130e63c0c2ec804280c301540a4853a80ab038405880bb0026) (ReplayFast.packedGroup 6 0x1c4c05384432232292c01988ab115a227c45e951b08ee077400f400bac6e000638386fd0002002c05180d30155002e00086fd0e0e5b8404c86f30dce002c44e801b1152199c7f380a5072e52f4577807b013e008405480b1016500861e886930de616e489b815b00fe5e443e986991f9a39bc864400b9416546a000c6930fa200040058397113a44b445480232231002eb70951b04ea46bc2fb400180020e5c38387110dfa1c4c3cc86f30016019c34a82af00424b2c011912d1226546c89c827d004a504401485bd0412045409285a705f900a6a0886170b3e52bc59e85f3006d009600086f30f321c4c37e87110e0e002c011912d2a3609f40338695055e00849658397122604542cf913906b60d8c0128f070c2e08242de85f30e621b1c01b8051092a52bc5a88b4f02ca5094ad7402583f646dc193875a80471e6438987110002019c34a82af00424b2c22188bd129e11e423b91dd06c607fc1cb80232272227447385bd0be61d02011c17d03ba1f82010c443072e22ac13688ad113e24b44aa88bd2a3644e408791dd08f211dc13e81ff06c61c5c39888e90b46169c311400b88860e5c2459119006625644568617117a11dc1ad81dd1abe0ecc056875d0dca06845a78d330c2200fa000c7070dfa1bcc000800b0146031c048400badc20264a35808e80030e5c37e87130f32110c01080650002002c05b978f22c222b414488bd10e242f423b40218de61bf438380230042110c1cb87110e261e64006911925961a541578699004e082400a88bb117a227c49688d30772546c0878045051221b42ef88450c021bac0b08075093601ca00ac479002a11da011c3970e0e1c4437e87130f321bcc0118024804f3c1c00a941080475b84221807b018e2a844d78022804b110c03d8025004e51ac55289b70045009e03d844314fe008c572402580f6110c5788a870047003489b4021804236045d6946b1af90086b7080c717550076b1b86fd0de635240638b98802b07ec01d400d84da22b44aa88bd0fb211e4006847680230e5c4a6894f12aa227c45688c107725ccc965400f804e0042002c02900ee131c00881af000a01dc32880cf00c6192c01180c502260b4c8d680fb1d46430421a40058022015c01481af00fa02bc349811700ee018c3288031004203cc080800527d6032416982db05b24c3c194801d13ea1e0400790ff0cc5003e008807d01e606bc9f581f305b60b64194842f05a6194408083070c9600e402b80630106045c02882f31cce00542bd802d005e003c8278f29146641d2007c01100ae011c012811d046e04bc6a1800f18a5005600882d905b60b4c9f58015005b41347939037146641ca00ac015008e1844012c011014e015c02d80e101ca5cd40a3860f1a360aa46214015a16242cc85a907531f6082c38f4005802200840d780af00ee192c3288031007208f402b80630106045c03e8223022643fc00281e503ce0a2c0e18025002a13c488090d900bd00560088077022643fc02b811700b63f8c91482bf05e60d6417086f304ea0052012c0dd085a038a010c011006208f43288063015e01dc08b8057004243fc08980bb05a61ad435b8ea30085008601886510c9601dc01f8025005a4c3c01040258022000c01281af015e01dc3258651006200e401481e503ce070c37896f11cce1c84a33875f09fe0b3c02f8e9a804b00440d780af00ee192c32880310072092c11e80630cda49c401286b105a60afc87f8e670dc600fc278802100c203a201cc097013612dc002403180ee00a4263402d90e60082014c077022e0044b7081af0ca2199405780630c96040c01480cf004656e2014c01100fa015c057806301e202340448103035e194404190630cca088c11e824b0052560c07382bf04d257a4b8580a1010a312c016402980220234044906300b60074a6d917d23ae053c01480fd04d200b6abe813b2a0500a6008808d00ae016c33280af04ea0b2c34380290d6643fc379801581de004402b8015014e310cb4f8d20804b02bc33685c4803f1964012827b050603b400f827f072e1e74016806700d25e3c457890b0d3d00b6076802503fe0e5c1f280bd235221ac4a6894f045e227c45689dc803f07fc1cb879d0ad2533c4a6894f113e24b44569139259605f400f40258cb2110c1cb879d2c9a477489893631e0e09ec141894d03f603b444f9139236e007e1938869045d0066026964d22c244ecaac81ff00ca007a008c07900ee01ec00c80ff2dc2004402d80db01623fa40bb817500aa03541c18f9a8033018c03d8018800b00840024019816a00440bb80d702ea025405780d52f0a030c00c8f9b0392037a00cc063002201dc7f44011821a0094031807b00ee045c00c872d09fa03740088eae803301ec02d8019005a045cc6b802500c601dc018804b00b22764759907f007202fc082900f00d639d202cc05b00f600640a5811710ba0e9c05f8104809700c401680250032018c03d8077022e016c7d88fad13b202fc082885c806301ec02d8019005a189c08b98d7004a018c03b80592096012c0188fb68097006403d8077022e012c7d84059a7d6016c86782cd05a205141948f7880974fac83f8f23017e0414807817d03b62a4a018d87d13b205b434c817d2d3a02a2016c05b00f60064049402580b6006403d814b022e3dccc6b86270886))) (q (ReplayFast.packedGroup 5 0x3c053801500c602d423c9189117a22fc45c88ad102a436c00b8005003a185c32a858100364344053801f00425c94045401b814e4b9cb02801a8043029c00f80212e4a2daa010d0630182357200fcd4701822e6200ec7d92282006e3cd8c4e802f029c62a97251a89005600780a702f6110c62c8003002e315c3738c4318a6022c03b803c801f005408b800f07a20072007c077001e045c006801b224e05ecc6b812b0101006e00a801b02b6003c006812b01ee186c04095608037018c600400f82f6018c00a83d1242a001408b800f184630540ad816d1f7a032c7e6400f822e00540318005003e003c000858b006a030400d400f800a088c007969f0069003e0bd83d1242a088c00791890151003e0ad800e803f30946108c11000205b40ad8197269900560368bce801b0034036805b179e018c02d806d001a045c00a8c09003a303c5e88c0b2ac2300437b92e7129a253c48a88ad226e1db41ca86c10d862fcc29582e9010d00760388c0e802b030400684dd00ee01b408b801501be03d402d817b00c605dc08b800d00c62f3c60780712802300200ac05b00da00340bd8117014e2f3c5b08c0f00e200543ce81c106ca562c6048c070de641cc7b3866d00c60374a6d84f70171006e00d836516c1006e4fe8c06802b2f3cb088b60801f1a4c000816d1fae4d0c7e6400d814e0054006817b00da3164001800f16d6005c62b86e718a6310c045854d2331005e62c800f16d60d949ec83b31886184400b814f0f0a0ec41898036801f03340608c4318a6315c37b804e80133164001801d00362dac1b293d907661b9c6218c57007a005c30880090f06003c571811a803b3164066801b9886314c01e808a802b045c006806d18b9003600680a6801f053c0f8400da272229440b889d11520e5c1d9817b022e018c006815b226e4b2c4278185087a2d1c111800f0b42053c0e68012801f44e4452881702b606141158397113a22a489b843f02ba01fc3d188eb114e098c3b880d10b8e159434b855c801b44e444f88bb113a22a486d8d4d1a9228b49658a4b0f3a4774a678443224a51d400681570c3a17cc1a082630ab9003689c889f1176227445490db2596292c8ee94cf0886055c2b4834108ee012423c400b8dce000a000c00100da1bf462c806d00021c1c0698c568003016c00680010dfa002c04e400d80c6000402d807b155a01dc22186fd0d260034608815b02da02d407b88ef0c2e186c45e84790446195400781371f990036000805b00171c1c0698c088003029c00d80670016000432c83970e221bf43898799088600349658027002a22ec49685bd00c6007200dc001072e) (q (ReplayFast.packedGroup 4 0x29c0008d6b18aa110c6ad80091ace17dc87380c1173d001e03d80070006000451c9403014e0024083806d022e59e459991e328f24f6408e839713624b64379827f018e1d8a000c009001a003c32c8003022e01ec000852d00a62e9a000c0a70002002c89d827f01f1003e006800500f6002456880a7001604ba006c06d000a314c001806d01d64f62005c00113610026ab080032dc203ac6024005adc2000e03d8003022e2b6c00480a7000a000c006806d00162b5454e96111565003606680058012001408b800300b62ab403680a700c62b6c5688ac903a22acc4b58acd072e110c3ce80190242439c141889f122a2a7489c80c115aa0a5cc8588dd008261e4294810b143900260018ad6800b478c001c05b00da003408b817b000a635c007800d022e04ac45688bd014e000cab1808125520022007c00d001e045c0028c5d00c635341cb817b31ae04ac89b843d0006558c004c013010a053c3c281f312fe059a002c01500123164006800f014e0044a6780011ace00141fc88f302f61c3c09580631a920df40404009802a003c00680a7025a04cc0bd807700c6005c111817d030608941158009072e0044b0294cf0f3a4b2c8a09161057a1c142b488ad11ae22f423b83650e8a062c0c3801f00d216ec24b802b0ee1002600480a6802f) (ReplayFast.packedGroup 2 0x3b805b000a00040038003001203ac09740098006041c00480eb00050026053806d00f600245688c53088600448a086171a2e18440d0803e80030004005807b15a5002e08b80011ad6356c053800900da31544d886f30016031c5cf827f22c2056c0318d448017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38083 : (runProg 6 (evenMask 217) (s38083,get4 s38083 0) p38083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h84 h93 h94 h102 h106 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 (R u112 Z3306 112) 126),Z7418,(R u1 Z3 1)⟩,⟨(R u7 Z716 7),(R (R Z4475 u42 42) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1392,(R (R Z5373 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2334,Z6354,Z2334,Z2334⟩⟩,⟨⟨(R u84 Z183 84),Z3519,(R Z7736 u28 28),(R u84 Z183 84)⟩,⟨Z883,Z4682,Z883,Z883⟩,⟨Z1638,Z5504,Z1638,Z1638⟩,⟨(R (R Z2584 u52 52) u58 58),Z6782,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z3775,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1064 93),Z4932,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1818,Z5699,Z1818,Z1818⟩,⟨Z2832,(R (R Z6930 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z551,Z4062,Z551,Z551⟩,⟨(R u84 Z1220 84),Z5245,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2030,Z5811,Z2030,Z2030⟩,⟨(R u121 Z2961 121),(R (R Z7156 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,Z7469,(R u65 Z25 65)⟩,⟨Z754,(R Z4523 u102 102),Z754,Z754⟩,⟨Z1436,Z5409,Z1436,Z1436⟩,⟨Z2420,Z6450,Z2420,Z2420⟩⟩,⟨⟨Z268,Z3566,(R (R Z7789 u52 52) u116 116),Z268⟩,⟨Z907,Z4778,Z907,Z907⟩,⟨(R u1 Z1675 1),(R Z5605 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2638 u52 52),(R (R Z6816 u52 52) u116 116),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u65 Z427 65),Z3826,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1114,(R (R Z4981 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u108 Z1859 108),(R (R (R Z5716 u42 42) u102 102) u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2857,(R Z6993 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z584,Z4191,Z584,Z584⟩,⟨(R u121 Z1265 121),(R (R Z5273 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z5857,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R (R Z7213 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3415,(R (R Z7550 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R u112 Z794 112),(R (R Z4568 u42 42) u106 106),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1559,Z5453,Z1559,Z1559⟩,⟨Z2443,(R (R Z6710 u52 52) u116 116),Z2443,Z2443⟩⟩,⟨⟨(R u71 Z319 71),Z3619,Z7834,(R u71 Z319 71)⟩,⟨(R u84 Z952 84),Z4836,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1735,Z5629,Z1735,Z1735⟩,⟨(R (R Z2740 u54 54) u61 61),Z6856,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z478,Z3864,Z478,Z478⟩,⟨(R u7 Z1148 7),(R (R Z5017 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1923,(R (R Z5753 u42 42) u106 106),Z1923,Z1923⟩,⟨Z2877,Z7061,Z2877,Z2877⟩⟩,⟨⟨Z629,(R (R Z4273 u42 42) u106 106),Z629,Z629⟩,⟨Z1317,Z5302,Z1317,Z1317⟩,⟨Z2207,Z6002,Z2207,Z2207⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7266,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3454,(R Z7633 u28 28),Z88⟩,⟨(R u1 Z825 1),Z4590,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1589,Z5476,Z1589,Z1589⟩,⟨(R u57 Z2524 57),Z6735,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3689,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4875,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1787,(R (R Z5664 u42 42) u106 106),Z1787,Z1787⟩,⟨(R Z2770 u125 125),Z6895,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z515,Z3983,Z515,Z515⟩,⟨Z1191,(R (R Z5198 u42 42) u106 106),Z1191,Z1191⟩,⟨(R u7 Z1992 7),(R (R Z5777 u42 42) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2928,Z7107,Z2928,Z2928⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4331 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1366 u28 28),Z5344,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z6162 u52 52) u116 116),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3255,Z7325,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R (R Z7442 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u7 Z723 7),Z4490,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1423,(R (R Z5378 u42 42) u106 106),Z1423,Z1423⟩,⟨(R (R Z2344 u110 110) u125 125),Z6378,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z189,Z3527,(R Z7745 u28 28),Z189⟩,⟨(R Z887 u20 20),Z4711,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1652,(R Z5587 u102 102),Z1652,Z1652⟩,⟨(R Z2607 u116 116),(R (R Z6791 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z387,Z3783,Z387,Z387⟩,⟨Z1077,Z4940,Z1077,Z1077⟩,⟨Z1831,Z5703,Z1831,Z1831⟩,⟨Z2837,Z6939,Z2837,Z2837⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4079 u102 102),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1224,Z5252,Z1224,Z1224⟩,⟨Z2049,Z5824,Z2049,Z2049⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7170 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R Z7502 u28 28),(R u65 Z29 65)⟩,⟨Z772,(R Z4546 u102 102),Z772,Z772⟩,⟨Z1443,(R (R Z5433 u42 42) u106 106),Z1443,Z1443⟩,⟨(R Z2426 u48 48),Z6530,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z287,Z3572,Z7800,Z287⟩,⟨Z915,Z4783,Z915,Z915⟩,⟨(R u65 Z1694 65),(R (R Z5609 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6831,Z2656,Z2656⟩⟩,⟨⟨Z436,Z3830,Z436,Z436⟩,⟨(R Z1123 u94 94),(R (R Z4992 u42 42) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1877,(R Z5724 u102 102),Z1877,Z1877⟩,⟨Z2862,(R (R Z7014 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4215 u42 42) u106 106),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5277,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2102 57),Z5861,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3047 121),Z7231,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3427,(R Z7592 u28 28),(R u1 Z45 1)⟩,⟨Z798,(R (R Z4572 u42 42) u106 106),Z798,Z798⟩,⟨Z1571,(R Z5458 u102 102),Z1571,Z1571⟩,⟨(R u112 (R u108 Z2486 108) 112),Z6717,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩⟩,⟨⟨(R u71 Z324 71),Z3642,(R (R Z7852 u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R u84 Z997 84),(R (R (R Z4849 u42 42) u102 102) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5642,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2745 u61 61),(R (R Z6861 u52 52) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z488 u106 106),Z3880,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u71 Z1163 71),Z5021,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z1929 46),(R (R Z5758 u42 42) u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7071,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z637 93),Z4284,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1337 u94 94),Z5310,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2214 u44 44),Z6050,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3200 126),Z7273,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3471,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u93 Z1594 93),Z5482,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2541 121),Z6741,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3706,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1023,Z4893,Z1023,Z1023⟩,⟨Z1794,(R (R Z5669 u42 42) u106 106),Z1794,Z1794⟩,⟨(R u126 Z2807 126),Z6905,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z525,(R Z4007 u102 102),Z525,Z525⟩,⟨Z1202,Z5210,Z1202,Z1202⟩,⟨(R u7 Z1997 7),(R (R Z5781 u42 42) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z7128 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z683,Z4359,Z683,Z683⟩,⟨Z1373,(R (R Z5353 u42 42) u106 106),Z1373,Z1373⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6214,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨(R Z3259 u125 125),(R (R Z7351 u52 52) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,(R Z7448 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z739 71),Z4506,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1428 84),Z5387,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6402,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3534,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z897,(R Z4740 u102 102),Z897,Z897⟩,⟨(R Z1656 u94 94),Z5593,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2612 u116 116),Z6803,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3789,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4951,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5707,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2842,Z6958,Z2842,Z2842⟩⟩,⟨⟨Z575,(R (R Z4084 u42 42) u106 106),Z575,Z575⟩,⟨Z1228,(R Z5260 u102 102),Z1228,Z1228⟩,⟨Z2062,Z5828,Z2062,Z2062⟩,⟨(R u57 Z3019 57),(R Z7192 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,(R Z7523 u28 28),(R u65 Z33 65)⟩,⟨(R Z781 u48 48),(R (R Z4555 u42 42) u106 106),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨(R u93 Z1490 93),Z5441,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u112 Z2431 112),Z6598,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z296 u102 102),Z3579,(R (R Z7810 u52 52) u116 116),(R Z296 u102 102)⟩,⟨Z935,Z4798,Z935,Z935⟩,⟨(R u65 Z1701 65),(R (R Z5614 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),(R Z6840 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z452,Z3841,Z452,Z452⟩,⟨(R Z1128 u94 94),Z5000,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1908,(R Z5729 u102 102),Z1908,Z1908⟩,⟨Z2866,(R (R Z7036 u52 52) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u108 Z592 108),Z4230,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5284,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2125 121),Z5866,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3057 121),(R Z7250 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,Z7612,(R u65 Z65 65)⟩,⟨(R u112 Z802 112),(R (R Z4577 u42 42) u106 106),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R u93 Z1580 93),(R (R Z5465 u42 42) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z6721 u28 28),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩⟩,⟨⟨(R u71 Z328 71),Z3651,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1002 84),(R (R Z4862 u42 42) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5650,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2755,Z6869,Z2755,Z2755⟩⟩,⟨⟨(R Z492 u106 106),Z3884,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u71 Z1171 71),Z5044,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z1939 46),(R (R Z5763 u42 42) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2908,Z7077,Z2908,Z2908⟩⟩,⟨⟨Z652,Z4306,Z652,Z652⟩,⟨Z1341,Z5318,Z1341,Z1341⟩,⟨(R u108 Z2220 108),Z6066,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3211,Z7278,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3491,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z856 65),Z4628,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1604,Z5486,Z1604,Z1604⟩,⟨(R u121 Z2548 121),(R Z6754 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3722,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1049 u29 29),Z4898,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1803,Z5684,Z1803,Z1803⟩,⟨(R Z2821 u102 102),Z6911,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z540,(R (R Z4012 u42 42) u106 106),Z540,Z540⟩,⟨(R Z1208 u20 20),Z5220,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2013 71),(R (R Z5785 u42 42) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7134 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4431 u42 42) u106 106),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1378,Z5362,Z1378,Z1378⟩,⟨Z2295,Z6242,Z2295,Z2295⟩,⟨(R u126 Z3292 126),(R (R Z7381 u52 52) u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,Z7461,(R u65 Z21 65)⟩,⟨(R u71 Z746 71),(R (R (R Z4515 u42 42) u102 102) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1432,Z5392,Z1432,Z1432⟩,⟨Z2412,Z6430,Z2412,Z2412⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3548,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z903 84),Z4772,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1666 1),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6811,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),Z3806,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1105,Z4964,Z1105,Z1105⟩,⟨(R u108 Z1849 108),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2853,(R (R Z6980 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u108 Z579 108),Z4111,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u57 Z1244 57),(R (R Z5268 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2075,Z5835,Z2075,Z2075⟩,⟨(R u57 Z3029 57),Z7203,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,Z7539,(R u1 Z37 1)⟩,⟨Z785,(R (R Z4560 u42 42) u106 106),Z785,Z785⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5449,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u112 Z2435 112),(R (R Z6666 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u7 Z304 7),Z3614,(R (R Z7825 u52 52) u116 116),(R u7 Z304 7)⟩,⟨(R u84 Z945 84),Z4811,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1712,Z5619,Z1712,Z1712⟩,⟨(R Z2664 u116 116),(R (R (R Z6846 u28 28) u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z467,Z3860,Z467,Z467⟩,⟨(R u7 Z1139 7),(R (R Z5012 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1919 u102 102),(R Z5743 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2873,Z7048,Z2873,Z2873⟩⟩,⟨⟨Z621,Z4246,Z621,Z621⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5289,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨Z3069,(R Z7256 u28 28),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3445,Z7620,(R u65 Z69 65)⟩,⟨(R u1 Z814 1),(R (R Z4583 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1584,(R (R Z5470 u42 42) u106 106),Z1584,Z1584⟩,⟨(R u57 Z2509 57),Z6726,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3661,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1010 84),(R (R Z4866 u42 42) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1771,(R Z5660 u102 102),Z1771,Z1771⟩,⟨Z2764,(R (R Z6883 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z500,(R (R Z3935 u42 42) u106 106),Z500,Z500⟩,⟨Z1177,Z5052,Z1177,Z1177⟩,⟨(R u7 Z1984 7),(R (R Z5767 u42 42) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2924,(R (R Z7093 u52 52) u116 116),Z2924,Z2924⟩⟩,⟨⟨(R u46 Z659 46),Z4323,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1362 u28 28),Z5326,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2228,Z6114,Z2228,Z2228⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7297 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z163,Z3503,(R (R Z7725 u52 52) u116 116),Z163⟩,⟨Z871,Z4640,Z871,Z871⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5497,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R (R Z6762 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z364 71),Z3754,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1056,Z4925,Z1056,Z1056⟩,⟨Z1814,Z5695,Z1814,Z1814⟩,⟨Z2828,(R Z6922 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z545,Z4038,Z545,Z545⟩,⟨(R u84 Z1213 84),Z5238,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2021 71),Z5792,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z7147,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4461,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1388,(R Z5368 u102 102),Z1388,Z1388⟩,⟨Z2306,Z6318,Z2306,Z2306⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7412,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,Z7420,(R u1 Z4 1)⟩,⟨(R u7 Z719 7),(R (R Z4476 u42 42) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1393,(R (R Z5374 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2336,Z6358,Z2336,Z2336⟩⟩,⟨⟨(R u84 Z184 84),Z3521,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u84 Z184 84)⟩,⟨Z884,Z4683,Z884,Z884⟩,⟨Z1640,Z5506,Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6783 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z3776,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1067 93),Z4933,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1819,Z5700,Z1819,Z1819⟩,⟨Z2833,Z6931,Z2833,Z2833⟩⟩,⟨⟨Z557,Z4063,Z557,Z557⟩,⟨(R u84 Z1221 84),(R Z5247 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2036,Z5814,Z2036,Z2036⟩,⟨(R u121 Z2962 121),Z7158,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3355,(R (R Z7472 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z758,(R Z4531 u102 102),Z758,Z758⟩,⟨(R u84 Z1437 84),Z5411,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2423 u48 48),(R (R Z6486 u52 52) u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z269,Z3568,Z7790,Z269⟩,⟨Z908,Z4780,Z908,Z908⟩,⟨(R u1 Z1677 1),(R Z5606 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2651,Z6818,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z428 65),Z3827,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1115,Z4986,Z1115,Z1115⟩,⟨(R u108 Z1862 108),(R Z5717 u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2858,(R Z6994 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u108 Z585 108),Z4194,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5274 u42 42) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u57 Z2097 57),Z5858,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),(R Z7217 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R (R Z7559 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z795,(R (R Z4569 u42 42) u106 106),Z795,Z795⟩,⟨Z1560,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1560,Z1560⟩,⟨Z2444,Z6713,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z320 71),Z3620,(R (R Z7835 u52 52) u116 116),(R u71 Z320 71)⟩,⟨Z958,(R (R Z4839 u42 42) u106 106),Z958,Z958⟩,⟨Z1741,Z5639,Z1741,Z1741⟩,⟨(R (R Z2741 u54 54) u61 61),Z6857,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,⟨(R u7 Z1149 7),(R (R Z5018 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1925,(R (R Z5755 u42 42) u106 106),Z1925,Z1925⟩,⟨Z2878,Z7063,Z2878,Z2878⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4274 u42 42) u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1322,Z5305,Z1322,Z1322⟩,⟨(R Z2210 u44 44),(R (R Z6022 u52 52) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7267,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3458,(R (R Z7641 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z827 1),Z4598,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u93 Z1590 93),Z5478,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2525 57),Z6737,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3691,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4881,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1788,(R (R Z5666 u42 42) u106 106),Z1788,Z1788⟩,⟨(R Z2771 u125 125),Z6896,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z518,Z3986,Z518,Z518⟩,⟨Z1196,Z5200,Z1196,Z1196⟩,⟨(R u7 Z1993 7),(R (R Z5778 u42 42) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2929 u116 116),(R Z7108 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4332 u42 42) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1368,Z5347,Z1368,Z1368⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6182,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3256,Z7329,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3323,(R Z7444 u28 28),(R u1 Z10 1)⟩,⟨(R u7 Z725 7),Z4501,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1424,(R (R Z5379 u42 42) u106 106),Z1424,Z1424⟩,⟨(R (R Z2345 u110 110) u125 125),Z6390,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z194,Z3528,(R (R (R Z7746 u28 28) u52 52) u116 116),Z194⟩,⟨(R u84 Z891 84),Z4719,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1653 u94 94),(R (R Z5588 u42 42) u106 106),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2608 u116 116),Z6794,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3784,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1079,(R (R Z4942 u42 42) u106 106),Z1079,Z1079⟩,⟨(R (R Z1839 u44 44) u52 52),Z5704,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2838,Z6941,Z2838,Z2838⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4081 u42 42) u106 106),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1225 84),Z5256,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2052 u48 48),Z5825,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7172 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R (R Z7510 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z775,(R Z4551 u102 102),Z775,Z775⟩,⟨(R u93 Z1484 93),Z5434,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u112 Z2428 112),(R Z6538 u28 28),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z290,Z3574,(R (R Z7801 u52 52) u116 116),Z290⟩,⟨Z917,Z4786,Z917,Z917⟩,⟨(R u65 Z1695 65),(R (R Z5611 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6833,Z2657,Z2657⟩⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,⟨(R Z1124 u94 94),Z4997,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1879,(R Z5726 u102 102),Z1879,Z1879⟩,⟨Z2863,(R (R Z7020 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z589,Z4218,Z589,Z589⟩,⟨(R u121 Z1276 121),Z5279,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2105 u42 42),Z5862,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z3048 121),Z7241,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3428,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u112 Z799 112),(R (R Z4574 u42 42) u106 106),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1572,(R Z5460 u102 102),Z1572,Z1572⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6718,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩⟩,⟨⟨(R u71 Z325 71),Z3644,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z998 84),(R Z4857 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1761 u102 102),Z5645,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2746,Z6863,Z2746,Z2746⟩⟩,⟨⟨(R Z489 u106 106),Z3881,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u71 Z1165 71),Z5030,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1931,(R (R Z5759 u42 42) u106 106),Z1931,Z1931⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7072 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4289,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1338,Z5312,Z1338,Z1338⟩,⟨(R u108 Z2216 108),Z6054,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3201 126),Z7275,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3472,(R (R Z7665 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z851 65),Z4618,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u93 Z1595 93),Z5483,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2542 121),Z6743,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3716,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1030,Z4895,Z1030,Z1030⟩,⟨Z1797,(R (R Z5670 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u126 Z2809 126),Z6906,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z529,(R (R Z4009 u42 42) u106 106),Z529,Z529⟩,⟨(R Z1203 u20 20),(R (R Z5212 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z5782 u42 42) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z7129 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z689,(R Z4427 u102 102),Z689,Z689⟩,⟨Z1374,Z5355,Z1374,Z1374⟩,⟨(R u112 (R u108 Z2286 108) 112),(R (R Z6226 u52 52) u116 116),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨(R Z3260 u125 125),(R Z7354 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R Z7450 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),Z4510,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1429 84),Z5388,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6414,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3545,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z899,(R (R Z4741 u42 42) u106 106),Z899,Z899⟩,⟨(R Z1658 u94 94),Z5594,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2613,(R (R Z6804 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z401 1),Z3801,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4956 u42 42) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1845,(R (R (R Z5708 u42 42) u102 102) u106 106),Z1845,Z1845⟩,⟨Z2843,Z6964,Z2843,Z2843⟩⟩,⟨⟨(R u108 Z576 108),Z4092,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1232,(R Z5263 u102 102),Z1232,Z1232⟩,⟨(R u112 Z2064 112),Z5829,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3020 57),Z7195,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R Z7524 u28 28),(R u65 Z34 65)⟩,⟨(R Z782 u48 48),(R (R Z4556 u42 42) u106 106),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5443 u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u112 Z2432 112),Z6602,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z297 u102 102),Z3610,(R (R Z7815 u52 52) u116 116),(R Z297 u102 102)⟩,⟨(R Z938 u20 20),(R (R Z4803 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1703 65),(R (R Z5615 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),(R Z6841 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z454,Z3854,Z454,Z454⟩,⟨(R u7 Z1132 7),(R (R (R Z5002 u42 42) u102 102) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,(R Z5739 u102 102),Z1909,Z1909⟩,⟨Z2868,Z7042,Z2868,Z2868⟩⟩,⟨⟨Z593,Z4231,Z593,Z593⟩,⟨Z1288,Z5286,Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z5868,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),(R Z7252 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,Z7613,(R u65 Z66 65)⟩,⟨(R u112 Z803 112),(R (R Z4578 u42 42) u106 106),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u93 Z1581 93),(R (R Z5467 u42 42) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6723,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩⟩,⟨⟨(R u71 Z329 71),Z3654,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1004 84),(R (R Z4863 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1765,Z5652,Z1765,Z1765⟩,⟨Z2757,(R (R Z6872 u52 52) u116 116),Z2757,Z2757⟩⟩,⟨⟨Z493,Z3885,Z493,Z493⟩,⟨(R u71 Z1172 71),Z5046,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z1942 46),(R (R Z5764 u42 42) u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2913,(R (R Z7080 u52 52) u116 116),Z2913,Z2913⟩⟩,⟨⟨Z653,Z4308,Z653,Z653⟩,⟨Z1355,Z5319,Z1355,Z1355⟩,⟨(R u108 Z2222 108),(R (R Z6094 u52 52) u116 116),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3231,(R (R Z7285 u52 52) u116 116),Z3231,Z3231⟩⟩⟩,⟨⟨⟨Z141,Z3498,(R (R Z7703 u52 52) u116 116),Z141⟩,⟨Z859,Z4635,Z859,Z859⟩,⟨Z1606,Z5494,Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z6756,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3724,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1051 93),Z4899,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1805,Z5685,Z1805,Z1805⟩,⟨Z2825,Z6912,Z2825,Z2825⟩⟩,⟨⟨Z541,Z4014,Z541,Z541⟩,⟨(R u84 Z1209 84),Z5221,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),(R (R Z5786 u42 42) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4432 u42 42) u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1379,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1379,Z1379⟩,⟨(R u46 Z2296 46),(R (R Z6286 u52 52) u116 116),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u126 (R u112 Z3293 112) 126),(R (R Z7390 u52 52) u116 116),(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,Z7463,(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R (R (R Z4516 u42 42) u102 102) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1433,Z5394,Z1433,Z1433⟩,⟨Z2413,Z6438,Z2413,Z2413⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3550,(R (R Z7774 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z904 84),(R Z4773 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1668 1),(R Z5599 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2634 u52 52),Z6812,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z421 65),Z3809,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1108,Z4965,Z1108,Z1108⟩,⟨(R u108 Z1853 108),(R (R (R Z5713 u42 42) u102 102) u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2854,(R Z6982 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u108 Z581 108),Z4114,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u57 Z1245 57),(R (R Z5269 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2076 112),Z5853,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3030 57),Z7204,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,Z7541,(R u1 Z38 1)⟩,⟨Z787,(R (R Z4565 u42 42) u106 106),Z787,Z787⟩,⟨(R (R u93 Z1499 93) u125 125),Z5450,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u112 Z2437 112),(R (R Z6682 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u7 Z316 7),Z3615,(R (R Z7830 u52 52) u116 116),(R u7 Z316 7)⟩,⟨(R u84 Z947 84),(R (R Z4828 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1718,Z5624,Z1718,Z1718⟩,⟨Z2665,(R Z6847 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z469,Z3861,Z469,Z469⟩,⟨(R u7 Z1141 7),(R (R Z5013 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1920 u102 102),(R Z5745 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2874,(R (R Z7051 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R Z625 u29 29),Z4251,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5290,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2200,Z5958,Z2200,Z2200⟩,⟨Z3071,Z7260,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3446,Z7624,(R u65 Z70 65)⟩,⟨(R u1 Z817 1),(R (R Z4584 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1585,(R (R Z5471 u42 42) u106 106),Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R (R Z6729 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3663,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1013 84),(R (R Z4867 u42 42) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1773,(R Z5661 u102 102),Z1773,Z1773⟩,⟨(R Z2766 u125 125),(R Z6891 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z503,Z3939,Z503,Z503⟩,⟨Z1182,Z5054,Z1182,Z1182⟩,⟨(R u7 Z1986 7),(R (R Z5774 u42 42) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2925 u116 116),Z7100,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z663,(R Z4326 u102 102),Z663,Z663⟩,⟨(R Z1363 u28 28),Z5340,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R (R Z3235 u61 61) u64 64),Z7299,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3505,(R (R Z7732 u52 52) u116 116),(R Z164 u20 20)⟩,⟨Z873,Z4644,Z873,Z873⟩,⟨(R (R Z1631 u28 28) u64 64),Z5498,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2570,Z6764,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z365 71),Z3756,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1058 93),(R Z4926 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1815,Z5696,Z1815,Z1815⟩,⟨Z2829,Z6924,Z2829,Z2829⟩⟩,⟨⟨Z546,Z4042,Z546,Z546⟩,⟨(R u84 Z1215 84),Z5239,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2022 71),Z5803,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),(R (R Z7150 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4463,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1389,(R Z5370 u102 102),Z1389,Z1389⟩,⟨Z2310,Z6330,Z2310,Z2310⟩,⟨(R u126 Z3303 126),(R Z7413 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R (R Z7421 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u7 Z720 7),Z4478,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1421,(R (R Z5376 u42 42) u106 106),Z1421,Z1421⟩,⟨Z2339,Z6366,Z2339,Z2339⟩⟩,⟨⟨(R u84 Z186 84),Z3522,(R Z7741 u28 28),(R u84 Z186 84)⟩,⟨(R Z885 u20 20),Z4691,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1641,Z5507,Z1641,Z1641⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6786,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z3778,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1072,Z4935,Z1072,Z1072⟩,⟨Z1822,Z5701,Z1822,Z1822⟩,⟨Z2834,(R Z6936 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4071,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1222,(R (R Z5248 u42 42) u106 106),Z1222,Z1222⟩,⟨Z2042,Z5816,Z2042,Z2042⟩,⟨(R u121 Z2963 121),(R (R Z7161 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,(R (R Z7481 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z764,(R Z4539 u102 102),Z764,Z764⟩,⟨(R u84 Z1438 84),Z5416,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2424 u48 48),Z6514,(R Z2424 u48 48),(R Z2424 u48 48)⟩⟩,⟨⟨Z270,Z3569,Z7795,Z270⟩,⟨Z909,Z4781,Z909,Z909⟩,⟨(R u65 Z1689 65),(R Z5607 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,(R Z6819 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z430 65),Z3828,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1118,Z4988,Z1118,Z1118⟩,⟨(R Z1867 u116 116),(R Z5721 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2859,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z586,(R Z4211 u102 102),Z586,Z586⟩,⟨(R u121 Z1270 121),(R (R Z5275 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),Z5859,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3045 121),(R (R Z7225 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3422,(R (R Z7566 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z796,(R (R Z4570 u42 42) u106 106),Z796,Z796⟩,⟨Z1562,(R Z5455 u102 102),Z1562,Z1562⟩,⟨Z2453,Z6715,Z2453,Z2453⟩⟩,⟨⟨(R u71 Z321 71),Z3632,(R (R Z7846 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z961,Z4847,Z961,Z961⟩,⟨Z1754,Z5640,Z1754,Z1754⟩,⟨(R (R Z2743 u54 54) u61 61),Z6858,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z483,Z3868,Z483,Z483⟩,⟨(R u71 Z1158 71),(R (R Z5019 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z1926 46),(R (R Z5756 u42 42) u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2888,(R (R Z7066 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z632,(R (R Z4275 u42 42) u106 106),Z632,Z632⟩,⟨Z1328,Z5306,Z1328,Z1328⟩,⟨(R Z2212 u44 44),Z6034,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3116 108),Z7269,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3469,(R Z7644 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z840 65),Z4602,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u93 Z1591 93),Z5479,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2535 121),(R Z6738 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3696,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4891,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1791,(R (R Z5667 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u126 Z2800 126),(R (R Z6899 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z519,Z3990,Z519,Z519⟩,⟨Z1197,Z5206,Z1197,Z1197⟩,⟨(R u7 Z1995 7),(R (R Z5779 u42 42) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2930 u116 116),(R Z7118 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z679,Z4334,Z679,Z679⟩,⟨Z1370,Z5349,Z1370,Z1370⟩,⟨(R u108 Z2277 108),Z6202,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3257,Z7335,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R Z7445 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z733 71),Z4502,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1425 84),(R (R Z5380 u42 42) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6394 u52 52) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3530,(R Z7747 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z892 84),Z4729,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1654 u94 94),Z5590,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2610 u116 116),Z6795,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3786,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1082,Z4946,Z1082,Z1082⟩,⟨(R (R Z1842 u44 44) u52 52),Z5705,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2839,(R Z6949 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z573,(R (R Z4082 u42 42) u106 106),Z573,Z573⟩,⟨(R u84 Z1226 84),Z5257,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2055 u48 48),Z5826,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7181,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R Z7512 u28 28),(R u65 Z31 65)⟩,⟨Z779,(R (R Z4553 u42 42) u106 106),Z779,Z779⟩,⟨(R u93 Z1485 93),Z5435,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u112 Z2429 112),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z294,Z3575,(R (R Z7806 u52 52) u116 116),Z294⟩,⟨Z928,(R (R Z4789 u42 42) u106 106),Z928,Z928⟩,⟨(R u65 Z1698 65),(R (R Z5612 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R (R Z6837 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨Z443,Z3835,Z443,Z443⟩,⟨(R Z1126 u94 94),Z4998,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1893,(R Z5727 u102 102),Z1893,Z1893⟩,⟨Z2864,(R (R Z7025 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u108 Z590 108),Z4221,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u121 Z1277 121),Z5282,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),Z5864,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3055 121),(R Z7248 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3430,(R (R Z7603 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R u112 Z800 112),(R (R Z4575 u42 42) u106 106),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R Z1574 u29 29),(R Z5462 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u112 Z2490 112),Z6719,(R u112 Z2490 112),(R u112 Z2490 112)⟩⟩,⟨⟨(R u71 Z326 71),Z3645,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z999 84),(R (R Z4859 u42 42) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1762 u106 106),Z5647,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2748,Z6864,Z2748,Z2748⟩⟩,⟨⟨(R Z490 u106 106),Z3882,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u71 Z1167 71),Z5033,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z1935 46),(R (R Z5760 u42 42) u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7074,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4291,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1339 u94 94),Z5315,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 Z2217 108),Z6058,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3204 126),(R (R Z7276 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3488,(R (R Z7676 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z853 65),Z4625,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1597,Z5484,Z1597,Z1597⟩,⟨(R u121 Z2544 121),(R (R Z6746 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3718,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1044 u29 29),Z4896,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1799,(R (R Z5671 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u126 Z2813 126),Z6909,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z535,(R (R Z4010 u42 42) u106 106),Z535,Z535⟩,⟨(R Z1205 u20 20),Z5214,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2010 71),(R (R Z5783 u42 42) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),(R Z7130 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4429 u42 42) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1375,Z5358,Z1375,Z1375⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6230,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R Z3261 u125 125),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R (R (R Z4513 u42 42) u102 102) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1430,Z5389,Z1430,Z1430⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6418,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3546,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z901 84),Z4749,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1659,Z5595,Z1659,Z1659⟩,⟨Z2626,(R Z6808 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z402 1),Z3803,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4960,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z1846 108),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2850,Z6968,Z2850,Z2850⟩⟩,⟨⟨Z577,Z4099,Z577,Z577⟩,⟨Z1235,(R Z5266 u102 102),Z1235,Z1235⟩,⟨(R u112 Z2073 112),Z5832,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3021 57),Z7197,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z35,Z3384,(R (R (R Z7529 u28 28) u52 52) u116 116),Z35⟩,⟨(R Z783 u48 48),(R (R Z4558 u42 42) u106 106),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5444 u42 42) u106 106),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u112 Z2433 112),(R (R Z6622 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z298 u102 102),Z3611,(R (R Z7817 u52 52) u116 116),(R Z298 u102 102)⟩,⟨(R Z940 u20 20),Z4807,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1704 65),(R (R Z5616 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u116 116),(R Z6843 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z462 u42 42),Z3858,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1135 7),(R Z5006 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,(R Z5741 u102 102),Z1911,Z1911⟩,⟨Z2869,(R Z7043 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z599,Z4239,Z599,Z599⟩,⟨Z1296,Z5287,Z1296,Z1296⟩,⟨(R u121 Z2128 121),Z5869,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z7254 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3441,Z7615,(R u65 Z67 65)⟩,⟨(R u112 Z804 112),(R (R Z4579 u42 42) u106 106),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u93 Z1582 93),(R (R Z5468 u42 42) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6724,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩⟩,⟨⟨(R u71 Z330 71),Z3656,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1007 84),(R (R Z4864 u42 42) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1767,(R (R (R Z5653 u42 42) u102 102) u106 106),Z1767,Z1767⟩,⟨Z2758,(R (R Z6876 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z497,Z3886,Z497,Z497⟩,⟨(R u71 Z1174 71),Z5048,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,(R (R Z5765 u42 42) u106 106),Z1977,Z1977⟩,⟨Z2914,Z7083,Z2914,Z2914⟩⟩,⟨⟨Z654,Z4321,Z654,Z654⟩,⟨Z1358,Z5321,Z1358,Z1358⟩,⟨(R u108 Z2223 108),Z6102,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7290 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3500,(R (R Z7710 u52 52) u116 116),Z159⟩,⟨Z864,Z4636,Z864,Z864⟩,⟨Z1614,Z5495,Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z6757,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3735,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1053,Z4901,Z1053,Z1053⟩,⟨Z1808,Z5693,Z1808,Z1808⟩,⟨Z2826,(R (R Z6915 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨Z543,Z4025,Z543,Z543⟩,⟨Z1210,Z5235,Z1210,Z1210⟩,⟨(R u71 Z2018 71),(R (R Z5787 u42 42) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z7145,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4434,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1384,(R Z5365 u102 102),Z1384,Z1384⟩,⟨(R u46 Z2297 46),Z6294,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 Z3294 126),Z7398,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z7465,(R u65 Z23 65)⟩,⟨(R u71 Z749 71),(R Z4518 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1434 84),Z5396,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2415,(R (R Z6442 u52 52) u116 116),Z2415,Z2415⟩⟩,⟨⟨Z247,Z3563,(R (R Z7780 u52 52) u116 116),Z247⟩,⟨(R u84 Z905 84),(R (R Z4774 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1672 1),(R Z5600 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),Z6813,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z422 65),Z3823,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1109,Z4979,Z1109,Z1109⟩,⟨(R u108 Z1855 108),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2855,(R (R Z6990 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u108 Z582 108),Z4116,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u57 Z1250 57),(R (R Z5271 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2079 u102 102),Z5855,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3031 57),Z7208,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,(R (R Z7544 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u112 Z788 112),(R (R Z4566 u42 42) u106 106),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1553,Z5451,Z1553,Z1553⟩,⟨Z2439,(R (R Z6702 u52 52) u116 116),Z2439,Z2439⟩⟩,⟨⟨(R u7 Z317 7),Z3616,Z7831,(R u7 Z317 7)⟩,⟨(R u84 Z948 84),Z4832,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1724,Z5626,Z1724,Z1724⟩,⟨Z2719,(R (R Z6854 u52 52) u116 116),Z2719,Z2719⟩⟩,⟨⟨Z472,Z3862,Z472,Z472⟩,⟨(R u7 Z1145 7),(R (R Z5015 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1921 u102 102),(R Z5750 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2875,(R Z7058 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z626,Z4265,Z626,Z626⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5299,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2202,Z5974,Z2202,Z2202⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7263 u52 52) u116 116),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3449,(R (R Z7625 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R u1 Z821 1),(R (R Z4586 u42 42) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1586,(R (R Z5472 u42 42) u106 106),Z1586,Z1586⟩,⟨(R u57 Z2518 57),Z6732,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,⟨(R u84 Z1017 84),Z4870,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1779,(R Z5662 u102 102),Z1779,Z1779⟩,⟨(R Z2767 u125 125),Z6893,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z512,Z3955,Z512,Z512⟩,⟨Z1184,Z5055,Z1184,Z1184⟩,⟨(R u7 Z1987 7),(R (R Z5775 u42 42) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2926 u116 116),Z7104,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4329 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1364 u28 28),(R (R Z5342 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨(R Z3237 u61 61),Z7300,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3506,(R Z7733 u28 28),(R Z165 u20 20)⟩,⟨Z881,Z4679,Z881,Z881⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5501,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6777 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z3757,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1060 93),(R (R Z4927 u42 42) u106 106),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1816,Z5697,Z1816,Z1816⟩,⟨Z2830,Z6925,Z2830,Z2830⟩⟩,⟨⟨Z547,Z4046,Z547,Z547⟩,⟨Z1217,Z5241,Z1217,Z1217⟩,⟨(R u71 Z2023 71),Z5804,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z7153,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4469 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1390,(R Z5371 u102 102),Z1390,Z1390⟩,⟨(R Z2321 u61 61),(R (R Z6342 u52 52) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 (R u112 Z3304 112) 126),Z7416,(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,Z7422,(R u1 Z6 1)⟩,⟨(R u7 Z722 7),Z4483,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1422 84),(R (R Z5377 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6370,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u84 Z187 84),Z3524,(R Z7743 u28 28),(R u84 Z187 84)⟩,⟨(R Z886 u20 20),Z4709,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1649,Z5508,Z1649,Z1649⟩,⟨Z2605,Z6788,Z2605,Z2605⟩⟩,⟨⟨Z386,Z3780,Z386,Z386⟩,⟨Z1076,Z4936,Z1076,Z1076⟩,⟨Z1825,Z5702,Z1825,Z1825⟩,⟨Z2836,Z6938,Z2836,Z2836⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4075,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1223,Z5249,Z1223,Z1223⟩,⟨Z2046,Z5823,Z2046,Z2046⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7165 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R (R Z7488 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z770,(R Z4543 u102 102),Z770,Z770⟩,⟨(R u84 Z1440 84),Z5417,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2425 u48 48),(R (R Z6526 u52 52) u116 116),(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨Z284,Z3570,(R (R Z7796 u52 52) u116 116),Z284⟩,⟨Z910,Z4782,Z910,Z910⟩,⟨(R u65 Z1692 65),(R (R Z5608 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R (R Z6827 u52 52) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z431 65),Z3829,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1121,Z4990,Z1121,Z1121⟩,⟨Z1871,(R Z5723 u102 102),Z1871,Z1871⟩,⟨Z2860,(R (R Z7007 u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4213 u42 42) u106 106),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u121 Z1271 121),(R (R Z5276 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z5860,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z7227,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3425,(R (R Z7576 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u112 Z797 112),(R (R Z4571 u42 42) u106 106),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1563,(R Z5456 u102 102),Z1563,Z1563⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6716,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩⟩,⟨⟨(R u71 Z322 71),Z3635,(R (R Z7848 u52 52) u116 116),(R u71 Z322 71)⟩,⟨Z969,Z4848,Z969,Z969⟩,⟨(R (R Z1759 u102 102) u106 106),Z5641,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6860,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z487,Z3875,Z487,Z487⟩,⟨(R u71 Z1161 71),(R (R Z5020 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1928,(R (R Z5757 u42 42) u106 106),Z1928,Z1928⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7069,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4276 u42 42) u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1336 u94 94),Z5308,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2213 u44 44),Z6046,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3119 u116 116),(R (R Z7270 u52 52) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R Z7645 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),Z4610,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u93 Z1592 93),Z5480,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2538 121),Z6740,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3703,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4892,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1792,(R (R Z5668 u42 42) u106 106),Z1792,Z1792⟩,⟨(R u126 Z2803 126),Z6903,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z522,(R Z4006 u102 102),Z522,Z522⟩,⟨Z1198,Z5207,Z1198,Z1198⟩,⟨(R u7 Z1996 7),(R (R Z5780 u42 42) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R (R Z7126 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z680,Z4347,Z680,Z680⟩,⟨Z1372,(R Z5352 u102 102),Z1372,Z1372⟩,⟨(R u108 Z2278 108),Z6206,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3258 u125 125),Z7338,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3326,(R Z7446 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z736 71),Z4503,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1427,(R (R Z5381 u42 42) u106 106),Z1427,Z1427⟩,⟨(R Z2347 u125 125),Z6398,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3531,(R Z7749 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z894 84),Z4731,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1655 u94 94),Z5592,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2611,(R Z6796 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z396 1),Z3787,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1088,Z4947,Z1088,Z1088⟩,⟨(R (R Z1843 u44 44) u52 52),Z5706,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2840,(R (R Z6957 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z574,(R (R Z4083 u42 42) u106 106),Z574,Z574⟩,⟨(R u84 Z1227 84),(R (R (R Z5258 u42 42) u102 102) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u112 Z2061 112),Z5827,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,Z7191,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R (R Z7520 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R Z780 u48 48),(R (R Z4554 u42 42) u106 106),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u93 Z1487 93),Z5437,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 Z2430 112),(R (R Z6594 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z295 u102 102),Z3577,Z7809,(R Z295 u102 102)⟩,⟨Z932,Z4794,Z932,Z932⟩,⟨(R u65 Z1700 65),(R (R Z5613 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6839 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z446,Z3837,Z446,Z446⟩,⟨(R Z1127 u94 94),Z4999,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1894,(R Z5728 u102 102),Z1894,Z1894⟩,⟨Z2865,(R (R Z7029 u52 52) u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u108 Z591 108),Z4229,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5283,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2123 121),Z5865,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3056 121),(R Z7249 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R (R Z7610 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z801,(R (R Z4576 u42 42) u106 106),Z801,Z801⟩,⟨(R Z1579 u29 29),(R (R Z5464 u42 42) u106 106),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6720,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩⟩,⟨⟨(R u71 Z327 71),Z3649,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1001 84),(R (R Z4860 u42 42) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5648,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2749,(R (R Z6867 u52 52) u116 116),Z2749,Z2749⟩⟩,⟨⟨(R Z491 u106 106),Z3883,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u71 Z1169 71),Z5043,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,(R (R Z5762 u42 42) u106 106),Z1937,Z1937⟩,⟨Z2907,Z7075,Z2907,Z2907⟩⟩,⟨⟨Z647,Z4303,Z647,Z647⟩,⟨(R Z1340 u94 94),(R (R Z5317 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 Z2219 108),(R Z6062 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7277,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3489,(R (R Z7680 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z854 65),Z4627,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1598,Z5485,Z1598,Z1598⟩,⟨(R u121 Z2547 121),Z6753,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3719,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1046,Z4897,Z1046,Z1046⟩,⟨Z1802,Z5682,Z1802,Z1802⟩,⟨(R u126 Z2816 126),Z6910,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z538,(R (R Z4011 u42 42) u106 106),Z538,Z538⟩,⟨(R Z1207 u20 20),Z5216,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z5784 u42 42) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),(R Z7132 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4430 u42 42) u106 106),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1377,Z5360,Z1377,Z1377⟩,⟨(R u108 (R Z2292 u106 106) 108),Z6238,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u126 Z3291 126),(R (R Z7375 u52 52) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R Z7452 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z745 71),(R (R (R Z4514 u42 42) u102 102) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1431 84),Z5391,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z6426,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3547,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z902 84),Z4771,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1663 1),Z5596,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z6810,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z415 65),Z3805,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1103,Z4962,Z1103,Z1103⟩,⟨Z1848,(R (R (R Z5711 u42 42) u102 102) u106 106),Z1848,Z1848⟩,⟨Z2852,(R Z6972 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z578,Z4107,Z578,Z578⟩,⟨(R u57 Z1239 57),(R Z5267 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2074 112),Z5833,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3022 57),(R (R Z7200 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R (R Z7537 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R Z784 u48 48),(R (R Z4559 u42 42) u106 106),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5446,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u112 Z2434 112),(R (R Z6646 u52 52) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u7 Z303 7),Z3613,Z7824,(R u7 Z303 7)⟩,⟨(R Z942 u20 20),Z4808,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1706,Z5617,Z1706,Z1706⟩,⟨(R Z2663 u116 116),(R Z6845 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z465 u42 42),Z3859,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u7 Z1137 7),(R Z5009 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,(R Z5742 u102 102),Z1914,Z1914⟩,⟨Z2872,Z7046,Z2872,Z2872⟩⟩,⟨⟨(R Z620 u29 29),Z4241,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5288,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2131 u106 106),Z5871,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3060 121),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,(R (R Z7616 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z805,(R (R Z4582 u42 42) u106 106),Z805,Z805⟩,⟨(R u93 Z1583 93),(R (R Z5469 u42 42) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2507,Z6725,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z331 71),Z3660,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1008 84),(R (R Z4865 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1770,(R Z5659 u102 102),Z1770,Z1770⟩,⟨Z2761,(R (R Z6881 u52 52) u116 116),Z2761,Z2761⟩⟩,⟨⟨Z499,Z3895,Z499,Z499⟩,⟨(R u71 Z1175 71),Z5049,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),(R (R Z5766 u42 42) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2920,Z7084,Z2920,Z2920⟩⟩,⟨⟨Z657,Z4322,Z657,Z657⟩,⟨Z1361,Z5325,Z1361,Z1361⟩,⟨(R u108 Z2224 108),Z6110,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7292 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3501,(R (R Z7716 u52 52) u116 116),(R Z162 u20 20)⟩,⟨Z869,Z4639,Z869,Z869⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5496,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2556,Z6759,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z363 71),Z3753,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1054 93),Z4903,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1813,Z5694,Z1813,Z1813⟩,⟨Z2827,Z6919,Z2827,Z2827⟩⟩,⟨⟨Z544,Z4030,Z544,Z544⟩,⟨Z1212,(R (R Z5237 u42 42) u106 106),Z1212,Z1212⟩,⟨(R u71 Z2019 71),(R (R Z5788 u42 42) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z7146,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z705,Z4460,Z705,Z705⟩,⟨Z1385,(R Z5367 u102 102),Z1385,Z1385⟩,⟨(R u46 Z2300 46),Z6298,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u126 Z3301 126),Z7408,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R (R Z7466 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u71 Z751 71),(R Z4521 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1435 84),Z5407,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2418,Z6446,Z2418,Z2418⟩⟩,⟨⟨Z267,Z3564,Z7781,Z267⟩,⟨(R u84 Z906 84),Z4776,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1674 1),(R Z5602 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2637 u52 52),Z6815,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z424 65),Z3824,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1112,(R Z4980 u102 102),Z1112,Z1112⟩,⟨Z1857,(R (R (R Z5715 u42 42) u102 102) u106 106),Z1857,Z1857⟩,⟨Z2856,(R Z6992 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z583,Z4119,Z583,Z583⟩,⟨(R u57 Z1251 57),(R (R Z5272 u42 42) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z7212,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,Z7547,(R u1 Z40 1)⟩,⟨(R u112 Z791 112),(R (R Z4567 u42 42) u106 106),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1558,Z5452,Z1558,Z1558⟩,⟨Z2440,Z6706,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z318 71),Z3617,(R (R Z7832 u52 52) u116 116),(R u71 Z318 71)⟩,⟨(R u84 Z950 84),Z4835,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1734 u42 42),Z5628,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2735,Z6855,Z2735,Z2735⟩⟩,⟨⟨Z477,Z3863,Z477,Z477⟩,⟨(R u7 Z1146 7),(R (R Z5016 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1922 u102 102),(R Z5752 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2876,Z7060,Z2876,Z2876⟩⟩,⟨⟨(R u93 Z628 93),Z4268,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1316,Z5301,Z1316,Z1316⟩,⟨Z2204,Z5998,Z2204,Z2204⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7265,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3452,(R (R Z7632 u52 52) u116 116),Z87⟩,⟨(R u1 Z823 1),(R (R Z4587 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1588,Z5473,Z1588,Z1588⟩,⟨(R u57 Z2521 57),Z6733,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3670,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4873,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1782,(R (R Z5663 u42 42) u106 106),Z1782,Z1782⟩,⟨(R Z2769 u125 125),Z6894,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z514,Z3974,Z514,Z514⟩,⟨Z1186,Z5196,Z1186,Z1186⟩,⟨(R u7 Z1990 7),(R (R Z5776 u42 42) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2927 u116 116),(R (R Z7105 u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4330 u42 42) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1365 u28 28),Z5343,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6150,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3246,Z7302,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3517,(R Z7734 u28 28),(R Z166 u20 20)⟩,⟨Z882,Z4681,Z882,Z882⟩,⟨Z1637,Z5502,Z1637,Z1637⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6780,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z367 71),Z3763,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1062,Z4929,Z1062,Z1062⟩,⟨Z1817,Z5698,Z1817,Z1817⟩,⟨Z2831,Z6927,Z2831,Z2831⟩⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,⟨(R u84 Z1219 84),Z5244,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2024,Z5810,Z2024,Z2024⟩,⟨(R u121 Z2957 121),Z7155,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4474 u42 42) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1391,(R Z5372 u102 102),Z1391,Z1391⟩,⟨Z2332,Z6350,Z2332,Z2332⟩,⟨(R u126 Z3305 126),Z7417,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38083 ok38083)
