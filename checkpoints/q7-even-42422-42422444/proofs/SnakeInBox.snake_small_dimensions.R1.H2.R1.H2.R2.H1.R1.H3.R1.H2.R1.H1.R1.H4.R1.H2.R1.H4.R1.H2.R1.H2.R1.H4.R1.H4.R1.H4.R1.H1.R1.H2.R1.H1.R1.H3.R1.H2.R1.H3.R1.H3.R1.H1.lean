import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s43559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 7674728328156437577760) (lf 90117)) (node (lf 88521357631641) (lf 12080840776) (lf 88521357631641) (lf 88521357631641)) (node (lf 98531217821735768226848774) (lf 8264979109117012951084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025113761) (lf 1080992560946430024) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 8781587035567761784900) (lf 81000834017446539126980612)) (node (lf 11879653543) (lf 139653681447018) (lf 11879653543) (lf 11879653543)) (node (lf 112713499443340) (lf 116560312827976) (lf 112713499443340) (lf 112713499443340)) (node (lf 7047274597) (lf 8855446081551400173658) (lf 7047274597) (lf 7047274597))) (node (node (lf 12013723795) (lf 126452897726475) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 8265060165114212745244) (lf 16040452263) (lf 16040452263)) (node (lf 12544200348022960848916) (lf 117659958689864) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 131407411994831) (lf 7231790286609372577804) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 50031738740763) (lf 123151745351687) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816283967642) (lf 1053944578661236794) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909840411) (lf 8855355991966666555450) (lf 52232909840411) (lf 52232909840411)) (node (lf 206716105719896) (lf 7674638249566820237332) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 1335443) (lf 3178801) (lf 8781623044573571514400) (lf 1335443)) (node (lf 1368227) (lf 119858982486106) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 8855355984270085161004) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007331) (lf 8486511192379956658252) (lf 15504007331) (lf 15504007331))) (node (node (lf 253963) (lf 3514795) (lf 8560289168072744091736) (lf 253963)) (node (lf 90067113590792198824411146) (lf 774704902646890524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 1080976072835465292) (lf 16040730831) (lf 16040730831)) (node (lf 128108541542568) (lf 1144042963514245220) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516071190661) (lf 1035913685262712860) (lf 99516071190661) (lf 99516071190661)) (node (lf 797232803100295312) (lf 8855446047466539712540) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 139651668426828) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129454063665) (lf 7453178237092054122508) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981886983818403986) (lf 1008923973335646294) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 140200551833775) (lf 981901278274338900) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241869901) (lf 8634103149472806371386) (lf 6241869901) (lf 6241869901)) (node (lf 17114587327) (lf 7969714098252183502870) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1220741) (lf 3547567) (lf 8560262121186212380714) (lf 1220741)) (node (lf 11611218053) (lf 128653061865544) (lf 11611218053) (lf 11611218053)) (node (lf 58829979639883) (lf 8634058105779951190060) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731273252903) (lf 8855401042256591503444) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927837191354318982) (lf 3162479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 1026919681556774940) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 101553310987325458780586000) (lf 139652339499094) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 130857656139946) (lf 1044931878828441648) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10256777031044682629126) (lf 102266662084666) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 139649520828460) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 1008926175513018458) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367650955440) (lf 8560081960708442816524) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 720662262378037388) (lf 774704908015599644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 401441) (lf 1053967668405420132) (lf 401441) (lf 401441)) (node (lf 123710025195735) (lf 963886874261880904) (lf 123710025195735) (lf 123710025195735)) (node (lf 3350935) (lf 7674728322658879438870) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989884648439812) (lf 3391821) (lf 8781623053369664536624) (lf 1188989884648439812)) (node (lf 1324083581831888902) (lf 1080981568514555990) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 44535388921869) (lf 119858982715482) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608413863) (lf 8855491114249139077204) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715081) (lf 3424633) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 837755297430192156) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1053968768722354278) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929871) (lf 7969876220142187741192) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 119307280507029) (lf 112162400952396) (lf 119307280507029) (lf 119307280507029)) (node (lf 1531963) (lf 112162401222732) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 139653413257318) (lf 53332287332425) (lf 53332287332425)) (node (lf 1728691) (lf 6493947549655459119124) (lf 1728691) (lf 1728691))) (node (node (lf 10805829787) (lf 123156577845344) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 1053941280394788908) (lf 55531042021381) (lf 55531042021381)) (node (lf 9371954918371161129118) (lf 1035947767908483144) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326223) (lf 8560226083593100328986) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155659) (lf 3277089) (lf 8781532972581023940640) (lf 155659)) (node (lf 123705863938193) (lf 119858848268378) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457663250566) (lf 8855274919476792344620) (lf 126457663250566) (lf 126457663250566)) (node (lf 15101206689) (lf 8043735291414593568844) (lf 15101206689) (lf 15101206689))) (node (node (lf 112711552868493) (lf 3440987) (lf 8560289157077627813956) (lf 112711552868493)) (node (lf 128104984289447) (lf 100066833694748) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465223) (lf 125356405981256) (lf 5436465223) (lf 5436465223)) (node (lf 7047274569) (lf 1144040763819868250) (lf 7047274569) (lf 7047274569))) (node (node (lf 7748434236364146507923) (lf 12215058567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703087) (lf 8412670146501176623132) (lf 7583703087) (lf 7583703087)) (node (lf 119311307415701) (lf 126456051843144) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773452495) (lf 7969660049559096819724) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87421711769747) (lf 126450682888203) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124061) (lf 117659019165768) (lf 4094124061) (lf 4094124061)) (node (lf 104576584816600607743361050) (lf 8412670162993851039802) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007725) (lf 7305793440084505690132) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 8560262118987189125158) (lf 1409359877)) (node (lf 11476983971) (lf 128655075508330) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 8265096202707324796972) (lf 57730333745221) (lf 57730333745221)) (node (lf 13134568226422340206660) (lf 8634103159368411021388) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 647215) (lf 3457381) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 8412490002516081475612) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 1008922876843917396) (lf 14966972615) (lf 14966972615)) (node (lf 61030211084331) (lf 855760903269236748) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 117108525670533) (lf 116559507939412) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080961229026295952) (lf 8855473069064303984668) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610110882003) (lf 1026937275487649876) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488242360368) (lf 7674566187574735667212) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 18143888236557) (lf 1080981567373705302) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196298398) (lf 139652205183060) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510321693) (lf 8855473085556978401338) (lf 6510321693) (lf 6510321693)) (node (lf 140203773386943) (lf 8781415873493153955862) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 73735) (lf 3162439) (lf 7969849220534656024624) (lf 73735)) (node (lf 15369314437) (lf 1026932875427872844) (lf 15369314437) (lf 15369314437)) (node (lf 99740291233317385788735498) (lf 1144037462197927980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 65427854647335) (lf 8634058127770183745620) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288473613) (lf 3285391) (lf 3288473613) (lf 3288473613)) (node (lf 11068532865974057410602) (lf 139650057601052) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 123709085573325) (lf 1053962171652587610) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584194667) (lf 999906877670932548) (lf 7584194667) (lf 7584194667))) (node (node (lf 100615985504407) (lf 119858848129114) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841255) (lf 112162267005004) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 139652607950938) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974899) (lf 8560172032700990390284) (lf 974899) (lf 974899))) (node (node (lf 87971467526284) (lf 85772108103708) (lf 87971467526284) (lf 87971467526284)) (node (lf 6644342851) (lf 139653413142630) (lf 6644342851) (lf 6644342851)) (node (lf 140202833862871) (lf 1035944469373550664) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227913) (lf 8781541974282720559126) (lf 3227913) (lf 3227913)))) (node (node (node (lf 684626317392527492) (lf 3539277) (lf 7674737351848366751806) (lf 684626317392527492)) (node (lf 10847144907794593103878) (lf 139652607705178) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 128655075737706) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726941383) (lf 8412697199984778100822) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027071633) (lf 3187075) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 8633913981795782049820) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 139653681676394) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666995246) (lf 8560181037701221892104) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 88520954912905) (lf 123157517230176) (lf 88520954912905) (lf 88520954912905)) (node (lf 32439015923739) (lf 123157517500512) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691792317210438565960) (lf 918836583665827898) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 974935) (lf 8559982885914686996500) (lf 974935) (lf 974935))) (node (node (lf 10671579287) (lf 98967590469676) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 100067101442092) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 1026943867054456904) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 7010555469509138186272) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 8560181050895361425440) (lf 548883)) (node (lf 1008894837821505680) (lf 128654941290602) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964805) (lf 981879282807144492) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181475939) (lf 8855392030659290234956) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552966797) (lf 3162463) (lf 8781587036667273412678) (lf 112711552966797)) (node (lf 15637749897) (lf 954855490448949276) (lf 15637749897) (lf 15637749897)) (node (lf 6375989323) (lf 17047126088) (lf 6375989323) (lf 6375989323)) (node (lf 7584161865) (lf 1144039664710877280) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516071190675) (lf 17046896775) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 8265105201110486532124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112082825364) (lf 954875283403079756) (lf 117112082825364) (lf 117112082825364)) (node (lf 9372026984762365821102) (lf 5903633720499123699724) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 120407060603027) (lf 1035940071326973963) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 128654135607368) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 8855401027962940342330) (lf 120410684874907) (lf 120410684874907)) (node (lf 892989) (lf 7674755343157132083220) (lf 892989) (lf 892989)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 7674638261661448142890) (lf 4630683653)) (node (lf 15235113123) (lf 1008908581313708090) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 1144030865128063020) (lf 48933703852041) (lf 48933703852041)) (node (lf 1603340847951945796) (lf 1144040762880344140) (lf 1603340847951945796) (lf 1603340847951945796))) (node (node (lf 1433745) (lf 3457383) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 100067639001116) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 1080980470881976404) (lf 1712209) (lf 1712209)) (node (lf 109412288176133265261609002) (lf 1071933685383413772) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7822122132367603810436) (lf 131952670539787) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840787) (lf 837764099965665324) (lf 3959840787) (lf 3959840787)) (node (lf 135804653084887) (lf 139652205297748) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074417) (lf 8781370831999322030092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127663781805736280084) (lf 139652607565914) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516157) (lf 1008926174573494362) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 963882476215304264) (lf 1826911) (lf 1826911)) (node (lf 1974497) (lf 7674638250666331865110) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1122439) (lf 3293511) (lf 7969876242132420296752) (lf 1122439)) (node (lf 15369412741) (lf 1008922874964869204) (lf 15369412741) (lf 15369412741)) (node (lf 129207314800843) (lf 1144039661221216300) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407277777123) (lf 8634085149367948017748) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5435957257) (lf 3457393) (lf 5435957257) (lf 5435957257)) (node (lf 11879686315) (lf 954863187030343708) (lf 11879686315) (lf 11879686315)) (node (lf 132505178579089) (lf 1035951071677956192) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194661) (lf 1044949471014486096) (lf 7584194661) (lf 7584194661))) (node (node (lf 118209782145171) (lf 126455917625355) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 123157383282784) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 1080987068085960800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811059) (lf 7969903243938975268876) (lf 811059) (lf 811059))) (node (node (lf 4228128799) (lf 1008892088639291420) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150531) (lf 98967589814316) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245099679) (lf 1008923970718318664) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178765) (lf 8781587010278994346006) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106507) (lf 3293521) (lf 8560262132181328658494) (lf 106507)) (node (lf 127005338443943) (lf 139653010358368) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114897932) (lf 954865387664212026) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266394310) (lf 8855446079352376918102) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 981870486714122268) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 954865387798429754) (lf 14430134419) (lf 14430134419)) (node (lf 13503516619794991923246) (lf 8560262102494514708488) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 720660063086346376) (lf 17047142535) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178115550791936065562) (lf 131953610522736) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622493337) (lf 1008908577555415098) (lf 123709622493337) (lf 123709622493337)) (node (lf 17114783927) (lf 8560009907512451268628) (lf 17114783927) (lf 17114783927))) (node (node (lf 14966579351) (lf 963864888458526764) (lf 14966579351) (lf 14966579351)) (node (lf 125358017388676) (lf 981884785868357676) (lf 125358017388676) (lf 125358017388676)) (node (lf 12986944728738600517712) (lf 139653009899592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 8781442900588476366880) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 8560226086891635212320) (lf 1204357)) (node (lf 2886000675) (lf 12215058504) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 139649520042028) (lf 57729796874311) (lf 57729796874311)) (node (lf 15504023779) (lf 8265123241897275113548) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828892453707908) (lf 3375457) (lf 8560262142076933308496) (lf 918828892453707908)) (node (lf 32438747504683) (lf 1053934682251280412) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 1008918478797406284) (lf 7449862223) (lf 7449862223)) (node (lf 132506789404841) (lf 8634112179761805312100) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117110136283283) (lf 85770967253020) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390276241) (lf 1144034162589253660) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232775720983) (lf 1026932877441138764) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913489) (lf 7453160222693544607756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120409073868947) (lf 1035944469373550603) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309471) (lf 981896880227827788) (lf 105015911309471) (lf 105015911309471)) (node (lf 120410617757850) (lf 1144034164602519610) (lf 120410617757850) (lf 120410617757850)) (node (lf 17114783967) (lf 6493974572352735019030) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7969885246033140170794) (lf 13221568645)) (node (lf 12148121763) (lf 117657945423944) (lf 12148121763) (lf 12148121763)) (node (lf 99135754527527676485861384) (lf 8855401020266358947884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 127558718603460) (lf 8265105231896812109908) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1695879) (lf 3391851) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 954862087518715932) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62128917192781) (lf 1026938374865059926) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411962027) (lf 882793496149786656) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1252017190627065862) (lf 963864887317676076) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12148170899) (lf 1008900885806055468) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 1035945574254035030) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175145169) (lf 7231916387398939181068) (lf 16175145169) (lf 16175145169))) (node (node (lf 88521223397525) (lf 1080990361923141643) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228259873) (lf 139652607836250) (lf 4228259873) (lf 4228259873)) (node (lf 105784551419033653416149022) (lf 1035940071326974024) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195139) (lf 7231979443291280621590) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3195211) (lf 8781541988576371720240) (lf 1122313)) (node (lf 1026919682362589316) (lf 139652205051988) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 128657491853515) (lf 12215287880) (lf 128657491853515) (lf 128657491853515)) (node (lf 131407277777095) (lf 8855464092651374805076) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731940489) (lf 3391859) (lf 9731940489) (lf 9731940489)) (node (lf 96768634470540) (lf 1026920781068402716) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080978823360118928) (lf 1035953270701211748) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7315693613) (lf 1044957167595880542) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026205551489900678) (lf 131953476034672) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107989974220161174) (lf 131953476305008) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973401685) (lf 1080989267109216356) (lf 5973401685) (lf 5973401685)) (node (lf 2023635) (lf 8191327223218675843084) (lf 2023635) (lf 2023635))) (node (node (lf 6375596059) (lf 12080971928) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 981883686356729900) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699579551) (lf 1080981565829988424) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211535) (lf 7674566195271317061658) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155085) (lf 3424597) (lf 8781541999571487998020) (lf 1155085)) (node (lf 6715398561535624495238) (lf 139653278793828) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724033677) (lf 1053944579466543162) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 8634112172065223917654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 1053928081825792028) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076869) (lf 1053944579600760890) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192090799) (lf 6124985642184786214924) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972865490711134344) (lf 116553870278663) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 102816351084699) (lf 954865386858905658) (lf 102816351084699) (lf 102816351084699)) (node (lf 123159866687640) (lf 1080966172667084858) (lf 123159866687640) (lf 123159866687640)) (node (lf 1144050110474928310) (lf 8781415872393642328084) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 53328528777233) (lf 1080958478770372652) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630687899719) (lf 1080963977670688812) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944727638820388896) (lf 139653278367816) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293467) (lf 7969849211738563002400) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 7969876233336327274528) (lf 155653)) (node (lf 123705863954589) (lf 112162266873932) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768159698950) (lf 8412553061706957799468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101272273) (lf 139653681070152) (lf 15101272273) (lf 15101272273))) (node (node (lf 112709673787525) (lf 3277145) (lf 8191327254005001420868) (lf 112709673787525)) (node (lf 11342766217) (lf 139654084100208) (lf 11342766217) (lf 11342766217)) (node (lf 114362968211596) (lf 117659824472136) (lf 114362968211596) (lf 114362968211596)) (node (lf 57731273498697) (lf 1144037465284935770) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161207443) (lf 11275534471) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 1144026466007744540) (lf 16040583343) (lf 16040583343)) (node (lf 12544200349672429617172) (lf 119858981978184) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 131407411994799) (lf 7305577262904345001996) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 50031738707987) (lf 125351037042695) (lf 50031738707987) (lf 50031738707987)) (node (lf 855786745484361882) (lf 1080966176425508922) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357961290) (lf 7896161328929044070458) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007723) (lf 7969786154746709934100) (lf 1007723) (lf 1007723)))) (node (node (node (lf 89070240841860) (lf 3211569) (lf 8560289137286418513952) (lf 89070240841860)) (node (lf 1400995) (lf 123157517369440) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 1144026467081486380) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772442787) (lf 8634085144969901506636) (lf 15772442787) (lf 15772442787))) (node (node (lf 385035) (lf 3375461) (lf 8781695132953935151192) (lf 385035)) (node (lf 90068884478223274941366282) (lf 7527046286976412385308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 139651668410444) (lf 13893198023) (lf 13893198023)) (node (lf 131957033582760) (lf 1144046262183395430) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 117108257235077) (lf 1035913683047514123) (lf 117108257235077) (lf 117108257235077)) (node (lf 1080961229026328744) (lf 1144037461124186140) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038939215151174) (lf 963886880704348244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992464) (lf 6493974566855176880140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 981886983952621714) (lf 1008923970718318603) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 140200551833759) (lf 1008922876038611028) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241869853) (lf 8855464078357723643962) (lf 6241869853) (lf 6241869853)) (node (lf 140204310388959) (lf 8560009908611962896406) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 8781623050071129653290) (lf 13221666949)) (node (lf 15369347241) (lf 131951596798024) (lf 15369347241) (lf 15369347241)) (node (lf 99739700883462732043010058) (lf 8855419034664868462636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 56631493189671) (lf 1144031967324061780) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 1035926880811532316) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 1008926175378800730) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 130857655943338) (lf 972881981371777086) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 87421443301523) (lf 12080701512) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824083) (lf 12215287976) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 1026940574022533210) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007735) (lf 8781442889593360089100) (lf 1007735) (lf 1007735))) (node (node (lf 87971467575444) (lf 98966516727836) (lf 87971467575444) (lf 87971467575444)) (node (lf 1441185969645944864) (lf 1080989266169692260) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123710025195727) (lf 981901273039798344) (lf 123710025195727) (lf 123710025195727)) (node (lf 3482023) (lf 8560172038198548529174) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885118226438) (lf 3440973) (lf 7305793463174249873470) (lf 1188989885118226438)) (node (lf 10847144907794593103878) (lf 139652339269718) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458688581) (lf 123157517598816) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407143526599) (lf 1144042962440503380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 8043618171436002656284) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1080990366486626406) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929839) (lf 8560172030501967134728) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88520954929289) (lf 116560447463508) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638710399003) (lf 116560447733844) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288981) (lf 1080992565644099690) (lf 6510288981) (lf 6510288981)) (node (lf 135255098540210) (lf 7010456383720266088468) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805829783) (lf 125355601100900) (lf 10805829783) (lf 10805829783)) (node (lf 97926681079912863791333380) (lf 1080962878159061036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9371954918370892693662) (lf 1053962166686400584) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3227925) (lf 8191327230915257237530) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 7674737335355692335136) (lf 286731)) (node (lf 123705863905425) (lf 123157383151712) (lf 123705863905425) (lf 123705863905425)) (node (lf 126458200121478) (lf 918828887084433452) (lf 126458200121478) (lf 126458200121478)) (node (lf 1013431976446263456) (lf 8265096220299510841420) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95118293049477) (lf 3473755) (lf 8781695121958818873412) (lf 95118293049477)) (node (lf 128104447402121) (lf 837761900137103388) (lf 128104447402121) (lf 128104447402121)) (node (lf 6376005711) (lf 126455917625416) (lf 6376005711) (lf 6376005711)) (node (lf 7584161893) (lf 8855491117547673960538) (lf 7584161893) (lf 7584161893))) (node (node (lf 1220629) (lf 10201653320) (lf 1220629) (lf 1220629)) (node (lf 7583703085) (lf 8486457122796149047324) (lf 7583703085) (lf 7583703085)) (node (lf 118761551708356) (lf 128655075131464) (lf 118761551708356) (lf 118761551708356)) (node (lf 9372026984762366017742) (lf 8191020978444014092300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 102815008792731) (lf 128649974579211) (lf 102815008792731) (lf 102815008792731)) (node (lf 499757) (lf 119858042454088) (lf 499757) (lf 499757)) (node (lf 122610245066955) (lf 8634031091878768312378) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007709) (lf 8781532965983954173972) (lf 1007709) (lf 1007709)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 7010555475006696325162) (lf 4630585349)) (node (lf 12013854883) (lf 131953610391664) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 8412670155297269645356) (lf 48933166948361) (lf 48933166948361)) (node (lf 1603340847951945826) (lf 8855464088253328293964) (lf 1603340847951945826) (lf 1603340847951945826))) (node (node (lf 81605370723245044590002182) (lf 3506533) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 8486276978811053899804) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 1026937275353432148) (lf 16040714439) (lf 16040714439)) (node (lf 59930564976683) (lf 882782501033508876) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 117110136348821) (lf 117659019567190) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080961228892078224) (lf 1144040759659118620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441748167) (lf 1035944474742407252) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312604388730732592) (lf 7969714092754625363980) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 51129505521691) (lf 139652339130454) (lf 51129505521691) (lf 51129505521691)) (node (lf 1144019321196232862) (lf 1008923975550238806) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6241820749) (lf 8855491099955487916090) (lf 6241820749) (lf 6241820749)) (node (lf 1148553160883421374) (lf 7010555464011580047382) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 188423) (lf 3211591) (lf 8781505959779352690736) (lf 188423)) (node (lf 12148121733) (lf 139651668181068) (lf 12148121733) (lf 12148121733)) (node (lf 120410416455883) (lf 8486529189186280128556) (lf 120410416455883) (lf 120410416455883)) (node (lf 108203214782563847118798918) (lf 1144034166347350100) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957261) (lf 3309935) (lf 5435957261) (lf 5435957261)) (node (lf 90673421238059478307651596) (lf 837769596718497820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132505178595533) (lf 1080983769416859738) (lf 132505178595533) (lf 132505178595533)) (node (lf 7315742821) (lf 972886379418288198) (lf 7315742821) (lf 7315742821))) (node (node (lf 118208171548823) (lf 123157383012448) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 116560313516116) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1026943872557416544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007715) (lf 8781532961585907662860) (lf 1007715) (lf 1007715))) (node (node (lf 1302559) (lf 954848893110747164) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1080992564704575594) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 1053958868151468104) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260681) (lf 7674755344256643710998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 756683911430455428) (lf 3178833) (lf 7969885257028256448574) (lf 756683911430455428)) (node (lf 100616656707747) (lf 1026943870544150624) (lf 100616656707747) (lf 100616656707747)) (node (lf 100344827939109294114947140) (lf 131953610621040) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135805726941351) (lf 1144034166481567830) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 3219847) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 918820090991411228) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 139654084329584) (lf 14698586323) (lf 14698586323)) (node (lf 110620845065368920025317422) (lf 7969930263337716285448) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 119307817394325) (lf 125356540485732) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124558541550665770) (lf 125356540756068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509781) (lf 954865381221662778) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798679) (lf 7231844334202947633172) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819095707) (lf 100067102097452) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 918834391085056044) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 1035951066443415624) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227927) (lf 7231916398394055458848) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 8781541979780278698016) (lf 548899)) (node (lf 1008894837821472912) (lf 131953476173936) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259987013) (lf 1026915279751938092) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181492323) (lf 1144030867275546700) (lf 7181492323) (lf 7181492323))) (node (node (lf 774704907479523460) (lf 3277151) (lf 8560262136579375169606) (lf 774704907479523460)) (node (lf 128104984289417) (lf 981877088213221404) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449731147) (lf 954875283268862028) (lf 7449731147) (lf 7449731147)) (node (lf 13282160193960349040712) (lf 1144040764222521440) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108257235091) (lf 92369446821916) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526761) (lf 8855401011470265925660) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761551593620) (lf 963882482657837132) (lf 118761551593620) (lf 118761551593620)) (node (lf 9372026984762097385646) (lf 6493929530858903093260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120409073885339) (lf 1080976068271767563) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 131952670539848) (lf 4228341807) (lf 4228341807)) (node (lf 122060489244874) (lf 8265123232001670463546) (lf 122060489244874) (lf 122060489244874)) (node (lf 761917) (lf 8781587009179482718228) (lf 761917) (lf 761917)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 7969786166841337839658) (lf 9463472261)) (node (lf 11611218083) (lf 1053944577587494970) (lf 11611218083) (lf 11611218083)) (node (lf 57729796874249) (lf 8043744281021662281772) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474425541) (lf 8855491109851092566092) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695889) (lf 3228009) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 837768497206870044) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192783) (lf 139652205281364) (lf 62128917192783) (lf 62128917192783)) (node (lf 109412288176133265261412394) (lf 972859991139221526) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7822230218758660702340) (lf 17047027723) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 918828893258481708) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 981902378725490774) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194321) (lf 6494019602851450667020) (lf 16175194321) (lf 16175194321))) (node (node (lf 85837127663781805736280076) (lf 1035951066443415563) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228358193) (lf 1035947772337766490) (lf 4228358193) (lf 4228358193)) (node (lf 53332690034775) (lf 981896874993221704) (lf 53332690034775) (lf 53332690034775)) (node (lf 17047617760) (lf 7969786155846221561878) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 1237127) (lf 3342663) (lf 8560172052492199690288) (lf 1237127)) (node (lf 810742502202294404) (lf 1026937273474383956) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 119860593524939) (lf 8855491092258906521644) (lf 119860593524939) (lf 119860593524939)) (node (lf 128108608643271) (lf 8855446078252865290324) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 963870386285101084) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 1053965470187470944) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194637) (lf 999917872787210328) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782210711) (lf 128654940913671) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 125356406538340) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 139653010604128) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 8191291194421656813580) (lf 679987) (lf 679987))) (node (node (lf 6375612447) (lf 1026906487148806172) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 918833291573428268) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612367) (lf 1026938369496236104) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195149) (lf 8191327228716233981974) (lf 3195149) (lf 3195149)))) (node (node (node (lf 221195) (lf 3342673) (lf 7674737355146901635140) (lf 221195)) (node (lf 127005875314855) (lf 1035953268822163556) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082885) (lf 981886985428484154) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394278) (lf 8486529212276024311894) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1008892084880998428) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 981886985562701882) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090855) (lf 5534689831825006821388) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7969714099905612644488) (lf 1035930175722176523) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276715) (lf 17047142568) (lf 105015911276715) (lf 105015911276715)) (node (lf 123159866687700) (lf 1026922976333332538) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577781975) (lf 8781370836397368541204) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966841503) (lf 981879286968041516) (lf 14966841503) (lf 14966841503)) (node (lf 125358554259588) (lf 1008906383632629804) (lf 125358554259588) (lf 125358554259588)) (node (lf 12986944728738600517664) (lf 1035953265466703944) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195163) (lf 7231979448788838760480) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 8781587015776552484896) (lf 1335429)) (node (lf 3422871587) (lf 112162401091660) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 8265060173910305767468) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772459235) (lf 8855419052257054507084) (lf 15772459235) (lf 15772459235))) (node (node (lf 253969) (lf 3408225) (lf 8781623070961850581072) (lf 253969)) (node (lf 58827831877675) (lf 810742501396021276) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 1026932877306921036) (lf 14027448523) (lf 14027448523)) (node (lf 132506789388457) (lf 8855473108646722584676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321931657349) (lf 954848891969896476) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833321) (lf 8412724189696705167388) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 1035940076695896140) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 7674521151578461880332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 837756402579759250) (lf 1053958870097805396) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 140200551866551) (lf 1008918477992099916) (lf 140200551866551) (lf 140200551866551)) (node (lf 999919527894007962) (lf 8412724206189379584058) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17114783935) (lf 7231844335302459260950) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 8560181056392919564330) (lf 10000375941)) (node (lf 15369347235) (lf 119856968712264) (lf 15369347235) (lf 15369347235)) (node (lf 1663051) (lf 1144031964639707180) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 8412679184486756958292) (lf 1892455) (lf 1892455))) (node (node (lf 1433759) (lf 3441003) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 963869286773473308) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 62127843418129) (lf 1035945574119817302) (lf 62127843418129) (lf 62127843418129)) (node (lf 131407411765419) (lf 936836691678330912) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10256777031044682629126) (lf 1035922479140667403) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550856883) (lf 1026915284315570220) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631447) (lf 1053959972763549782) (lf 122609976631447) (lf 122609976631447)) (node (lf 16175145137) (lf 7305703363693911605260) (lf 16175145137) (lf 16175145137))) (node (node (lf 88521223397517) (lf 139653412872294) (lf 88521223397517) (lf 88521223397517)) (node (lf 499761) (lf 1026943871617892448) (lf 499761) (lf 499761)) (node (lf 12913153249393756454942) (lf 1053954470104891464) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3252619) (lf 7674701301061115166742) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188959098322862084) (lf 3244363) (lf 7969930285327948841008) (lf 1188959098322862084)) (node (lf 1026919682631024772) (lf 1008923974476496982) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 128657491869899) (lf 112162401321036) (lf 128657491869899) (lf 128657491869899)) (node (lf 131407277777063) (lf 1144039663905570900) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715085) (lf 3252619) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1053942378832674844) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 1053967669210726500) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7315497005) (lf 5460866824533992112136) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026205551422750854) (lf 17047126151) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107986125593821334) (lf 17047126184) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348809) (lf 139653279039588) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023603) (lf 8560262104693537964044) (lf 2023603) (lf 2023603))) (node (node (lf 4228112407) (lf 12215189656) (lf 4228112407) (lf 4228112407)) (node (lf 46734143692805) (lf 1008905284121002028) (lf 46734143692805) (lf 46734143692805)) (node (lf 9371954918371161194702) (lf 139652338729032) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244303) (lf 6494019610548032061466) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217805837) (lf 3473749) (lf 8560199085085080240196) (lf 42334217805837)) (node (lf 8486285992611741450374) (lf 1053968766843306086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362968260804) (lf 1080966177230815290) (lf 114362968260804) (lf 114362968260804)) (node (lf 9076870067985174806694) (lf 1144040763551432790) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 1080949679992668188) (lf 12819226795) (lf 12819226795)) (node (lf 12544200349672429731908) (lf 139650460467258) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140203907735783) (lf 6272559594774731063308) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 972865490711117960) (lf 116557292929096) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155454634) (lf 981886984623177786) (lf 104466155454634) (lf 104466155454634)) (node (lf 123159866671256) (lf 139650459566138) (lf 123159866671256) (lf 123159866671256)) (node (lf 7986815065) (lf 7010555462912068419604) (lf 7986815065) (lf 7986815065))) (node (node (lf 6509830173) (lf 139649520697388) (lf 6509830173) (lf 6509830173)) (node (lf 98530627489893313900199942) (lf 139650191949868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179345) (lf 1053968763756265544) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326235) (lf 8560145022098342395936) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 8191237162221244547104) (lf 286725)) (node (lf 88521223381137) (lf 116560313385044) (lf 88521223381137) (lf 88521223381137)) (node (lf 127008023109831) (lf 8486340038001930223660) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709622460577) (lf 139654083772488) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 95118293082253) (lf 3359067) (lf 8560262135479863541828) (lf 95118293082253)) (node (lf 15637749927) (lf 774711505353801756) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 119858847760456) (lf 1695823) (lf 1695823)) (node (lf 7584161895) (lf 8855464095949909688410) (lf 7584161895) (lf 7584161895))) (node (node (lf 12013756563) (lf 94568201642028) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 8043735265026314502172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 123157516910664) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485263) (lf 7453151215494289850380) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 85232590831888008332066826) (lf 125351037042699) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 499771) (lf 112161460944968) (lf 499771) (lf 499771)) (node (lf 104576584825608357357961242) (lf 8043735281518988918842) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007707) (lf 8560081965106489327636) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1089541) (lf 3309873) (lf 8560172046994641551398) (lf 1089541)) (node (lf 1466531) (lf 125356540624996) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 7896161321232462676012) (lf 57729796874309) (lf 57729796874309)) (node (lf 1053968771944571042) (lf 1144037464345411660) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 385055) (lf 3391845) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 7822194192156302082076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 963886880570130516) (lf 14966972619) (lf 14966972619)) (node (lf 131957033566376) (lf 666609718919331852) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 117110136316053) (lf 12080971911) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855234388183685070992) (lf 8486529180390187106332) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151126) (lf 981901279213862996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992432) (lf 7231844329804901122060) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1286173) (lf 1026938371845161046) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 1053958872312397908) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321749) (lf 1144039662160740410) (lf 6510321749) (lf 6510321749)) (node (lf 140204310388927) (lf 8781370837496880168982) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1613957) (lf 3227973) (lf 7305766433879904206896) (lf 1613957)) (node (lf 12148088965) (lf 17046896712) (lf 12148088965) (lf 12148088965)) (node (lf 99740291179273090748661770) (lf 1144034163662995500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 65428391780423) (lf 8265123246295321624660) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1140957193) (lf 3244399) (lf 1140957193) (lf 1140957193)) (node (lf 33538393350187) (lf 1053941279321047068) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901350691461298487312) (lf 1026940573888315482) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 129207784521898) (lf 891820486613844036) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 100615582834835) (lf 116560313245780) (lf 100615582834835) (lf 100615582834835)) (node (lf 6863008549520194945170) (lf 102266662355002) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 1053962171786805338) (lf 135804116066455) (lf 135804116066455)) (node (lf 974947) (lf 7305793435686459179020) (lf 974947) (lf 974947))) (node (node (lf 87971467575436) (lf 100066028355612) (lf 87971467575436) (lf 87971467575436)) (node (lf 4765294659) (lf 139653278924900) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 1008922871206674504) (lf 140202833862875) (lf 140202833862875)) (node (lf 3514795) (lf 8781532967083465801750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325701) (lf 3457357) (lf 7969876249829001691198) (lf 92919001325701)) (node (lf 1324114368157466630) (lf 1008926173499752538) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928551710789) (lf 125356540854372) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407143526567) (lf 1144046260975435860) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940553) (lf 3473785) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 8264979100320919928860) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 139653413240934) (lf 5704933395) (lf 5704933395)) (node (lf 62129856897103) (lf 7674737322161552801800) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 119307817394327) (lf 117659959091286) (lf 119307817394327) (lf 119307817394327)) (node (lf 33539064422427) (lf 117659959361622) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385289) (lf 139653681692778) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 7305604288900155785236) (lf 2023543) (lf 2023543))) (node (node (lf 12819112095) (lf 131952670867568) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 139650057732140) (lf 125908377247941) (lf 125908377247941)) (node (lf 9371950412022486253726) (lf 1080983764853276744) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277077) (lf 6494019613846566944800) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 7969885240535582031904) (lf 548875)) (node (lf 8264866511433774596240) (lf 125356406407268) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1035945575865442438) (lf 954857684640268332) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859683) (lf 8486457149184428113996) (lf 1859683) (lf 1859683))) (node (node (lf 112710479093893) (lf 3490139) (lf 7969930297422576746566) (lf 112710479093893)) (node (lf 11879653513) (lf 92369446305820) (lf 11879653513) (lf 11879653513)) (node (lf 7449747535) (lf 128654940913736) (lf 7449747535) (lf 7449747535)) (node (lf 62129454227529) (lf 1144042962843156570) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1243008891726479364) (lf 123155503964256) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 62125695672337) (lf 8634031075386093895708) (lf 62125695672337) (lf 62125695672337)) (node (lf 118761551708308) (lf 131953610063944) (lf 118761551708308) (lf 118761551708308)) (node (lf 9372026984762366017710) (lf 8559955859918876213260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 120407194837147) (lf 131948912115719) (lf 120407194837147) (lf 120407194837147)) (node (lf 499741) (lf 125355600674888) (lf 499741) (lf 499741)) (node (lf 122610245066907) (lf 8855392020763685584954) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007677) (lf 7674737328758622568468) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 7231916403891613597738) (lf 1409392645)) (node (lf 15235080355) (lf 17047142552) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 8634031084182186917932) (lf 57729259970569) (lf 57729259970569)) (node (lf 1603338648727339076) (lf 8634112166567665778764) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1187975) (lf 3539301) (lf 1187975) (lf 1187975)) (node (lf 129204227498147) (lf 8633850931400998748188) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 1035944474608189524) (lf 16040845519) (lf 16040845519)) (node (lf 61030076604459) (lf 891789700288266252) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136283269) (lf 126455112589414) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 98967590600748) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1053958873251922004) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175194345) (lf 8191075021639542636556) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944730714125) (lf 139652338728971) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019320927797406) (lf 1026938374059753558) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6241820701) (lf 1144042960695672890) (lf 6241820701) (lf 6241820701)) (node (lf 2089201) (lf 7231916392896497319958) (lf 2089201) (lf 2089201)))) (node (node (node (lf 319495) (lf 3227975) (lf 7305793455477668479024) (lf 319495)) (node (lf 15369412781) (lf 963886878691082324) (lf 15369412781) (lf 15369412781)) (node (lf 129206509478091) (lf 8634103141776224976940) (lf 129206509478091) (lf 129206509478091)) (node (lf 108203214782563847118798886) (lf 8412724220483030745172) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731785) (lf 3342703) (lf 2214731785) (lf 2214731785)) (node (lf 11068532865973856059404) (lf 100066027700252) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 132506252353741) (lf 139652607934554) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315742797) (lf 972888578441543754) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782161559) (lf 125356406268004) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 117659825143894) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 1035951071812173920) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007699) (lf 7674737324360576057356) (lf 1007699) (lf 1007699))) (node (node (lf 2214846491) (lf 963856092365504540) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 100067639132204) (lf 5570617411) (lf 5570617411)) (node (lf 122610245099727) (lf 1080980466318344264) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293449) (lf 8191291199919214952470) (lf 3293449) (lf 3293449)))) (node (node (node (lf 756688309476966532) (lf 3211601) (lf 7969930293024530235454) (lf 756688309476966532)) (node (lf 127004935774371) (lf 1053965468308422752) (lf 127004935774371) (lf 127004935774371)) (node (lf 100344827939109294114947084) (lf 17047142580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407143297191) (lf 8412724221582542372950) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 954848888547246108) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 102266795786298) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143666798638) (lf 8560226073697495678984) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 119307280490633) (lf 126456051843083) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550665754) (lf 126456052383846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764505) (lf 963872580610621498) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114783975) (lf 7305631310497920057364) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966579355) (lf 94568201125932) (lf 14966579355) (lf 14966579355)) (node (lf 125358554316997) (lf 954863188104085548) (lf 125358554316997) (lf 125358554316997)) (node (lf 53332689952801) (lf 1053965465221333064) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 7305703374689027883040) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 7969930276531855818784) (lf 77978150488493595035746308)) (node (lf 1008894837687255184) (lf 17047126168) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 40136939708425) (lf 1053936877918814252) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913024067) (lf 8412679180088710447180) (lf 6913024067) (lf 6913024067))) (node (node (lf 918820095555379332) (lf 3318163) (lf 8781623065464292442182) (lf 918820095555379332)) (node (lf 1044931881915957384) (lf 1008898685977493532) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989319) (lf 963882482523619404) (lf 6375989319) (lf 6375989319)) (node (lf 132506789404901) (lf 8855491120846208843872) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 99516339626131) (lf 98966516588572) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 8265123215508996046876) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 981896881167351884) (lf 1761367) (lf 1761367)) (node (lf 9372022478413690945710) (lf 7231799293808627335180) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120407194820755) (lf 963886877550231636) (lf 120407194820755) (lf 120407194820755)) (node (lf 1432179320012783646) (lf 17047027784) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122060489244826) (lf 8412697184591615311930) (lf 122060489244826) (lf 122060489244826)) (node (lf 1711434935858593852) (lf 8560262109091584475156) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 10000343173) (lf 3277119) (lf 8560172049193664806954) (lf 10000343173)) (node (lf 12148088995) (lf 112160387203144) (lf 12148088995) (lf 12148088995)) (node (lf 57730333745161) (lf 8412679162496524402732) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369789637) (lf 1144042961903632460) (lf 15369789637) (lf 15369789637))) (node (node (lf 1302663) (lf 3309929) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 98966516072476) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750395977) (lf 981902378591273046) (lf 53331750395977) (lf 53331750395977)) (node (lf 109412288167125515646877738) (lf 909811795379175450) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7822230220957683957892) (lf 100067101958188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 954857690277511212) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1008923976489762902) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194289) (lf 8781415867995595816972) (lf 16175194289) (lf 16175194289))) (node (node (lf 85837127663780156267462668) (lf 1035953265466703883) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516145) (lf 1053962170847281242) (lf 516145) (lf 516145)) (node (lf 53332690001999) (lf 1008918473160097864) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162371) (lf 8560081966206000955414) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3408201) (lf 7674737344151785357360) (lf 1368199)) (node (lf 1026919682631073954) (lf 1035944472729141332) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 128656686547147) (lf 1144042959756148780) (lf 128656686547147) (lf 128656686547147)) (node (lf 128108608643239) (lf 1144037464882282580) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5436088337) (lf 3539313) (lf 5436088337) (lf 5436088337)) (node (lf 11611234445) (lf 981884784794615836) (lf 11611234445) (lf 11611234445)) (node (lf 1080987069898670284) (lf 1080987067951743072) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584194605) (lf 1044953869060997208) (lf 7584194605) (lf 7584194605))) (node (node (lf 6715326495144419672198) (lf 128654941151338) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855784546461073558) (lf 126455918166118) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348821) (lf 1035953270835429476) (lf 53332287348821) (lf 53332287348821)) (node (lf 13651140118577370775602) (lf 8560226075896518934540) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 2080595991) (lf 1053928084913078300) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 954862088592457772) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612319) (lf 1035945568885194824) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244301) (lf 7231844337501482516506) (lf 3244301) (lf 3244301)))) (node (node (node (lf 352267) (lf 3375445) (lf 7969885260326791331908) (lf 352267)) (node (lf 127005875298467) (lf 1053967667331678308) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 1008908583192756282) (lf 114912724082829) (lf 114912724082829)) (node (lf 8781695141208057757862) (lf 8634103164865969160278) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 1026906483658915868) (lf 12819243183) (lf 12819243183)) (node (lf 981902380739747986) (lf 1008908583326974010) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140203907735787) (lf 5682263784414951669772) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 972865490711134356) (lf 112155286896647) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911276699) (lf 102265856262202) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008925627905638552) (lf 1035930175722291258) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16577781943) (lf 6494019607249497178132) (lf 16577781943) (lf 16577781943))) (node (node (lf 1318945) (lf 1008900884732313644) (lf 1318945) (lf 1318945)) (node (lf 1026937276964839556) (lf 1026920782142144556) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 12986944728738600452128) (lf 1053967664244621384) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244315) (lf 7305766425083811184672) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 8191327234213792120864) (lf 1204359)) (node (lf 6644097059) (lf 116560447602772) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745223) (lf 8412634126500250615852) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369789603) (lf 1144034165810479180) (lf 15369789603) (lf 15369789603))) (node (node (lf 385041) (lf 3440993) (lf 8560289163674697580624) (lf 385041)) (node (lf 58827831894059) (lf 819749700650762268) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 1035940076561678412) (lf 14027448519) (lf 14027448519)) (node (lf 131957033582820) (lf 1144040764490956900) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 99516339658901) (lf 963856091224653852) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833297) (lf 8486511165991677591580) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470535) (lf 1053954475205410892) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129856716849) (lf 8781325796003048243212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981871590655615122) (lf 1080980467862077524) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 140200551866543) (lf 1080976072030158924) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321755) (lf 8855446063959214129210) (lf 6510321755) (lf 6510321755)) (node (lf 17114718431) (lf 7305631311597431685142) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1155205) (lf 3440961) (lf 8781541985277836836906) (lf 1155205)) (node (lf 15369412771) (lf 123155503644744) (lf 15369412771) (lf 15369412771)) (node (lf 50033081294923) (lf 8265123224305089069100) (lf 50033081294923) (lf 50033081294923)) (node (lf 61029942616135) (lf 8486466160781729382484) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695903) (lf 3457387) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 981883685282988060) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 62128917192777) (lf 1053959972629332054) (lf 62128917192777) (lf 62128917192777)) (node (lf 129207851638955) (lf 972865488697360416) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1252047976952643590) (lf 1080958477629521964) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12282388643) (lf 1053936882079842348) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 1080981570527821910) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 7674638245168773726220) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 86322065875085) (lf 139653412601867) (lf 86322065875085) (lf 86322065875085)) (node (lf 499745) (lf 1080987067146436704) (lf 499745) (lf 499745)) (node (lf 12913153249393488019486) (lf 1080976068271767624) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260675) (lf 7305793441184017317910) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205138888510980100) (lf 3260747) (lf 8781587024572645507120) (lf 9740205138888510980100)) (node (lf 1026919682631073924) (lf 1026938372986011734) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1679437) (lf 116560447832148) (lf 1679437) (lf 1679437)) (node (lf 135805324288199) (lf 8634112170965712289876) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456909) (lf 3375481) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1080963976596946972) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 1080989266974998628) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929301) (lf 102266796302394) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220062870) (lf 102266796572730) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288983) (lf 1053968768856572006) (lf 6510288983) (lf 6510288983)) (node (lf 1859795) (lf 6493929535256949604372) (lf 1859795) (lf 1859795))) (node (node (lf 6375596055) (lf 11275534408) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 1026919682630516780) (lf 55531042086981) (lf 55531042086981)) (node (lf 8265145767599913156766) (lf 1008926169741606984) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260687) (lf 7969876230037792391194) (lf 3260687) (lf 3260687)))) (node (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 7969930296323065118788) (lf 80999653353768227677749252)) (node (lf 8486322024707362447494) (lf 139653413011558) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 936861435992506508) (lf 139650460450874) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1908841) (lf 8486511200076538052698) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 12080701451) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 139648446300188) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429731860) (lf 112162400469064) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507192058031) (lf 6493920523659648335884) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269787) (lf 116553870278667) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 1008908582387449914) (lf 104466155454618) (lf 104466155454618)) (node (lf 1794139) (lf 8043699252721969889338) (lf 1794139) (lf 1794139)) (node (lf 974937) (lf 7231916391796985692180) (lf 974937) (lf 974937))) (node (node (lf 6509830161) (lf 12215287960) (lf 6509830161) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 7527109346167288709164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321433) (lf 1080990361923141704) (lf 15101321433) (lf 15101321433)) (node (lf 3391773) (lf 8781505950983259668512) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3211553) (lf 8560172043696106668064) (lf 548869)) (node (lf 123705863938201) (lf 117659825012822) (lf 123705863938201) (lf 123705863938201)) (node (lf 117661570228358) (lf 8633913990591875072044) (lf 117661570228358) (lf 117661570228358)) (node (lf 15101272225) (lf 7896161338824648720460) (lf 15101272225) (lf 15101272225))) (node (node (lf 112710479126669) (lf 3391835) (lf 8781623064364780814404) (lf 112710479126669)) (node (lf 97318121824393) (lf 98967322066972) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465227) (lf 123157382692936) (lf 5436465227) (lf 5436465227)) (node (lf 62129454243913) (lf 8634112174264247173210) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161240211) (lf 12080840839) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 8265096193911231774748) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 125356540198984) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773485231) (lf 7674512144379207122956) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85232590957989897410068490) (lf 126452897726536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124077) (lf 116559507521608) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 8265096210403906191418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007675) (lf 8781442893991406600212) (lf 1007675) (lf 1007675)))) (node (node (node (lf 872488965) (lf 3359035) (lf 8560181054193896308774) (lf 872488965)) (node (lf 1859747) (lf 126456052252774) (lf 1859747) (lf 1859747)) (node (lf 44535120437257) (lf 8043735273822407524396) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 8486529206778466173004) (lf 1876069) (lf 1876069))) (node (node (lf 647199) (lf 3424613) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 7895981168451274506268) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 981901279079645268) (lf 16040714443) (lf 16040714443)) (node (lf 1925227) (lf 693631316683603980) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626117) (lf 12215189639) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026328720) (lf 8855464061865049227292) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511405016791359471638) (lf 1008922876978135124) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312605488510795824) (lf 7305631306099873546252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18143888236565) (lf 1035945568885194763) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019321196298414) (lf 1080980470076670036) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510321741) (lf 8634112156672061128762) (lf 6510321741) (lf 6510321741)) (node (lf 140204310257855) (lf 6494019608349008805910) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1105927) (lf 3293509) (lf 7674701315354766327856) (lf 1105927)) (node (lf 15369412777) (lf 1008918476918358092) (lf 15369412777) (lf 15369412777)) (node (lf 99740291233317385855918090) (lf 8634085127377715462188) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61029808136231) (lf 8486484175180238897236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 3260783) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 1080962877085319196) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 1035947773143072858) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1071985919098699946) (lf 972885279906660420) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 118207768879251) (lf 117659824873558) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148162708) (lf 12080971848) (lf 12148162708) (lf 12148162708)) (node (lf 9076798002144061571270) (lf 1080983769551077466) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974931) (lf 7969876222341210996748) (lf 974931) (lf 974931))) (node (node (lf 86321998758028) (lf 837755302798901276) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 1080990365681320038) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 1026937269984591944) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178761) (lf 8560181045397803286550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001391241) (lf 3490125) (lf 8560172060188781084734) (lf 92919001391241)) (node (lf 1324114368627269638) (lf 1080983767537811546) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 42336231399437) (lf 126456052482150) (lf 42336231399437) (lf 42336231399437)) (node (lf 127008828350631) (lf 8265123247394833252438) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 3506553) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 8412553052910864777244) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1080992565509881962) (lf 6107619411) (lf 6107619411)) (node (lf 62129856897071) (lf 7969885227341442498568) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 119307280507017) (lf 119858982346842) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576050203) (lf 119858982617178) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288969) (lf 139654084345968) (lf 6510288969) (lf 6510288969)) (node (lf 974951) (lf 7674539170375017906196) (lf 974951) (lf 974951))) (node (node (lf 14966595743) (lf 17047027864) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 837769597792239660) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 139652607197256) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 8781415878990712094752) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 8191246169420499304480) (lf 286739)) (node (lf 1008894837821505688) (lf 126455918035046) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 44535120453701) (lf 963864884029227052) (lf 44535120453701) (lf 44535120453701)) (node (lf 6913040483) (lf 8634031101774372962380) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552835717) (lf 3539291) (lf 8560226107782356140102) (lf 112711552835717)) (node (lf 15637815465) (lf 918826693429919772) (lf 15637815465) (lf 15637815465)) (node (lf 5302214727) (lf 131953475846216) (lf 5302214727) (lf 5302214727)) (node (lf 7047258185) (lf 8855464099248444571744) (lf 7047258185) (lf 7047258185))) (node (node (lf 86321931657363) (lf 126454038577163) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703057) (lf 1144030864054321180) (lf 7583703057) (lf 7583703057)) (node (lf 972894631594852500) (lf 17047142472) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8855513644349823500462) (lf 8781316788803793485836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 102814874558611) (lf 17046757448) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094009373) (lf 126455112319048) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 8265105217603160948794) (lf 122610245001371) (lf 122610245001371)) (node (lf 893021) (lf 8781541973183208931348) (lf 893021) (lf 893021)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 7305703380186586021930) (lf 4630618117)) (node (lf 12013887651) (lf 102264782520378) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 8855392013067104190508) (lf 57730333810761) (lf 57730333810761)) (node (lf 1603340847750594628) (lf 8855473095452583051340) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 1302673) (lf 3359079) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 8855211860285916020764) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 1053958873117704276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 109412288176133265261609034) (lf 936825696562053132) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 6641530511650192507012) (lf 126455112318987) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840803) (lf 100067102228524) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881991) (lf 1080980471016194132) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192074449) (lf 8560009903114404757516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888187405) (lf 1035947767908483083) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371806279240076607646) (lf 139652339400790) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241755165) (lf 954875276826345544) (lf 6241755165) (lf 6241755165)) (node (lf 2089185) (lf 7305703369191469744150) (lf 2089185) (lf 2089185)))) (node (node (node (lf 581639) (lf 3260743) (lf 7674728336952530599984) (lf 581639)) (node (lf 15369347205) (lf 981901277200597076) (lf 15369347205) (lf 15369347205)) (node (lf 129207314784459) (lf 8855464070661142249516) (lf 129207314784459) (lf 129207314784459)) (node (lf 108203214782563847118569510) (lf 8486511196778003169364) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 3288473609) (lf 3408241) (lf 3288473609) (lf 3288473609)) (node (lf 11068532865974057410572) (lf 918834390011314204) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 123709085556881) (lf 1026943872423198816) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315742765) (lf 972891876976427088) (lf 7315742765) (lf 7315742765))) (node (node (lf 100615985488019) (lf 126455917895782) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 119858848399450) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 1053965470321688672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811091) (lf 8781541968785162420236) (lf 811091) (lf 811091))) (node (node (lf 2214846487) (lf 981870490875019292) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 837768498280611884) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 139652204494920) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 8560226081394077073430) (lf 3326217) (lf 3326217)))) (node (node (node (lf 756688309946753158) (lf 3244369) (lf 8560226103384309628990) (lf 756688309946753158)) (node (lf 100617059377319) (lf 1080987066072694880) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939107644646129676) (lf 102266661568570) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805189808295) (lf 8486511197877514797142) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 963856087936204828) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 918836590779400250) (lf 14698602707) (lf 14698602707)) (node (lf 13503521126143398363182) (lf 8191327221019652587528) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 119307817394313) (lf 128655075369066) (lf 119307817394313) (lf 119307817394313)) (node (lf 94905178124558541550600218) (lf 128655075639402) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509721) (lf 981886979388538938) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783959) (lf 7674566191972782178324) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819095703) (lf 954857689203769388) (lf 12819095703) (lf 12819095703)) (node (lf 116561924366468) (lf 963870387358842924) (lf 116561924366468) (lf 116561924366468)) (node (lf 53332287299617) (lf 1080987063388209224) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 7969786161343779700768) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 8191291205416773091360) (lf 1106053)) (node (lf 1335331) (lf 102266796441658) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 1080958476085690412) (lf 48933703852103) (lf 48933703852103)) (node (lf 6913024035) (lf 8855401037858544992332) (lf 6913024035) (lf 6913024035))) (node (node (lf 918828891648401540) (lf 3342687) (lf 8781587038866296668234) (lf 918828891648401540)) (node (lf 1400875) (lf 1026913084487008284) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 981896881033134156) (lf 7449731143) (lf 7449731143)) (node (lf 128108608659625) (lf 1144042963245809760) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117108525670547) (lf 100066028216348) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849705) (lf 8855419025868775440412) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775721031) (lf 1008918478931624012) (lf 52232775721031) (lf 52232775721031)) (node (lf 1974385) (lf 7305586270103599759372) (lf 1974385) (lf 1974385))) (node (node (lf 120409073901723) (lf 1026937272333533268) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 954875282463555660) (lf 105015911309487) (lf 105015911309487)) (node (lf 122060489179290) (lf 8634058113476532584506) (lf 122060489179290) (lf 122060489179290)) (node (lf 17114783983) (lf 7674539171474529533974) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1122437) (lf 3309887) (lf 7674737340853250474026) (lf 1122437)) (node (lf 15369314467) (lf 116558433779784) (lf 15369314467) (lf 15369314467)) (node (lf 99135754527527676485877828) (lf 8634040091381441675308) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 1144046260438564940) (lf 15638241477) (lf 15638241477))) (node (node (lf 1433735) (lf 3359083) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 918833290499686428) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843418185) (lf 1008923976355545174) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407411962059) (lf 972862190162477082) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1237015) (lf 954857688062918700) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 963864889532268588) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1026938374999277654) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507191877809) (lf 7010555458514021908492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85837127663781805736230924) (lf 1053968763756265483) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516129) (lf 1080983768611553370) (lf 516129) (lf 516129)) (node (lf 52232909938719) (lf 1026932871938015304) (lf 52232909938719) (lf 52232909938719)) (node (lf 3187075) (lf 8781442895090918227990) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 3457353) (lf 7969885249331675054128) (lf 1630343)) (node (lf 1026915284316078212) (lf 1053958871238656084) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1053962173398221003) (lf 102266796671034) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 135805726957799) (lf 8634103163766457532500) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5436219409) (lf 3359091) (lf 5436219409) (lf 5436219409)) (node (lf 11879686285) (lf 1008906382558887964) (lf 11879686285) (lf 11879686285)) (node (lf 1008921229322190992) (lf 139653010587744) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7315693645) (lf 1071975466825269336) (lf 7315693645) (lf 7315693645))) (node (node (lf 7895918115861830975622) (lf 128654940913675) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107989974220161190) (lf 128654941421674) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603593) (lf 1053967669344944228) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023651) (lf 8781587004781436207116) (lf 2023651) (lf 2023651))) (node (node (lf 4228112411) (lf 139648446955548) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 963869287847215148) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699579599) (lf 1053959967663112264) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162383) (lf 7305631313796454940698) (lf 3162383) (lf 3162383)))) (node (node (node (lf 614411) (lf 3391829) (lf 8560181070686570725444) (lf 614411)) (node (lf 127005875364007) (lf 1080989265095950436) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 1026922981702271034) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076843046387410583718) (lf 8855464093750886432854) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 1035913683047874588) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1026922981836488762) (lf 1744981) (lf 1744981)) (node (lf 132507192090831) (lf 5903624713299868942348) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972861642219094152) (lf 112155286896651) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 918836589839876154) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311374647448) (lf 1053944574500208698) (lf 119311374647448) (lf 119311374647448)) (node (lf 16577650871) (lf 7305676346494193844244) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509830175) (lf 1026915283241828396) (lf 6509830175) (lf 6509830175)) (node (lf 1630279) (lf 1053942379906416684) (lf 1630279) (lf 1630279)) (node (lf 12986944728738332016672) (lf 1080989262411497544) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277083) (lf 7674701306558673305632) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 8560262115688654241824) (lf 1335431)) (node (lf 6644129827) (lf 117659959230550) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964745) (lf 8633995055385167888428) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772475619) (lf 8412724216084984234060) (lf 15772475619) (lf 15772475619))) (node (node (lf 647185) (lf 3490145) (lf 8781650092559614853200) (lf 647185)) (node (lf 58827831861283) (lf 6862963500321660567580) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966989007) (lf 1053954475071193164) (lf 14966989007) (lf 14966989007)) (node (lf 1080992019110461608) (lf 8855491123045232099428) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117108525703317) (lf 1026906486007955484) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030800529) (lf 8634085118581622439964) (lf 132503030800529) (lf 132503030800529)) (node (lf 65427317907527) (lf 1080976072969683020) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129722695761) (lf 7305604284502109274124) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 981886983952629915) (lf 139652204912724) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 140200551866527) (lf 963886879764824148) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241869909) (lf 8486529196882861523002) (lf 6241869909) (lf 6241869909)) (node (lf 17114718399) (lf 7674566193072293806102) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 7674755355251759988778) (lf 13221601413)) (node (lf 12148121769) (lf 125354526933064) (lf 12148121769) (lf 12148121769)) (node (lf 58829979623499) (lf 8412697176895033917484) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029942616103) (lf 8634040113371674230868) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695919) (lf 3506539) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 1008905283047260188) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192721) (lf 1080981570393604182) (lf 62128917192721) (lf 62128917192721)) (node (lf 130857656139978) (lf 1044923082735419424) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1252047977422446598) (lf 12215287943) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12282388627) (lf 1080958479844114476) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 139652339515478) (lf 135804653068487) (lf 135804653068487)) (node (lf 16174948529) (lf 7969786150348663422988) (lf 16174948529) (lf 16174948529))) (node (node (lf 88521223348365) (lf 92369446961180) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094042145) (lf 1035953269895905380) (lf 4094042145) (lf 4094042145)) (node (lf 12913148743045081579550) (lf 139651667558472) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 8560262124484747264048) (lf 9740205138888510980100)) (node (lf 1368103) (lf 1035945572240769110) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 117659959459926) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805324288167) (lf 1144040763417215060) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14026940557) (lf 3408249) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 139650191818780) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 139653279023204) (lf 1728595) (lf 1728595)) (node (lf 62129856929895) (lf 7674728314962298044424) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84122774184073) (lf 12214919240) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 12215189576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 1080990366620844134) (lf 5973401673) (lf 5973401673)) (node (lf 1859763) (lf 5903651739295679725588) (lf 1859763) (lf 1859763))) (node (node (lf 6375858207) (lf 119858042962010) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150469) (lf 1035926881885274156) (lf 55530505150469) (lf 55530505150469)) (node (lf 9371954918371161194654) (lf 1026940568519524424) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293455) (lf 8560172040397571784730) (lf 3293455) (lf 3293455)))) (node (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 8560226106682844512324) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 1080992563630833770) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260748) (lf 112162266251336) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129454243941) (lf 8634085152666482901082) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 9060286475) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 7822338307344378200092) (lf 12819226791) (lf 12819226791)) (node (lf 12544182333624451366932) (lf 116560447045704) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203773485287) (lf 7010429357724455305228) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 50031738724379) (lf 117656804573256) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155389082) (lf 1026922980896964666) (lf 104466155389082) (lf 104466155389082)) (node (lf 51133398212635) (lf 8412634134196832010298) (lf 51133398212635) (lf 51133398212635)) (node (lf 860249) (lf 7305703368091958116372) (lf 860249) (lf 860249))) (node (node (lf 10625756950164884652048) (lf 102266662223930) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821732469624815622) (lf 7822257251347178405932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179297) (lf 139653412601928) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440925) (lf 7305793446681575456800) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p43559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482e3f9884aa3db0f2c8f65173a2e602aa904c2e522f5481e2d790cca40b03ac42648eb909621664758858909b0bc4060405f809202ac3eb88e90f8e017c0028262863b0c7406047db81561f5c3ed88e911b61f1c426805d000e0fea901c34d075d480602a82f3018147fe0eb807323fb03d40a051fb8dbe380a8fcc5e70b7947d62438049079647d28fbc04923eb106c1fe51f1a3e202aa8f9c86b0985460e8c180aaa3e31f6c3e4805e8fc31f8405551ef809204ea8f6c6ad08911eee02487baa2fb1f5c0554263a2fa098a46cc8f111b21d528f5c0cd05be462a8f4c5ed098d469e05780bb0dde1c5c194518b8092469c44a881304c2003c002918aa34f01243e687ef234d45ce8b98266906b232441a51e78e7a0c928c8c2c306411ee600a80ab23221ee240cc8951031479602981f10a66055a422c8db1089214e41c8852a3c71cc419447f9912a1fe23e0c7c10155478601e82d523bf088c12947d98fb202aa8eec22104a5476e3e487d4a3b303d409c42a186ce0a828ebc59d09ce16cc2c2516f80aa45ba8eac2f5075520a6478882885af037416b83208f7f1efc43951d385e609e28e8c79511be23c447747c58f8a21f28b7c2f322dd473e26e85f2910f23c444348e191c623823efc7df015521de4788876a39b09bc1ab51cb84e60d5a8e4c1ef06b506fe06d81bea38f128406051c5895a17828e1c03500d9205e0559191102d47062fd854ca37f08643238268a33f236c40747c991b61f220a0c04b0156467c0a051bd81ae02aa413c8fb104d46ee07486050425208e40b882306211f4e47587d2a2ef45dc18850cd8eaa1e5486688d6a30b1d548c288a2a35f01d40268219235e0a8c406919d91d6205a8b9d19d101d202e02691ae8f831f5c47487d08f7f02ac3e087e08f6f202c40987b70f7e1f1c4289172a3731f6c05547bb81561f5c3ed87b70f761f1c4269173a2e6017a8dbc0ab07fa1f6c8dac8db109946ce409889510a146c625285e4a35f086413151ad879614842014169806a05a28d5c0f5233546a601b90e08fd702ac3eb87db0f6e1eec3e387eb234f016c0018138a1d300dc874482391d6208a8d2c49b0181468e8cf80aaa337466c05551a191b61faa8cfc7eb233b236c3ed519b8fba444409c48258f7e20928b9c00707f906fe0df91728fcf23a43f3517580b602ac8ba87c68fef23243fb5187a30e202a8ccc1d5027101a60288068a32f23a440547f391d61fca8cac223058121264748848a32702ac3f9919191d61f628c7c7b7100a07fa8c1d1830fbd463607b81548fdb1fb44648810a31704e402d91898fce461e47487c6a30b23ec46b518384c246063df8812a2ff0bfc1ad48b991e222e28bec81301561efc3ef425d85f60af212ac255003609728bdc21904c145e607f81a2a2ef02ac410917591d21f5a8b9c03b012545c602a82ff22df088413c406d80a201b28b6c05505fe088413d48d18e4a1f0e3e188d0a2d700e487043a9896211ea1d3c3a901760e9a8b4c567097a1a44896422b845608b43b147c58f8a239a8b3c14d06b545960438482a2c70f3c24151618ece1a243c0515f82fe06c28aec11d229b0ccc1a345f58f2a17d48a688eea2b74414011515990f213f28abc03d04ad455608e9150a2a704ac2865151866a0d1a8a7c5f110ee4536478889aa297081408f81c2a29313a42b69147823e14328a2c335024a0d1a8a1c7ff10f3238c43c5141820a1d8a89fc875110b23ec442488191f6220289ec37d06fe0d0415d513b8042189289cc0870412071289bc23105fa0aea89ac2fb057144ce17c82baa2630f9423d512f889e11ea896c7810be2137647088e31139135626a80b309b944ae2ab912989c213ea112c225224f088c1c0512586fa0e04111912385f60aea890c5410a72042288fc4a308b5447607b812e9c4f389c34586811c5d389e71586851c4d446e88d8eeb08323b9a88dd1171dda107477251198622202c4748820841b02cc05e820ca22f10bc20b8ee8a22b015c2048773080d05a602880e102d201a2889c84f222323243f6510f80ae128c886c4090cbb194c32e8762a21702e401151098c62441e3ca88a711c623ca882c225044e1d8a2a4c7730a92440e02b84a30811440602b84a3080d43fe252845aa1fb12b406050fb81fa13d287cc7570eba152a87bc1e70bb943d6070805102de01a2448c8e9112143ce07b8130842b02b405a8210841f0854057820ea1e31804877c49f09b543b605d8210a1d70144071828d00d543a6028829100d5439e08882390045439625184528a9f153c3ac8548a1c712742efc0570811176e2ef80bd0bb5438602880e500d5437e0f38601093e178286ec051093a102286dc05101ca01a286cc4730936114a86bc49d080d435627890d384a208f401150d18b06433e3ca8885219b23ec47650cb84520ae2864c8df114b23c445250c78f2a207446988f4a18b1d843ac827306b5430e3b0875903d207ac1ac50c18f0a168421f8588a17f19b485950bd8b3a161285dc107033939c685d8e530ab239c285dc55d0ac63902617c38b185d2abe1c58aaea17313b401150b7848609345ac50b58daa0c2c39550b384520be413f50b18b3a1e142d984e70b0542be36985a708d542b68558d010ace34d2855c55d0abe3412854cb690aba2d92853c30b0daa0b22852c3f9086d) (q (ReplayFast.packedGroup 6 0x22dc97486b50dba1d441b88973259e1eac1cd896ca5d301dc03a86c90d650c7618a831ca58b167c96252e792e6064c49152e5936a091c4a852e382160d1c4a852e1855e1b0296fc37112e54b768e88780a5b70abc1bd52d9866a0dea96bc22305754b4603b807125a14b5603b8075258d4b4e47088baa5a312e423652cf8ee225b2966c07300e20e340d9c1fb03654b2e47088790f0213ec33e83cf07ba18e44da52c9893e134c06052c78c221ad2962c4e30b114b0e3b787aaa583013442891b5230246e40058268a57f0d9c1ca527581d249d295ec7d310953cde17182ef1e6d4a9625481e10a724a942c682090bb94aee0f380e924294ae6025852111f6444c09d52b7805a012c06392b711ee1f463f387d0a56f06bc03e52b58056033c216805ca567187c35f52b180561054957c3fd255b483402e52ab8b9a4aa62778592a54f07a407f819aa54b163485d51e7851e479a951c2f50641201e03e880703fd4a16071803925094a860ed8138a53f18dc1f8529d89de17042c9529b82aa056c299817aa53303e40f081b903354a5e12a8257066e0d1a94ac0cb005e11a404052938336067c0838592a30701cc02682eb03ae460a948c623004519a633186690ec54a3e3128762a51b0bd4193481780ea0b9c1b38816a51746741525289a30e09a28c7d18f0fda0982943c4e90a154a16149806aa50712ac2ef52818952103293fd197241149f63e78873098d49ee30d8638a447014c91152798f620ca293bc57d030d49d63008210a4e70eac938c3ad06760e02937c2f503e6485a87ec1f321f949b637b80c0a45707bc029922aa4d718ec2ef526983fe01fc403c7d3100d499e01b806aa4bf12b492f526585be18fc38d86eaa1fb0c0c87e52638fda099a930c71d0dd9497e3d4924aa4bb18d43b1525b88d201fa92cc541080d495e2f781fea4ab14bc20352538862018a928d10504ad493e02e800707f5446616f863f0e364464134524d8a4204ea8f9c8a123e5492e1818712a493089412947e58fca0052923c369219949163d485e4a487441412d52418f92017291fc7a9075548f61e283fca47703dc0aa5239907e1e5291bc303246b12ac060482385ba208c1515233a33e21ba914c7a906060eb290dc02102020d1c12d51ffa4121fb48cc51f78fce46628f7c0d900d547b607a81cd0faa468409c51eb81be11e404b47dd806e1f728f4c05b231246628dfc3030f3e0eb28d9c8f3113e17c28d7c0e909ad46b643388f286bb00dc034435586aa1d6c1ae51a7a3660ff28bec499234d1f0603887c0a2e70134131511b809a45ca886c05722191ede02787b68a9315242a550e78242439a407c04d101d0a8603a82a0a22f122c8f450bd80ee47b2857c4990b7d429e17591fe955f013c8df48fb892246b247cc67d223523de0e7922891eb015c90d48f1839e47ba477c1cf23d523a624491f691c70b948d748db8862445a02dc04900b50186024806080bb012402e40638092018a359c7830d651ad63c186b48d631e0c35846af8f061aba2c3c7850b0d160e3c2858284c30134130408180e20202151c075054506160398184830f01cc0c343ff809e0ffa1fec04f07f901f6038807c888b01dc22243fb809e0fea201c04f08051006027840084cb01341324267809a099a09dc04b027504f6025813c827f012c09f4139809604e2221c0770885111e03b844680ff01c403f48d3897242ba152c0750549112603b844886d71e1c1b545898f0a16222c2c7850b0923363c290bc86e31e1c1b8436f8f0e0dba1b6c78706d9232e1c68aae91930e2c85348a791c6229a460c8f111dd21864788860903723c440d47fd91e21ff2459c8db11651f8e46d87e2914323a48be47b591d21ed2420c8e9118120fe420883e90632104418481f9082207a401c8411005227e450889e911b2284446487d914221f2433c8a110cd20064508800917b234c45e48b191a622c2432c8d310c9215e46988569153234c454475591f61d5245bc8fb116d22be47d88ae907320e446648979072225a439c83910e5225644a88ca916b225445a48939192224a441c8c91105202646488088f2b23e43ca48f391ee1e52477c8ef0f2923b6476879491af23d43ca47bd91e61e523aac8d70ea900563de80148f6b1ed400a5209809a48228ccc0f5009646628e9c05523a5475e3c291d6a1af015c86b50f181d243c285fc055217d09e602a827884ff015413f427b80aa09ea13ec05504f90556029815482b3014c0ac415b80a6056a037c05100dd055e02981568817015c205440780ae101a918c0e521d143d601c90f4a1670154859522f8f5a178a916c03301b201a2915c303238d46360f1805302ba46328ecc2070f652076469881ca37b186c362518f83ae01348ec4409803a1022206c057081945ee2f085e3106f13bc2cc4833912a20da409c0cf23151fe63fc8812901f0bac0eb836722f60e5440788db1065217e41c885e8faf034c03b91bd0bde463c3eb522981e204e2913c1ed242d01ae028806aa44b03e401150eb806e43aa911c1e3018148860a28108a43f088412b4817902e0a9290ec03921b509a602682688fbb038403440ab8fba02aa8dec4872379486e0759219893a030290bc0eb242b127c06047c18f8202023f2c8c90fc9484e0249174a4231c74261520f80ea0502906c8490f8d) (ReplayFast.packedGroup 6 0x4dfe27585988ca319443b1537d91ae1f0c39148d191a2235a9bdc8d7115218a29bcc8bd0d614d763c3838726b91c9e46b87c30e4d4dde347936ea6eb21f427e53738f8a13f28acd1590f794dc696a84faa6df1e0446f936d914a23043a5862aa6d70be4114827aa6d3462409c536785e60884140827aa6cb00fc04b5363829a13a49b0c54b0a9a4d7e25485dea6bb1b3c14d88ed104e0daa9adc22f04621d8a9acc34126af1d8c1188380a6ab42c42ae85b3110e226c2f9535380ea0b743ef535184420a1413d534f891e0f2c20188eb91d611229a6c5ff0bc54d2e24983cb0c8e100a9a4c64708014d1e97c845aa68b01dc24888a0a6870bac0ef91b8a68317a42de5083a10617a42f79004a107420c2f69002a67f07ac1bb819aa67b039c0f280c0a677039c0f380c0a67312ac206533785e20b4499ac2230571476e0f291daa6671a3c3458dfca6631b44980532f8d0a1a243408df6a1471a2485190290c8e424a993c053264d4cb6277882ca65715ac8a9c4e922a54ca6308862ea55b4ab41fd532780ae153a992c0e901b63c1a991c04102654c86336827ea3b70bd41d2407da3b601f298fc89f11e54c7617d80c0a6371b0488f531981e203d477a5317820a068a98ac04500454c4e3ba8762a623022416c530f892e18f41fe530d83d203fc0ad530b8a5e4a028d1c1cf234604fa984c1eb06ee4c1e17d83a486570ddc89a4323865602c4191530581220722981cb590d162d4a980c60f0c554bfe270855509f94bf645788a2a5f704741a352f989de165297bc0f903354bd63ca883106dd4bce17d83aca5e313ac28552ef914e22ea976c8d70f861caa973c0df012d4b7e01f847707dd4b5643e88f2a5a316742f952cd89d61432965c44f25393ad643b88a50c521d3c27d49bd89d614424dcc0910326071a4dbc3e50a211ace47688b70d6526d60a689b38eee15424d7c333125d269e3bb83588a1f13a4287499991ae22f435a49918eba262631c8973808a0fba4b6c4e90a191c7e38f89bc92a3064c49dc44f0b3124be3bb814d06b1248e1578380921f16c42ca49018c361afa447c44f0b2521a644d85f0905f1ddc0a6856d0a9520b60c9859490570bec1d5471f8e3e25441c5893b047e24ba38fc7ad13721ebc4d9807700e21c7c4168865105620bc4c8846d89721b4c236482f911e26d441587af13661c7c4178801259a248c41387ad13722404039807700e221a447686d50d9224ec4db8091121e26bc22791bd09023c8415683e90322008a487c7af13661c7c4178801259a248c446807300ee4b148eb8999134e4524487486980e601dc3c287870f0626bc4b98869136d223e41587af13661c7c4178801259a248c41688bd10ca209c3d689b900e601dc36892d511da4b444db87850f0e26444d7897310d3113c0c98eb490571c7c41588a711c21eb44dc87af13661e3c2d385a51322266443483cf07ca26d44c4868b0ace1e043a2862890d31ebc4d9859d135e16944cc84eb0e3e20bc40092cd1246144409589508e3f1c7c4da92df259625b238fc7af1366223c46f87fd259a248c473889f1172218445288e10e3e21a44d785cf134e15743ce85b10f5a26e436892d50d1626dc97385f10f7a4b44258874b132244bc974c3cf0c514b9e3d689b90d161b443d789b31202169c2d289911332113c27585990d7e064430686230c52008c1e792e58252144296fc7af1366223c46f87fd259a248c43489af0e3e1e6448092df0b4e16944c8899909d60f9428887630252045c971c61d00454b7e3d789b30e3e21a44d785cf134e1da42d887ad137245a44c452cd8b524b32447c71f10d226bc2e789a70ed21ebc4d9855d0f5a26e43c0868b25ca24ba434c71f0f321e742d887ad13721ebc4d9807300ee01d43c2859d111e161c44688f30daa1b44364893b136a26dc30d87630d820cb415792de8e3f1ebc4d9807300ee21a44d792e313324b142b1888911c21c7a971c869135e223c97188df0e3e154c286890f024a2542971c88f0f5e26cc2ce87850f5a26e4480807300ee01d444388c10b12475c36a86d10d921d4c4d3893b136a26dc1b8876f0c3625cc3b1834306824b3e12780228e3f21a44d7888f0f5e26cc2ce87850f5a26e44b6877125961d8c38f897307361eac1bd86dd0d7226dc36492e9116e23b238fc59d0f0a01cc03b807506de0dc43a987490b121e044468887076e23cc44d871f0bf14b2e0398075065a0cec96f488f8f5e26cc2ce87850f5a26e4039807709be1624444888f111a221c43c880311e6226c96686d30daa1b444918991127626d40488f51133213a41f289a7090616cc2ae84b10be13d462b184fd09f6042c1e781c9090607d425885f890d31ebc4d9890100ee01c496789b725da21a426f875d0ec213bc27589a7133215543b492cb1322113c2cb86c50d7e0bf438292e30ffe4b34491818d0182021c2b98f50a5c721e497184fca5971eb44dc87af136601dc03884b90da64b2c431846c90d34bb43d689b90f5e26cc03b80710b261654227899109721b4c236886910ca200c46b92cd0f0e4b9a976c7af1366169c2d289911332113c975c4eb0b254b3e3d789b300e601d435392cf0b521694491899909d616540c9897306e225b4196877112a21d8c09585110c6a18961138624a59f1eb44dc86c90f0601cc03b807511da))) (q (ReplayFast.packedGroup 6 0x1e0c35954bb98f20e2456254b98f0633a2a39d42119b61b2466e54218da21b2c673539983c208428a1c5ad22854a7e2d79398900f011494f40c7818e201a94dc1f12535205e0eb8816a43703dc90d5269818e49a2927c0d1249d4d0e0269342a683122c9a053638ada4d8a95cc1dd25714afe17392bea31f0bac8c7481385be204a527c769149d507e2589472a2bf0e248af53ed85f24fb23dfc4210f7d4f3ea0f9420a75b07649e753498d964eb2999c4972691496e34093328197032c92d533d85ea4cf29a6c1e72699479e07591e685430b9c150511781aa445a85ec48f217942be0ef90ae955f0ba455748fb809e23ea8eec28323b9518e0229462a89f07b4a27543f83da50faa19c02d28654f160f193c4a6531b2c994520383de480a9c9c6c927254cc633f9330a6430c04990522983e648a297fc5a525fd49d60f3927491ef012c47b53d383da4f4aa25c655289547be01991eea26f1ae489b50cb85f2432aa52d4a52966025aa5bc6990bbd52d60b2820ca967006ca58c2bb017e1152a57c6470f6d52b63a78588a957064c2cb54a98326529e2ca8761070152960598454a94712b417e80c0a94312a492a48638f022384431549f8326517a863d0c70595527619d8356a9371da43c05499a72e4632a4bc02100320962a4ac7db00020034956549381ee00644b683f2a9231b44314548f91ce4eca957d2af04c952363af8676a917033c3db5489a3120172a43c76106b5477601b91dca90b0cd41be516f850245baa41c3c507fd520625382fd0d761c3a3dbd2af0f6d51fe25681f30f521782a3ec76f09de173c2a3547b8b9e4be2a3cc041026951de12d831304b151d634586851b3d38a6a3a94770da61b447145477a8ea3a7c36b8e32a8eb1b2436686cb1c55293e2ac84e10a4d272e52785a3139551ce20d9434a3f747ec6ff4b8f8eea186433848f98d0a2e3a10ec21d11f151c60718328a83b0e04168912491b7087477688db1de10876a0e821ca8df1ddc2a0835aa8db1a445c6546b9bfe0f5c7184e2d9c5a0f5c6fd5469a65e37ca03ecf491dc6009c03e53d3820e4f4aa33c7ed027d51965518aa907ba2a92a31c28f05a218dca30c22304ad517e2758594a8bb07b497b515f8b46457aa2dc76328b3188401154578b4a158c9b743af87020ebaa2ac659250544ce1149132a8a70bac88d407d818a01f402d5451819a016aa27c4a50b1e178293cc0e724f2084aa26c1ef07591c36110827e8e171c2c05f870ca8971d5c3ae828904560bcc13d5449807e024aa23c6d70c514f8632393e0a88b137c27d54438b3e138c27d5269805a49a298fd31f0bf151062fd857d0bb950fe2c7819ca87b073c0698140a877251c1fc894ea87307d42fc543783ba4932a1ad435084e10b48475435a0e610cc83b5433835e031c03f5269835e49a2a18c6390eba1442a17c57b0af213a4288541580ae01543b986768f7f1064a0a44c58f7e1312a16c05700a61d743ab85508f8b1f143c0542b8fe2225c2de54298eb61542a13c7c509f5509606782df114205043e3800300b5508e20e84291db95086a109075086a41daa10c42b085a424aa0fc4150842107c842541d883e106c2109098a83708648b9480b85ca202a9b1c77726c526a677484111dc524e64d4830b12714f960c993e4a7f71dc49fd47558b3e4e0210ec21d086210cc849421da11a10d4847421b843a086c3aa54198eaa2372a0bc84f236a44448dc8009027550562098edea8271844365862aa8231d743ab854ca81f21644064f1f8c1e18a233cc2eb231519d633c87570ce906b60068402834f069c7eb81ad1e4d069e0d781a71e3d26de27489b6a81b1a543b993f6a817113c35f54098122120a8fec1d523f9501e2d285f2a55f004c00292aea80b1b449c6540382f205dca00c11d04294ac61e292b0a7ff09a43f6813aa7fb064c0e153fb80aa014c1cd833b06bd4fe602a805306660d6a9fbc05700aa4fd630c8676a7e74e84434524f8f96213c20d924ea7e3001c02e53ef8d761af433853ed84524dac18d82baa7d70b7c8b947b78f6e09a29f4c10501f6070a9f3c2c127cb0cec1be53e3878a10441fd53e185da09a2920d24110dd4f7e422885aa7bb442c2ef53db8cc24d429ecc0bd0166059410953d78e02187c338520385fe480a9eac0b301621ea438a53d38b1a068a9e8c22b04f14f3e2c08186a79b077c1778394a797075407a813aa793012c0ee87dea78f076c0788138a78b05740ab53c38b1e43929e0c04307e14efe081853d02b54ef60ed813a91c7112c955430d80ee1ab410c917304d2238c40a830d10721baa9ddc4a70d6e11529dcc8d7117a1aba445c8bd11154ede513868114494ed646f88a50c514ece3b38780a76313a49d7c7770ec54e9636b93a4a75b0f649d5c6110c514ea60a68777274f13bc2c991030aa14e961eb868f0c514e8e0f2931ca7431b442d285610d1a4e7e1ec8eb4a7330e3c9cc539d889e12029cdc61b05521b029ccc6db00f611c646b886508e14e5e3bb8546a72b113423f51ad8b4e46b446953938dbe184c357539181220b628a1c1b7228614029c7c57125994a2601f809890eb4a2402e452590ea22042924f15a71e3c6c22f8f14a71f11842338fc0a71b4c7c2f9538b8ede152a9c4c87d09f54e1e46f9160a70b15ac4b653838c2218aa9c0c4e309f9) (q (ReplayFast.packedGroup 6 0x33a2aafc68b0e49557633e8670aa471ebc14b843b260651cca8a95572aa65564a918ac10ac6184434586b5117623843c087652ab72ac41cd87aaaa470e343c186b3133223043a288df0ac607eca915559aa26531c66e555798d255561cd87710f56554e253845aaaa3183c33f86d126f5553e25e931eaa9b22e4aa5c8cf0e45552625e8c8caa8f0e641ac5535a9a6540aa7bd4f72a6937062ae85671b81551601183432a8713c43b154f7894e132ca7b54bb8d961844a5d9348a9ef0b44a7b48db8aa2151c0a3857a843b087446d513f89c64b1489f84faaa83537ca638c88a9ef53dca9fc2d5090554ae6668ac92a563302a9ec4f102a226caa9dc3d91d6a237aa7bd4f729d154e644690b0aa6b155422d50a38aca428aa14d535054e03049d181e328520df2a9bc75b06f954d62688482aa67332466993551979543e06b91f2aa0b5454a8795050d961844a6386b529be22ec4539348aa631ce42414899910a2262a97c38d2a0554b61c694c7198a333c65c952b83f64d52a93c17113b15456a7794ecaa0b05c450646098f5a33a22aac6090aa9532e2b185028c130244a8295150322532c111951d008201149828609281154560e3859509e6088c020951ca997532ca82844b0322088c160951d01620114a84c4db281154160488193055626e499681c50b2a03f49e287590ec2541402a835b127d48e691c83c2aa0b010401154cb8896532c63e8091038e07142ca80fd0f62549400d950502360b04a68c0bb0425532e2258c7d052e10ec0c882232a3a093c12087ad19d2540c1c28b44a9774bbc35a4c7d81220a9c0c982ab13724cb40e2859501fa4f143ac8761259e0df43d693a303ca0154a8a455598fa1554a5d54c58dbe397aa5dc59509e6534414b843b2a4e532a8cac3f90c95155663e94d10b2a13cc3ae875925f252ec2aa94dd089610ec8ca94c5297a1e0c203867b2a1233aaa94c7810ed233028cad4bd0f620a5c21d9503049e088c8ca4555a9a252f43d7843b25f21654a6887ad09e60a5c2aa9527849e5496111951ca9931b24a714555a98e1e0ca3994c9158232e466e86b3118215543b481fb11be548e98f87190f0154861ec912aa97731f497c859529a252eaa8fc4070cf554761609519816e008aa5dcce909e61ebc65e94bb12aa52fc66985550f5a1da4a8c824f2a37088c011551999ce51cc66d88c10d1653d28b1c8f3263e21f4258916309f5545e43e88e722c154561ad83aca9a316543b0837d055613cc14b94d0aa270e3456354d1a9a2534c21d895b0046093ca88d50319d153fe09a94ff0045543e0b88a10a9a30e6ca86843b18d2531c49f94d1004554361c68ab0a9a3093c6325195826a008c10a950098fb05f48ca87b10f5e5344a5e94b908760a5c6748c7d19d553463d794d0a9a70e3456454d185560664225895b299e008c267808929a54b3e05680892a0a008a63ec6c90f2a2664418875106e231f28cac17d232a4b3c21d829718ea2afca5f8cd30712534466a86c90f2a2664418875106e153463d68cd6a59f53444a592ceaa170fa4241550589a2534e0228482a9a30a5c21d8ccf157e334c1c694c6a607333c55f8cd328e618441c68998a347012c8d1519585aa112c8ca9303254e5364a6d94dd29ae534ca8284db08e61ccc39c93990c72090c3ab861924ce4e9c881857302e6534451b90a314a926663c18998aa0b534c98194db29ae112ca6c94dd254e4654a8284daaa131b2446b88bd27263392a83c1fb263d541623987330e7218e42b182430eae186493393a7220615cc0bb8a0f21462802a69d303089653648ca8473052e10ec26d87390f5a4e64a65843b297a534ca81d4c719bd534e66d8c8d0d1e534aa61c79511ae20c445e94c2a6074654239844b26064b3c00b94d7015a014c02884db0e724e6431c8243285a15cc0b98902aa03014ca7fc05102e2241a967c2ab03324b3aa7ed2d327654c0e8ca844b052e10ec9818945299e13446558cb1195e51cc64086110d1a1ad4a7dd2ef0c5553e63458afaa6070aac1bb83790332465423984b10b22112c14b843b24ba533c01180e909a2010412093030f6553ce1df85f8a9bf0e3455a5303a8e6158c352930329a6537c3b787710ae64c340ba9085141a53ae1ec8a00a9bf1d8c3d5860d0dba1ad445d88b9114e233c315872319b9534e5628cdb191a07ec1ec9006a4bb5384a6f5195a9d6536ca6b94d9254e120c2c894f324ba4e648ca87b30ede1dc42b994d2a32b465499b94f78c6e1d028cac2fd232953d646f8780a4bb4d6c16080b70046041492e54f3a9b60fcaa78c2fd0e8153ae1558199090653c41f494d7004602b49cc805300a253ac0b8857aa9e353a424154ef871a2ae2a76ccab298e32baa75c05300a205cc48354e9808a0fcaa73c38d15893aee5628ce7191a07ec25e8ebb263d53960fd81b0a9c712f497654e1871a2452a6fc94d298e2552a6ec22905f20b02a6dc01b00320b0405d819aa9b302c405782c10042066aa6bc0f9026953564708780a9a705d44fe54d18aba2932a64cc75199e2afca5f94c919a5533e15381970181533617d933f03d6007406054cb99562ae46388caf297e5326365861107122662a63c7830d9618444cc54c585fa1c42a61c6b50ea218441b88c76a98333a43658cdea97f1e1c3c18c78a97b0e341c28ab28d67) (ReplayFast.packedGroup 6 0x184436593b8a6230c7498880c0a89b041c885845aa85352642a753938ede1d8a981c49b09b54b4e0fd8a6aa4bb4974106935529ee5664a8d420da4ba56649aa82ab041a024475d88bf2b153aee85c850d022e008a55dc09105564d54acc90b9054e447ca4988bf2812126c26880c1031650a40e248bf8a12008c0c781c6836f237c3fe81b68c134e4c9699572841b497410683e508b6126ca9f420d852e10ec30495350c120834155925d26aa566485c829708765494981952d298e4b1c1c69579117e54e455d48bb8d161a3c6474609a2c61824106925d052e10eca6d9302841b5474155925d26aa566485c82a7223e0a5c21d94930aa615b42b580232a4a0d0ca9e845b09360834a26876f0ec6154430680f70a220f3c75d94732ab2550435a86911176229c9d58c64ab371a2c3478afaab330f9c047959588b6126c24154938a16153c1f3949300455496a8e82ab054e497414b87ad2b0a1824a92944d0af20a9c15593552b29565e0899220aa4b4d5488f843b0a1614341e7847308b6008c05981132a4a01a4a9686cb298e4b1c45d88a7275619f410e94deaa5b54b4560559588b6008c05e834302260df40848145075951369aa911f0ada5494a26558587ce023c22d84cb09055136097944caa4b447c1a1953d08b60df405e83aca89b008c1a181092a7a51341be49d583f6275226ec5f309ba1e02a8ec2ab24ba4d54a6690b924ba533415593552a3a4894a9283e50a2203e40ce812f015e02f42b89594aa4b4974acb829708765494ac295358f5e54d2ac2d25d2b2e5494a8e837702fa0a5c21d87b32aa61eac96187652b0a55e4aac93032a8245a41c685b315754896912850cab0b1e0ca3994ad2b09565e0f09533033a181c07c850caa4b547492e9163299a0aac9aa8297244a10ec28685110aa611cc75dd4e728e63aec981551da4ba53349aa82970f5a5474a699524aa670784108952f8166116aa92c7ad0c1210eca63952f1581547615583e5244a1442a6dcac503f654caa66c0192ac6067292ec4eb0b2a4974a60819125ca5492a61c38518dd4b961f392e4a98313ac2ca925d299a05f414b94c301f214441f294c0a98713ac2ca925d29b65492a60c43b19d252f4a5f94c129855336275859524ba112ca6681910f5e1eb411182c12a3a02c41f39508a99b13ac2ca925d08960a5ca6c94db299a549401080f90582144417e83e50f561dc421d94bd18d2531c632525d889610ec0c9959112b602b414b87ad0f5e49741f2959589b654faac8c199055613ac01183e72b1f01042885559aab2339aa7bc02129ed558e05e845aaaaf07ac1d54869910e21a2a91c5651921458e3d78ce88aab15548b19522a8734ecc6725163a2c6155435952c78d964b1a7a8c17d25891ace15582970d661e447a8958d287233a46668cb3012210ec27195570d6a1d146758c910aca1a44ac88780a8730aac7a886b30f220a9c04882972aa61ebca1c89452b1e562aa1cc43b2872560c630911f2aae1ad430686132ac6319a7a8c6b30f220a5c21d8f5119d232cc66695570d6a184466f555789c6024421d88bb117e21e444692c502fa071c0858501079e562a7a8c6b30f220a5c21d95572aa6560c63087af18ba02442718c650c221ad445d88bf10f2227c7a88c62ab270804060556d8f6232a2a76c20502651ace1558297087653b435994b92b1a33a4ab68cb2ab23237c43b888709fa4b14085817d038d563604887b12b16563c9aac0b908b51acea7682ab054e024488f829708761eb4aa994392b1a32c436486b326aa2662ac6d5830f5a1e0c3d7958d09c631ac36488c10f7a1acc4cc889b10f21b7c3068f512ac63342ac1c39b2b05563e1f4845b004602cc05e818f038e07140878212ab1b1e0c6618ccb0d9223043de8999113621e43a78f50a8731eb43d78091199232bc6698ce709c6158ca1c958ba812561e24d845aaa07237c4738877113e3d42a1cc955079e0fa427d8c8d004621dc25e818f113650e40e254ed852e10eca7695872a0610ec14b9587298e5614271878501221eb4a3988c10f7a226c43c8f510f5e333aac3d58719d156261e79408ab0f10ec14b958509c61e1404887ad28e623043de889b10f23d443d78cd2ab0b3324a638cc4ab071dc43d555818eda186433d557f8a0255f643e88aaa95b23b44cc88852959458e2aa91632a4555a63b6867aaa47088ca7bc2c1017e116a8b1c55529ee548c8b194d32ad155ee1c68ac2aaf30e3455e55778ac615946f855758ac615946f655738d0a4ecaab8c5630aca37baab7c75d0eae151aab4c55529ee548c8b18cb308760a5ca7b85552a46458ca5c95692adb33ac36488c11332237c3a28c910aca55ae3488780aad3458c67455678c321a5c338556586b255760f480ff0339556e07484daa2c7555c15582a7223e0a5c21d9163196253bc36486b313321b749aac6df0c1a558c6565163a2c60e349aa877115614d56aa9955aa2c71e0c3d7911f052e10ec8b18ac7157e1b242b186b31182266436e86df11be18343a2955d1585458e21d82970f5e458c3b787710eda318c0fd93550d921acc36f8c66a6ab332c9aa8cbea2c71ebcaa987ab0736318c3c1856303f631ac63086c909c60b548b1555d8f021db4aae55638eda19c433d87ab0d2e0e6c13c5561867631a2a91d4f70aaa0a5c21d95232a6a)))) (q (q (ReplayFast.packedGroup 6 0xf6427d46b38b3e169458a42158f621acc10a8be50716511210ac2150d650c562719370842b0c54a828215223e2b246668cd709c6158cac684571946126c25394cf19ca32441ea942722c1563618a823b2b194fb61ee8eb49ea309cc9f646b38d660c5421d95050f062f94ad28cdf199a0e2ca638c6d11da0a5c19d88851ea156e61c588f2ab6f167c2d28cc29c33167c2d585a51c3154162cf85a51d051ace10a83151592337c6668cd70b3e138c2b1950519461acc9c8831b16b554161ee84fb2a0a21ea10ac21519d156d62b18d4aab670cec1c0952503393d467a88380842b1e0c2d682150d960e34ad8c7bd114e52cc6485271833a49c210ac5ad034a0c5422c821519be1ec41c69444ab5f1b3c5f25271a4e20dfaad6d13306ad56ae1cc931c862b1eb418a55a98b4a2b5a457c8af11b9569e47288b10c95569636586cf17b90c5618a8cb28763159c6404315862a568c1d88ac8ab47064c2ca87612249511666b85a5288956863af912487631ec41d8559f867652a63ba835aa88b52e45f28cd719d23244367856311e61ef4636887d11c20cec8b08ce50c321a543ba86390ec60f3ca2243b1a95233a41d883150d9e52e42d6838d0f7a238466b8c6d0ac60cec648916119ca18643ba91252b3316443b154a9862a2f922aac079059d0ec667485550762112c18a843b2b3231943d886110d962f341c594a92b3b169463154a993320a5ca548ab0ab3356645f2838b0f6252e419d95152b3a169455f894b2b3e064ca54837d05f60e6415d80c10036021c09982050389567630886cb11ae2664454829729665672acfcabf1296064ca5481c306fa071c06d93a2ab3b52a455a559986765454560894d032652a41be82fb07320aec060801b29db021c0e294ed038d155618a8554aaf313bcab6c777029a152a2aacce90aaa31b2aacd133293952ce34793488c4b07ec5054555a9720e342d6843b19be1b2ca638795052e20fc40194a702fa0cec14b837b07220e343d885ad17ca335c0fd81b3058e0f0a1d8c7ad0aaa52a4a5983b1157252cc2aa8625076352a41d854b3a96632caa9ac03d013152ce2aa94a915920c54a59843b2972327c5f086db071e01ec479886708de0f5464654cf8d2a19d43a08b8f22dd52ce18a94b10f062f941c788f310ce10ec651807b08de0f5464854b18d9e1b345e953ed8eea5272967c2070265155618a8555004252c22aad4b30aa92c0631c869b04a5155622a822322150c563d683150aaa529c0c987b1160231f665485a915712c062d285ad2a6915562aa844b062a545415382ab18fa4b3c58095590b52246c06094cf27da0e64568556380a61542aaccb010f623952580c3150b5a16942aa844b18fa54d257fcb012ab22bfc2d38b06aab316a42d78e0a960316ac2d285ad1601025601e80948aab155418a954187622ae4312c5af19250ec62d585ad156d0c563128caf062a15543128ab9062a155431283b129de1e0c64986cd0f2a55b4a93953f86763172312c7ad0c4954e634093b2aa6b1ec455f46258f621892a99c6cd0d96326a312d5330c4a090c5a855338bce1894a9683150aaa179c312953304862a1aa99c3b1062a158c0fd838d0f06328c3668795263e12d4a93833b18b1549e401883f03f60e341c0837b02fa0e440d983c300f20c1c16c4625862a15543128cd3157e0e343c18ccf19321b2ca9346258c4a33a2a93c8d72a0b0f7445493288c4b0ec418a8555294e1644564862518da0e342b1878320da54143ba85472a661542312c625159231b419d87630eee158c3c1838d2a0b328c66f950519810ec618a82ab07625454a93539793664e5ca99c14d0af554b61218b56aa4f093c8858454aa2b13cc0cc859487631eb41d855118ab215946eb52d5a5aa140a1d8c7b10761541627094d787ba1b5c9b843b188760c542aa829720da0ec42779511071a2ac44da89c2a0cb0dcc3b143b1862a0ec4350c49b08a90ec621d82970d420ec4a8846a1862a1a8483690648d430c5435080bd08a941b62518454a0cb10ec18a8555052e54542b983ed29ae1594836906b081e41929f6c59521471d841be46a185560a9c18a855508760ddc1d6859525f21d643ae84f308aa1ec4059849b0946129c8858211052e428c3a0867d28f200dc12086a10cf60d34a8250a3852e1ec4a8a873b0ce24fb42b994d7214655ec74e94c719c1535eaa08c8c8aab064c2ca94a709e60aac22a87b1016602f4885808b038e071408d8212862b1554a548215842a558c3d68cb30f5a155418a8381299b0cec6364315aa5a0c543d687b10aaa53fc10a911f087605f4a66819d2a66535c07f845b017e0eb4a9e952705b2120c39d83cf0ae643ac10e8c85190e158c89f552d8aaa08549aa837b06fe0d041a194cd0045549e12191ef2a4d49c60ce9270862b1ec418a4e6989c61384734552586760e641bd4315842a558c2aa952506fe0e0419d94ff237e1eb41d683150e8219f46748cdf29a653daa92c555042a447c0ce834308b60dec05f87ad075a54f421d951daa56335aa8dc23b011d08563d88214a9ff11d439f82d8a9ef1e0c30886cb29b7441c3155493811e08cc5a842158aaa529c0cc9493003e005c029821529fd524e2aa844b294e06640cb87ad29260dec9889499872e31b2a49c341067624fc047c31d0046023c16c53b98f06) (q (ReplayFast.packedGroup 6 0x4c4619d839b0ee257841bd818b2c0e0aec988935aac0f0e6c19d837b184e02fc17e95832c0e1774299850aac0f13a4b0355198ed234d29acc1930f321e849ac95192279309e19d839b0ee2309c1af56078ec2581ab04c7610f42581e892837b03da4b5c05f85dca6231d843ac839b2621581619d958307361dc4b01c37b226e1d8aaffc7612b060e6c1bd82fd2bfd58064768885218157fe3b092d706f557f61cd8358aaab047c288875d0c72555422d930d0166126c87484832bf706ec0b855f987ca1152afbc3410c3a1d8aafad5f50d9a1b3c61155f598aa1b6c71a55f38b6621a48584c1f983e1b3436786c9184146ae02591aaabe31b3c3648bf8abdf1dd413986190d2e19caaead13109021ce431c875d0ebe575489251cb8eea472aad0d5a10c7157b633b86732bd712ac20355e9817607cc89e55e79a82168468b55e582fa1622af1c33b26213a363c28e8cabc30cec1cd837cabb70cec1cd837a862b1e1418a55d985fa4b5aae3c33b2b8b0e6c3b89310ab671d9c6ae5585ab0a30b47248e0f1cba1e1418584b90d0a4bb2ac2c5a50b3a3922aacc76d28b538ce011834128b5307e60f8e330db6314a60fc6d30daa307aa93d5270d161a446fa55279d3e1a3c7004c4daa4e1b543688c4caa4f3a7c36c8c52aa3b08dc85c54ff82aa1542a72c55325994e1e2d494e4811f1eb40478ce8a62355641bd52718eea4896310876295770eb489e41b799321684661408f811e06dc22c48bf823e28520dbc7ad036d083685692dc836f085404787b1223e06dc010845b017e02f4253820d055649c4a9393910e76088433a8cdf19ae324467286cb0c221d9cad7420d811e08543d8843b041a576c55d88be984f44cc1bd4abb8d961e0c5f28ccd19ae0e2c4768885216226666609149142922feaed845b09961e0c66f8be519ae571c367838b19ca32444608567270d219e2ce8cc6841b023c0db845b017a02fc01082150f6210ec43395bb2b9e569466f8611133106de10a808f0f624d549129585217206dc04895271d7622fc241851129fe047c55d8578836f08540479355244a561485c87b12b9e08340db86272622144461395c508b506dea7f93552b0a42e40db4c27867656cc07c8380836f573c21d94d319be2b2466b951d07ca571c0fd89b70906142c672810b00f206dc6135225842a023c91295d918d9577e1c58bdeabbb0e2c5ed55db999a167466b55d9a6aa0cecac39123031e575c85c808d07ce120aaebd2e5004557560de8510a2470e04891837caba7047c2bc552b998a16746675225a44a31b2a8ed5cf2a39489621d82152b76023c3d895cf0f06447c43395a519be531c14b9355244a13b4ad95225867610eca9585530a160f9c9128380aa5756ecae787bd11c254e4ae78cd719ca54ac3ba8a150ada151aae7d5cf157e168c66155cf8b3a16a455e4e1dab9e16742d38e1caba3352c2ce8d42ab9f38942d08e82ab5f1a3c2b3862b2b2343243c0558b823e50c2a93c3e52b15546e19d93b0917f22fc75d54c180420d04a2d837b0eea0eb24ccd271052e2662a49c42f08521074839531188ee116c16c80bf017a0c6ca4b9270a4bb1d7c1bd486787ca561c241845b017e02cc05e92d701260064938431d89d64c420d9c07b0365023e10a925d011e1e0c18e9493042a0f9499484eb0a22042c2858553293e16540be88672b761ec43de88f311c22004a6094e5156a458456154c199a245846435493863a023c43387ad2b5d4ca630c86950c71219e10a84eb293e165422581972a2a530412189252a350c764338215293e0c72433c21509d654542ca87b1011e05f49948866984f154c8b0856d1401219e3c1843b071a23cc40088672926309c3d681b3194601ec5f254938f5a335c1c694e50216144422a83eb0476442a994c6cd0f5a328a047d329011d4f063b98762a653085492ed49f063a16a492e53118a164f04966494d84e6567a047c215293e023c18ec7ad1591023e04795a5042a527cadd84eb0b2a0c744a6925d8f5a1ec466b494d8f0623cc40087bd114e2384275859502fa5454a72810b0a1a14442a983cf07ce25349d5868f0f5a32424a6c94d191231948b0833b2b96336218ed5a52b7605f43c1843b0f621ef447988a71002219c61381b329ca0c740858511079e4ca2613cbdb193201ec23781b5079e042c288431d993601ec5ee408f984e085427585952a2a527c18e844b032e49742d489152b22023c988834106f60e5c558525d8f62065c4a5959129250c76613821509d616540cb9515293e4974225831d122a023c1198a86863b53fc22587b108760e34a93894b199e0c749dc86dd0e8219f4a7b552788961eb41c6878312b6337c04786cb0682549c3ca55cd894e1d02ae5c77528b5309e10a949f0f621eb461355c9ab9232642d78abeab93169c2d48ab6aa6713ac022958e984f54cc3c1843b1946534c5648cdf19ae16bca638795052e5334a934c25984e16746144b0789ce3092582cb050b3a168c5834b059c8a16a458255c7a23e554ca67438386760e0aae2c0bf017a008c1d6834306f508563d68cb30f5a0852ae1c6d9118144fe2cf913eab830f64adfd389275556f61ec934927134e2445555bb871a0e2c54d46b38b5a1aca89fc3dd227d56362cf85ab192d541644a8850a88b167c2d28e7e842b085467454278ac2) (ReplayFast.packedGroup 6 0xd045804e39811e064c0c58e390bc2513c24f847a9c73063c10a848108f6023439c86390eba1d5ca16915a837306e40c995a31c721e841be876106864d640468041038d38e60dc95a3032657a42f1844b1c720fa42cc84f30172008c3b091269c73127c225847a8f3712942f141bf86164bb20dcd0cf03721eb471c808f0ae60fa4afc879b003a014402980ad01724d54099817909b606fc23f4e3983721eb404790cf0ae60fa471c95f90f3601440298057015a02e40bb84db2cd51e6eb09961906f61e6cb33522d87361dc4b32949c8373176c04790cf0ae61ecc91681b90bb6023c3d98215219e15cc49f96552ca106e610a83e9067657e41c0818f037204ccb29805100a605e2916c08f0ae648b4a26805100a602b405a950102ee084aa26c08f219e15cc1f4944d2ca148b686783e91c7257e42ed808f0f6608542b9833b2a4a0e04916965d2cb2594a916c08f07d257e419d8381031e13d41bd83972a4a176c10a95010392594cb0c94c108f248b4205966d843a280271cc637219d370671c85631b81532e2d294caacd7087448549e58d222792b34d099203e17b48505667804213d4afb566580aa44ccb09837aacbf587471cd65f1c71392e2d2859d1c95598e0e1930d02e958e6b1c96189c7338e42af8dc4acc3394c72886c90e55597e2ac85651ba1594604787b3219e0fa4b0996190042187427a81330ec65944b1887790446062c110837b298246fc05f9657880e19d2b2ac3e9289a58641f48341044659541c09657261a05e2b28c3e90d2a1de4b28544dac2658648928237261a5132b2ec1bb0426134423f565b88fe021c060565980a601440bb5653aca643ec19d83e92c3257dcb2a82232cae0dec1a88178acaf0fa489281bd2c3211fc11b916aacab08040df8205037211fcb0f838109964c72b29c33b07d25864010861d09ea1d8c19d8223046e0dec1a8944d82ee529493350cf811e433c3d6960b28994596074916490d31674434560b815a582aa26d595289a02343ad879b2bf20deaa26d595289a0234b28d5f72c31592e3b38d60a19f176c86787b2ac1702e49aa84db08f557e696b80b705625862a26c76109ea4c460c79124a19f023c10a848108f6023439f87390c7218741298863ac32014402a8294811f592404795f907d6433c43184e90ede4524afb961927f627f2431c08f07ca57e486787ad079e307c431964d2622307cae391312c16592a431ccc3196e326466981b719aa321ca26843f0ed2157c25b886308d557e6275949f0326166425295f8ac9f159c500560bac4e1a44b055641897212f463f50cfa19e31b2a06d40d0ee64414b0c514b823e452c9b281c6a19f023c1f5833b219e13a43bb951b2bee448cb0c818b01725902867c08f07ca335c867955582fa4492867d64d2c8a5754a5c90cf192212d4b278cb5197a10fcaaa564f8be221a444d8bd92c1a1b6c46050cf992e325427390ceac9b159cb17c55d1905433eaea8c9f2c6658bca5890cea623575465f8ca11996339c647843f096a57ca434d1d70b6621a2298c43f096a5552047d649011e14c4275949f0b9e50e2298c08f262214c4a79d14913f95336a79872a8a6353342989438ac975754ae9878125ba237cb1e88872c125834858843f2c670e2c5e9560d87162f62b04c38b17ad53362a98513023e58d2298c08f0f5a14c498894cd18c5547630986df0d6153363b084df22625334b1696332a3a1a444a154cdabaa574c60f878125ba237cb1b963d2c46582c0be91692c1a5332ae9c7850f063322898c76918bd14c604793110f5a14c4ae989b7022e45243b784e92262120404384db017a175c24e94feaba714c4274808f0ede57dc4db93552ba5575e1c58bd0aba7045caeb55558b3a17c444c8586a99b281c2d98a088a6314c4a1cc50b2ba61442298c08f26221d84b0494390a2650bcaaa9124811f023c275949f0326142c28885992bd204ac25285e30a6257dca669122ac930cd4b23c12b068d591666685b31981582eaea8c7f1906582c642408f811e13a48a4851102562852b21c0b52c831784a16563f87162f92b1ec38b17c158ee1c58b2cac7302dc15d5635ac6a282ab1bc38b17c558d62ae8a06ac5f327cb178c96ac6708dc12490b8ac63583c1be81e5038558be8eb90c1192958b65ac8691168d54765ac82492a3958aeab996298d22322aa8ecb5912b25472b13cce72c431a44646544d990e1a4466a408f811e1ecaa1cc761224a06f4aca408f8bb6023c994944d0af2142c28984df0eba1d840958639224a19f40be8cd72c3a50e2a26c5db011e4ca408f85130a22154c26f875d0ec218e4892867d02fa51348a29439abaa52e4a1c88df110e588cb1094b12c4b1b6c64f5623910e23041c5962197c22f4c8608bd8abab169c2ce8c96a89b451466b408fabaa023c19a823d04a204ac892944d0a21587eb09837cac3b15742b38a38ac3713a49c95619ac26008c0c79122ac2b57840c79614ac2f28f42af8a5aac2b5784613818b02ad584e1a083430045529610281c901b205ca89ed13d06fe02c4a5282130389584625e90b4ac1f070c0e380db0425582e25c960aac1b047c0e391232296006c04b560b887e57cab03c5a70b3a3452acad595090155563d6955508b644c4afdc48101be136aaaac11f09d24c343ae86390166555487495fb0901))) (q (ReplayFast.packedGroup 6 0x4fec49a4939ac4614c2167c59f09c622248eb42158f0654c44828531042a167c4828531071623b44428335224a18dc0be92c5087612040de8346842b1e0c19a9623224a05f42b1838b003e433cb1c859f0f5a0c544768795079e221440f86392b2a475c10a807912720b3a4cdc0bd09ad2416a9887ad0372241419a9655120a449c60f808f192e266c614838b1182233c705499b920a266c1238bb0933724144cd82471735266e123808f192e241460f8b39224e0cd41c588ed110a5554924490584a2307c0478c972a6224144ce89df1c9230b44cd8e0f0a5a12e41c5830b0e4e561497686dd0eda19f43398ba504da58624efc9df048e2ed24efc9df048e2cf24efc4e30f0a158c19a808f192e59424cec08f2a623a2c7308c53071638246b14905920a091c4ef915d16cd24164ce8c1f011e325c4828c2f048e2e5a617c08f048e2cd418584b90f060e2c9768691170d24164ce808f192e54c4b2e8905048e2cca482c43f0ac612e4af9833525f60cd4128890513e214b486a499d866a54c44ce8d4722ba576c1cd96150eee56b24cec783066a094460f808f192e54c4b298e11133a30bc21f852d11da221485890d51c81594ea98965318420e2c7048d1eaca7158c0478c9709c60cd4892817d2ca559760478c97183e158c2718783066a5942b2cc391052e4b6286ad0d527250ea621d83a8acab4bec5365653a4922226aff8888aca30e2cb05562b90fa57da393c30b07161c9a22bc4a508ad589697d8a70aa6314c419a8251224a063c0c59623003e54c48ae8910ac470cd4892818f21a5582e3de95ff90f257daafcca5922ba34c2afbd50b09f957666a4915d14d1234618588d0ab67042c8a655a3866a4492ad0c8850b09155e2ab8a5aaac70e2c60c5531804658e405b83ad25b154961c58c54988b0e2c622550b82160d1a8a7c3d5096a15848a79442aa0300fc0e354c187aa4dc2979c38125e60df2a58c30b0e495266989942d807a071aa0cc5a70b4a324a0dcc1b90a62064cad191250ec250562cc93f7894a11523e2c7690f8a44aa729c3d52255382e6e28c291c16394c25b8691061659828e8c4ef2bd9391647288b10c991f963f2810c9c33053461347b58f6a210c1f14e098f0a023c64b95e102fa1eb460f88f3111a50342d895ff2c09325e70c8e088a6306e404785311c8a0ec48e88c612baa523c62d8c5909c60f5464b8315087e58f28e8c08f0a623172722d48f076232640db8c87195250646614c1b983613ea64bc3d5096a13ec2358c1b90ca21ea298c1b9291e023c1d895d306763914af095db02fa1eb49fb85b10a62563460d94152c1a474464b5415ab1a523cae984e3281a588c446889b11e617c4b2096368a63324c6408ca7195e14c46544e45811e0ec40dc94152c7e5634a4795d3067623cc460888d11be325caaa942c992f563464b8c8507aa45849b88e45198d523ea58962517c150b69628ca3087e33a260dd58d1932321c6618c1b28330f54aee8314a82b023c659540d89c623329fbd5d92b054c4e0e181c701b6025a924c4e3218148b600d83eea24f1e143c18e7e9c8b137c71c4e099c8a169c2ce8e089c8b382c2d08e449d1b1d1c9b84e398c324c4a711cdaf0b4e3712623c7831d19306e62386cd0d9e306a623ce230db6311a296c61d2c3111e62e7932c842b1d7c30e837b2c321e84a1641b9811e0ec49168215037211e4a3d90cf2bc214b43d691270cfa58b431c8e39079e5054a805127811e0ec49168215037211e4a3d90cf2bc214b43b79249079e523c9fb91271685492610a81b908f251ec86795e10f5a023c9249125065a5032924d5a10d2e4922916c21508f25784a4c4e39844a586223cc2150f5a06e43b7808f0326433c23c83cf1c72506491694c1224e0ec4a80d48f2b6e13ec43e88e727ee58ac11b89592c31523e26f84e327262524b0953f7ab6e13ec633887d291d449e34b93f7224d53069169499811e3172916c2150326433c916544d8ac6159451e4e398ede1d743af861d0c3238e4b1c87a106f5506610a8193219e48b45a14e498f0a1e0c72444798326433c10a87ad0372582c8938478a81b3174ae983b12b6e31aca0686c918ce1d9ca0c92dd09c65832a0cc7670c265064ab9540d97c256ccb1e93598daa4b729aac7671a5511e60c990cf08f218e430e825288f3064c867818b0f5a1a8c129847904420e743cf95952b02021c20280c0a5470234a8550cf811a0fa4aca4b019caa159c6e74479a3be094c16bc34106f508560dc87b316020fa410a84790a5a44943b0875b07d20b5a296c75f0c3a448a23cc37d06fe0d04b1c42d78ec60dccb0980b5016e49ca10ac1b90f662c041f481930316063c8678215289e178405f849f095a442c23f8741046e0b5a10ac1b90f662c041f48215281a38e43bb8c6c842b1ecc047821503722c041f490cf2bf2062c3b0837b0a5a4c9cb0c8237044211e423f84cb09a2526406043b1a546158c1d852a3990e159465448639a4e159468244798ec21d643d98087037a06ec23c91ef254605ec3a091bf06b614f4b36452d83721ecc58083e9219e1d843ac808f0af614b49aa847f0e7e4d6411b8862a6b3094c110835b18d94d560de81bb02e201448f79127846e5862867c7b3037218dc5804e39831e57dc9ee95632c312c0671c95a12a620234afc83810ebe) (q (ReplayFast.packedGroup 6 0x3124271965095772aec2968e0f042a11e47254abb8a5a386455d8e4bac8e330a70cc52d0aaa383e6178e82988713a42888bf1808a0fc24efc68f18b114b65f8856713be14b4b26914914012fc65f8859d0f0a277c6218be12c7a1b64479888d18d2383c70c879119d138666348cbd23ae05f4af08ce89c1f15546744c43988614b48a489df29e61e4450a4c4397e2277c62195c70d9616743c28cc12c7e1da496e8c458d1e3242621cbf113be2f34613cc6d22621b2c2ce87852c712fc6613852d17e2277c6214791a7f61e42621c4e90eee433c0c9914914111e469d891492bb61e4411881292c31309e5f889df0a5a2aecae38ccc97e314b44ef8c2718c2527c0c9847917e1309e29689df18c22aee0c98aba97e317449794abb86fa13aca4f90c70f4e433a4efd6470a59222636585308f23309cb0a84e912da14ccb0245cd846a0914011452d8aaa30bc6238e4b0b9a14b4b1f8ce90d9656c2296c5cd1c9614b48ae8791150245742b18c470d961ef443c89df14d11e46a9285cd188a392c27187910ac64e0c34795628a5b35942b18c470d962224296868f1a1d22261c58bfa8b9b57e46594133832615543b0833b0686431c41685990b9a174455d80b7016204cca7684548e4f1ddc8b34555842a023c2aa8ccf066a023c97d8a6a8aab08542aa808f2b8e2fd22aac08f042a155439395c718c91c9e04787272b8e355a393c5630b4a023cae387830d9e0e2c3de83350e4e59646a14727866a56e426f95fe8aab571c69442cf82164bfa10ac5550e4e2f6c2aa87272c160b3c23c91270ede222466995b70c221b6466184e3042a318a444c5550e4e0e6c63147278aaa0b3c3b7872727e62fca393d60b059e11e42aa91270ede1b645f8948502fa0e2c3938e7f288a138c47988c1111a233c2c285b10f561eb436e8e950d1652c2393d2d9052e1b64393859f0f5a222474047278c224b6414b86d90f5a310474084e30e4d310636c888897e30e6c23c8d4f07362fc43d68d5097e30e2c34595f729ed222634590d511910856af082152bb51c9ea4292d9042b05f414b838b042a23b444688b70b0a594c3584555859e582c44485550e4e1dbcaf18bcc8e4f0e6c5e64555ac160b3c4448bf108f21dbcae98c412bc6158c2d2838b18d21eb4635868b0aaa0b14a0286dd0e4d3106af18c6097e3582c167888908f20e6c63085630db216941c5831507b231622aac30b0db216941c588d7103a1ef443c84e30aa91c9e2d892c28aab07d42aa81f50b4a085444684e30bd617bca0685830e4e05f43568e0f0389155636c84fd021615540e4488988f258ac70c8bf111121eb46214bf188f21dbc4448c412bc61a2c3688bf09c3358ac96c8297290a05f423c94571c3222243d68e8a9c330e2c36c85a50f060854476888d116e48d436e92c30b621eb4a068d471c32299a444d48502fa4b642b183350b4a138c11182bb05fa2224961562bacaa58ac1cd87ad17f158ae1cd84790da21a2c5fb8bf18ac60cd42d28bf109c64e0e9c1962b115559561cd94572caa59763d68d62acab515c36c839b0ac60cd42d284790f060e2c3de96552cb3138caff56558f5a351a444c5b11111515e36c8563066a1a2c1c5852d0e86515a162c6d9058a53dab05c2cf2c165952162c2c52b82233ab2ad6550ede578c62e565587363172b05c2cf0ede4fccb0556538b621b743d5560b866a4bec50e53f38736578a167d5c7059e318c047960b059e4fccae38bcd2262594cae985630b4a58e2b29c1932bc2158c2d28c69032657843c18bcd03265784898963987164b7434596238f5a31aab05c7ad1899568e36c86cb18594fce16795c718b914c63c090c927050b3e3d6833525f60cd429882cf2b46023c626961527e657de2cf8d40a7e7155c8938d4109c64fccb0555c1914a4e0aad1c2cf066a4bec5284a2191022372167c33525f6570429883352c2a568c0be856314420b3c50f55c1866a4becb0a8a1cab73064ca428335219e1e9c41655ad87ba0f646de558587b236faaaac55310fa510aaa5c3dd2a9530a60c984eb18524b94b09554b87b236d2862c14d218a55b2a98ce830b3e3952a7dc08d039153b60c98e412c2504ce1098132a7e70e2c4fa4e098ac238229bfc38b17b94de625c931e858b184439282c529f648d2707c0791c1d313662686c90d9e1b2c627535786160f0cb2c88c8a493169461252358c221ac2166c2cd21ab22b49c150cfa6ae448a863c193105a1664af4879a9c931e0c88393aa915b207c4564e41823602340e34e0f87160c2c8634e0b8b4a16746534e09897a4fca629d3a12a9530e646b861126f130be0c9912498532ed4891838106fa006c00f802105f64d6c1cf80c109d653b25dac5d30896165a59ec4a50bb92ce644586ae919b015c91a4889911223324efc4e32bed2676341930092df064c9bf49678ac2570249ec3dd2b7d24e62a5854d09521782099c1c3038a00ec099490586024f422abc557147906e605985e2811f06e404785318326568a10ac7830d9e56e2047c08f2a6224e49fd896e811f0854a988531011e588c9fd8962842b54c429882152c464fec4b3452d8b4a23cc43e92dd0e8e57da10ac2152a6224e49fd8968842b54c44828531066a1eb486782150d921b3c49e852d224a1eb449e8563066a05f416790d51871085610a95311272) (ReplayFast.packedGroup 6 0x4ebe27793aeacaf5014b2b4321817e0c82b41c2f105ee1b024cdc0af13355a060f48156864302cc19040cb805e032ab3fc223057d59f61c392dcacf707a407f8154ac4b58946b885651b0d58962b19624acf3176c9e981ed0eee068c07f8938acef02fc15c567582760024450567381e204eab38c61b0d821b1437b8452acdf1ab4151566d82561444b35c761068d599e1ad83572c7307bc0ab486390c6159cb1c5665ac06434a863c0af218d59860a68727134e596617f827a8f371e6c2cc565586061c52b21c52123f9236e3ab875d11b6590ab00c61b12021b141119600aca70ccc9d756518e5a1b02b23c4131dcd590e8859643004517462798191282a164c2ca84550322442a0c6c5d1031a1652b1ecebb022e063c08481c302ca58c2b1cccff0ac63412b02d0d32bee5812b15c7752c3b57143b15617ac3a585ab12c5671ad558661ad961582061d8ab05c0b1015e0eaab02c115068d580e3bb9542ac031b1437c82b8abf3045401155f7866e0ce401155c5867a5712860c055016e43028f5c03f23d557a60a28172abc7051c0b855d9816202cc38a55c5867e008aadcc7150e8156c6180827aab5728dc2b18a3c861b0bb418641bd837606f40bd5425809a5092ad0c5a72b2547268e4960eab2712d42fc44af80465684ac984aeab43008c06082010312070aac9c5db03221662abbc5a50b4e384aab1c18d0402070aab0c189021e08040e0553f8eee13c419f8762aa6307240e3820103452c06abb8b00aa4b05342ef854eaa47043c0115511829a0d52a79c76106ad53b6103860aa94f592c3c05495876a0edc7f74a6394d216cc531545b809e52524d9c153136503ee07d80fd0ec54bfe05980bd04254b3e1029592a4e707941d551c983ce070a89cd1391999453e1ab91c90755205e10c8816933312d44cc5139992e335c6488ca3196659148a750c180a602d41d583549cf713cc2ca4d478da64b7253cc7671cf5295e121824d16850ac630d82af0d820ac40c994a706fe0c0c3d481f324e526661ea856120f90ac6158861b055e1b04048824f27220bdc39a824304760ca405680e70046063c0e242b18c360abc36086c5094e114a101c08f0f6222fc52b820314f20ac44cc44c9997e157c64742b18676591a101c8bf14ae080c15884c90aca3232264d15d14810ac69678cae8407295c45f8203056229e42b28c1885632f548ae89ee840729e415895230aca154c53c820322ba290c97f859f14d10ac653c8cb322ba29e452c42038676023c0c9820322720e04891837d0992007cad5420383260e0489182030562430252bc8bf14ae592404785531a8e27f24cccc910abe266252bca57117e29e4a918c5ca8af27bc2b289ec94af0cd445f8a7925f6515a520ca570aca2902a2bca590aca2912a22d44528ae29362b28a4ca8af28e4a22c5590abe373a4f8c9ef0ab227c271fd5111b96157c71f4203811e57a4101860aa81b0f6472450d589c6167c86a54058ee619ca96bd2d725b122fe04787b1117d4cb630893a49a8f452408f8207265a299e98681c2917f50146268d4714ce29e467488bb0c2222fc4b685132a520f3c9da5405811e299c6a3856b0ae25014b0a8a14a80b299c04785711a8e27f29c1c1930b314cb608f8174a62302c405783aca46b1844357519586ba0a526a3d64914cd30a6347868b1725299e5338335067631a404787b1185130ee2cf85ab1a2930a661d8a6706760cd46148a7917ca351c2cf8c609853299c3b0808f067646546144d478d96351c6354c3b94ce0cd4a9f4a6794ce1ec40474a6794ce29e46758c3b14f2299c6268cb319d22f946a391278b3e33326a3c38b0d1639241ec8c909877299c53c8ceb011e299c0c98a79227a0e0414b912700f2313461d879319d21a2c53c8be503260e0414b82cc987730ec6754c418eea19ca61dcce90d161e0c620963f187630be3b492dc94cf3134617923514f2299c2cf95d894cf4c445338bf922ba27e2533d311188e0e2c3de8d4722ba59645334d47acb2351a988d32d26224574540532da5fe2fec8ae89faa5ff1a2c97f5311a5f628a297fc38b29ed4b3e8ae8a56a46b29e4afc51958b8a20b28abc6df232944f62e0932ca24f4c440479123038a071c00d92cea1ab568447650cf87b21a34adf50c781661792860c08f0326448c89c801f0182112c2e194aa9d2f0e7c0c5837c9c970f747254e9591524cc2725c3d91b652c1e2718b06899f133c26480c094f31ebc047488b9116430252ec55d14b915561119156811f392c2aa8133011e337c8ae8a789d171b3c6284e4b811e04cc6ad85558aaa023c099833b066a31922aad5c50266023c63296470aa90856b0192c28267085419a81330676318a099c133042a0cd4ab04e198b4a32ca099c133042a38648a4833b066a27f2613c7c32c2104ce10a833b066a2f34099821506760cd4630964d184d38662aa8215067630a619a8c6c826708543b090c7042a0cd40998761032620b42e985991c32047c2ea833b0eb624fc61487a12279386628881c708ee1152707c7830b42580255dc77328b51e460a6894c8a5b064c1be4215842a14b455d964719ae31243c88c62989332dc2af8c86957714b42aa962519ad08562968abb19a63a5cb23821495772aec296964719ae571c6314abb8d962aec3c2857d0a5a1554a988e5519ae))))) (q (q (q (ReplayFast.packedGroup 6 0x453aae6d4010a2a014c028959382e204942b95401921a014c028817902ee50044a55373a6e61e02ac5c521255955863ba93f8aa474b84157925caa370bf49ad93e6a9a319b4ad85495a29a09629c3c38d270d493e244924ea57f075c95f523581221202582c6cb24691ace3598b04a7571b2c9d553c581ee4f128bec2ef22f9466e025919aa82f012ca0b51a78c8e469c9f0536190221f2c02d92ff800a09a2956d24f08364444478801100064ab28fec07323f94b9e26686f308a94b7e01b915aa35f16843de514f914a18c2729c5ab1ca5452e07491c6a27315c42864ff987160c2c1e14d478d0a351a225c44b0b25395617b933a91b707ec2d485f28e6b55d46e585671ca1178605d80bd0e21116636090cb0cf502e6b4e82472d3a090c3d880b8862f4f3c77096471de106ee88190e308f506260a8941082d305449b040b9817228520a1d5c52c0502e605c969d0d36050c1f2958a828705a422c969d0172092434d82370e6a18e43ae875f0312050c0114189ad3a1a6c39a86390ebe1d7411b831701720924011810f031204240a28c6c8313043cb4e869b0c725654124818901fe06ec2f0857302e917863ab875d2652395423d84cb21c6178446d4143821e39ec0c881090b32051c0a1844b0bc51cd631a87349cab447c87f85508e7f05141ad4735ad3a092411b8023021e3954b4e8249046e008c08787350e7e15cc63695c5028a24e40bb828306b51cfe011810f09e2051c08495c518d91cd6b4e80b904921a6c11b8023021e05a418b82bf01fe44e42b98dc10e7e05dc0ba828d03761cd41d38c471ff144e6b4e8249046e008c082960318d9395627981910b324b7c0e349398eb21d6c084473582ee05d4141828d03761cd239fc10f0d364b7cae681c7051a03fc0bb473588fe07242658733060a4b3a18bc0b92d3a1a6c30d8317095f0f9431c4317ad3a02e40b4869b046e186c31c83e92c024b7c239844d062e1164011956101824b3c18f96b2862f0c5c37c874082d302e4b4e869b011e186c31c83e5095e28042bd89fd02d2014402a8057052a1cfc10e416986761a6c30d863907d20f9411b96a500460e5c1cc818f2c0658c4623840b02d2240437b87332cb505a696f847325fe05a410e44af811e02e4b4e869b0c3618e41f28237095e014402a8057127e0a54b50873f0ae608744c744af87d25a94b098023021e063c1c081c70386021c23b93a30dee24020a7d6130046043c0c784f12d4502e6b4e82430f625a7412482370172023c22c96a72d3a1a6c49c80b9046e09240a78619011e11640118ebb022e154c98980ff020a12bc4fe857929a2582c4d344afa29212bc0fa8735188f1dd413995ec8e6b311c631963f2bea3874b22938c895f07240b880d981b2025a22cd0c1127d053eb4e869b127202e404784af218208dc12484592172008c75d95c5022e154c2888735229218d420587350ec6053c3b28e55039207d4b1f8c472bea387464892dd11821a2444d8e312b263a4a0dbd5d5036d1cd68d7831f29a112beb4e869b127227f408f943112725a744fe91490ef224fc12482370c6a452a0a7c31f062e12ba05cd69d1272092434d82370c3618e405c84eb0e6a44e4b0090c11d76008c22896892b8a142473d81910bc6053c084513989d64e0ca4f963d2a361144b56473592725a7405c8249046e24fc4fe8ebb2c7a008c08f91492c0239ec0c88451269a178c0e080af012d02e634d8249046e5764b1e805100aa02e414a84530e6a240249cd69d12725ae49944991a92a26427fccc9117ca3394344967e932341241e08ff892731ec4b4e96c3046e5aec0478c6d21825a9c636969d0d365aec8a796c31caa023c9739523132224e489c5679815e0814b4749398eee55b40a69679127208040e25523ad865a7434d8991046e15ecb5d808f2d8a18e43af875718da4304a9196bea29f5aec047969d0d360c5cb62914f18d9116622a84590ba2442ab62d6c307dd5aeeb4e869b2d750c562cf8314ad870924b4e51af9caa07248d780b129a1453e31c8281229d5b063af875706b112be39f8735095d534604b931303920784109514ba296008c85c9140a5cf534497f80b1235d395604b92e71ca95afe860931322b605140c4835b06b209bc1d556bd8cd61d8aa68d2ff29a246bab5dc61b13115ae612483eead6f07cc1d54e239c4616942d58db4ad6b1dd433b563dac2658f2b59c06701d95aaeb5582d8ac3b1dd485c961cad6313ac27681a2ac7b42e4b1e8022ad5f03f40e356ad816a178a8a7c75f0eae453ab55c6f30dfa0b02adcc0b129a14c8e0f081a2a5ff07240e280f9264546be97f91af2b715aa619f81a2ad4f174401156a58046063cb0f56a3828e0422b50c33b0e4d5a7e087922094f31da453c560584a25812b4ecb5b16e645744f3569b84a65a66110872685930a6c1645697870a2f3ab4ac5c125f15a4e65385a119255a4608f938ead0b33943448c909b5b1e1c3c18dacabe71674af94d998f0a1e1c6cc56778de61b02aecd6012ce2114c1119676aa871dccaa15577a1965a1272ad5d90e813896abb8e550b563892b47c1a303895a360f9837cad17063c08a81c691b7187446d567fa0be3d6c163967f2081573622c845b09965732b44d5c5275d5a1e24f85e2a3a31d648e856858cea50148804bc98d122f2273dc1911cf5) (q (ReplayFast.packedGroup 6 0x2a424dfc9e103f626fabb1c10503352b861c6838515c135ee3c38d7a95430e2c1c68aa0aec3106c2078ee2aebf1094846575d93120fb2707c6cd1c1d5d6e27493c0aeb3169c9bc5757897217e2baac4e10ab213f291cc38524712ce621f86cd1672160ab84c75b0ebe19c2a1ac67d084250d20d3c1a72e115d4e33e8294aa0f16a4a83548d8eb65232905c8fb24164eb2ba0c76d0c3e5d02ba8c4ef0b355d3e30c86710cf61a5cb7452258eda4892ba6c68f0ed25d2ab79c5992de6164aba5d59127552c26347972895cb16a42d28b0895c72b946c985a915c52b962d1859d15c92c6658c85a91d055d2601181992c3d5cee8a8804111595ce633d91010d7d557e368955ea193432431657378cf61a72a02ccbf097a320a9f9d0c926614dee2c790f6a30b46143144f518f8e016a421c849108539263688b898c1e4dea536c6cb1c91296e2b28a5a94c737a42b18dc694b7159c7264a478aca2e22518ca6314e127d6352940493a3187c36048ad855e0adc12b457f8c3e1bfc36044638cf6118c1a487628aaf0a6ca0988ad119113e6297910088c70bfc9e841338eda05ac0998a6d0c3e1bfc3608a0b144645340208223059b03ec0114133941604cc4fa823f13c104ce353973914d60b0c166838f070e27440998a30859b5ce453587ad14de1a2ca7b85572e7229ac30887ad14de1a2cb9d8f5114620a6c16684630e921da452d84f9114618aa27cc827116e15fa166c3cf0d4e154c27c8a5125e2142cb9b8a472b2a01e41664463879e5ce453586110f5a29bc345973b0f02237c47288b90f861ad421d8463148e11ec25890b49ea30b0c353876d27e6288a2abd73914d618443d68a6f0d165cec9d5970b114622a441388b711ca155c2a987810e921da44f08a2314b615fc5188a6587363d422bfc29b06e21ad40be857f28f629922abd73914d61eb4537868b275622a447288a3116e1844353973b0eda5d24518829b0d6a10ecba589d10aae2944ba8974d2e9e144aba8c7610a1a5d3e0958a0a8aaf5ce453587ad14de1a2c2cf8a652552296c2ab949aae9b05acba684e914b61da4b0b8780ae9b1d8c286862100863aeaba5c1a50b4616b45328a5109d61434a2ec59928ba164aba4c2c32e7229ac0b5813313a216bc2d185ad148e299452884eb25e214341f396132ab2046450542c9870e0b22ba3d35b05755d1675a94f4ae871b749be57418dfe19c2b9fc6dd0e515cf600d83f0ae775ce453586d10f5a29bab9cc9e1048e282ab9bc5a10b5629942758a50ae6b0f9428541438286008a72ac4ad1ca95cce22794aaad1b07b4b4657318eda1bfc339572f89de114a8abc68722ad565e275833b0332565a592c68b16495cb6274972b8eee05342a6512d8ed216cc89653df8ae2144a06cc3c7088a4f7c1f1403380660362417c4e9105d5ca6a5985652b215c9e9c2856b2e4b010c2855723829a05daaccd599070150fe157837f06f61d7c082943f0d895c8618f827b2cef187cb3b571f8e625202b8ec0f901fa1652b8dc6f325655c6617e914aae2f0bac13354f38eb253cab8ac28304420d3417f8278a95f125ca57571385fa0b02b88c49d08195c3e1eb9446ae1b16b4460570b8d163922b84cf031eda06a47b24bbfae122f0c3428bbeae131a043458bc6ae0f0c0c3885705a6b60ae2b81c1eb06ee4a4a7cac41f08423e52b80d35b22695bfe1e5848f07f95bf636a86d118255bee3b48d00adf302bc05e84d8adef040c0ad56f580320fc2b79c1ed03355bc624684971e995bbe31a96d2addb191c6fe56eb806e18e412c525781aa495ab74c22905f209e2b73c2f306515b96b0781e303855a0607f9680a23b00d488e56e389461032b70d2c107fa5b7e006801322e527360fd89cc93af29c40fd89d6988309cc34b8c40adbb126437856db8b8a165213ec30104f95b660a68178a5a316cc96856d7ab8a1c9ab6ac48709855b4e022825aada309d412956cf8b524e32b66c27101815b2eafb802302220d1ab4cc3332d325982b64c68b0da25b1e9b796c58e8a1d0ca6d56c382564532a0ac75d282a1652b5fc4a508a55aee3b0875b0a955ae634583d90aca18c4864956aad67187c33956ada172142ab53c38911815536aa686aea553173c95456a380a6587c07f8022a9170b7ca4542a7856a0a9c047521181ae48428f8c04923e15a7633085dead1f094c8a89134ad130a0c1108278ace7077428c9672acff122428d93e2acb7039402881f3242957d624783cb07f508c615e82b904621afaaecc0ff287d50ce0ea813a8fa350cc3e888f698a7186c36049598dea1b022fbc4bd0da2314a167c93f12b60b3c3d68958859f250c4a3876902d615744ad93fb12820e14b18805500a60d6c196876106aa0e4448380512ad612f446f88e7105221dc44f836d02fa0b3caec88db0bee24540fa95f4abb316c42d995d8859f251c483816b00a601442b98945059e05dab23c0cf00b9211642283e2a35b187c97050a38da646b2062c1932145009e062802723d158c649f877112b5580621d86beabeb047c0b851d782fe475aaecc5951291473e20a907e934320a41b64969a20e511a4a5c567239e45820b5c94b02d62684aec8968ab9b1dbc02b805309de5732aecc77727f157362e78550a8030154029890d8ebe1d5c1ad416b921a252ca0095cd02d645344b455d5879e) (ReplayFast.packedGroup 6 0x4c94bdc8f08af7b1254bcf520585be0b9477e92051df549d60a6814900a6121424a84971e163c3c3d490fd0bc617ecbdd4163829a058cbde8f072f6a3bfc86b8f03092e49d41818f0eaf7b0534bde57bb829a5eec0bd80e51e0e5ef624484871e06440478257bb813e029c99280e70912121c245848d1dfa3c0c7828f0b1e1e5e34b7157b9813e02a4242841f092e3c3c06082fd1df60864bdbc261230f461c03157b5876e3bda8f2c16523c95ece02a805b004a088401157afaf5e5e12bd8c34d1df15ebe07190e8a50b43d477b840f1e02106494257ad82ce3c22bd5c15b1de55ea6bc28ef6af4f0884141827aa4eb125493a8f0aaf4b034402e57a385c23bfabc4c0d70e42131a87ac41b082e103c76d8f0921ea3c0290ec41b2f11216e31e83cb0d5a42f49a7885b0a42145c8da8ef31e124c3c20984211e023b6c0b3921caf431064bcfd1011e055e76a6e83772f37466477a5799809a1f848b9885f00261122a0dc07528355e5e02281cb03a607440e781cd1e163bfc7798ef5093e17ec299805301fe178c2ee87a70b1a456a459c2672236465c0008f50883b0bb432384970dba097c1fb80372462039478686750e3e22cc209841d00d23c0478490f502ce3bdc77980d3039e446a459d2311e1a1c6c17684970c8e22cc3238497236a467c1fe979580264f82bc8c8211e1a5db476d90e901c25e0abb6c0d705da596e20d94aea82b11cc35052b580a2039487e52758912596c78346e988e63c02186c1f300a218fc25486e9057a030c06b80d3263a3c1c77b8efb0c020c3478287a1289e071c93a46e989521c6c31f82df0dd23bd40ea92591de51ba63748efb1016205441c86eb0d4e1ab478291198b1e447a374c4a903e6014417d931d06ee03849e98ef7039e3bcc2a092a7261a0d44ad5970482b3026c31f880b102a20e437486a70d5a3c140ac911e8dd31c6c31f82df0dd10af638d863f05be484403a807300163bec77a911904d20ddc17d82c3102a0af441c86a70dd5484616f804d22e61f7c8bb8217043222541618efb0dd60cac89a86a706e6448a43ac63f10ea5db20acc1cb014e056425890dd264a3bdc0e681d32f21437625180570e3618fc36e82df263a3bec4058811102a465c88888390f8e1bac353906d08e63c0495a8edb21ae437488a851509de3bcc96f80ef0279056638d863f014e072c16f8f0710423c0c02b84a3282a5e5477f8159263a3bec405881510e620e490886eb08ba1a9c22a579583be075cbc8cf0b0b1e3bd2a0ac4a30e36439422d845d0d4e130c9328871912a21c20accf0710423c0c25180570dba0c1c33e87410e3618fc05381cb05be5e4477a81cd03aa076477b8ef31e1615042c596e32f2a055c0ac80192c56099c30f8815282a21cc22e9210af2b05941058f09259a39c2bc8c63f014e097c2c78f0b03ba074c7798ef701fe5e4499f8efb10162054bc9c8390ddd5e4607080b10cfa4b3cb3d8295229a276243ac001001621d2bc6c63b03ce12a402b866d0cb23be478682df2f164aec0608f0701c23b6c219978f2f1a3c12bc7c077090e017abc6c4a903ce015cbc580c101c23b6c3368ef922021504409c8131de55e2e18195d9876a3bfa945d18b1de5082622e928b1dfe075c0ed8ef51de65764104879d289d4a2e252809b014a072c3d4925f2caa0eac38b86a70d760d842618efb251621b2bc4c4892f16231442091b510d60ff490883c508ba5e24780578b85c61c7424486eeaf132084403c8071e19208631e841905c61c74244882107fa5e1c42848218e3a0b8c31e8489104222ce46286ee90430f147808013000e1c7417180d710420c44161863d08321f248cf88b300ba09a43498edb1df2189c01c93f18506487a410c63d05c61c74244882110821bba86dcefd05c61c7424480d70836436c786978910a21f349f8930eaf1318f4bc3c8950ddd436e17180d7083652bc1428ef88c6707bc319815902aa14cc00c8f09082e107c78390db1db518ce0be86331db6059c0b18f091dee104420e8f01250b3c34942978587823bf2319c1ef00b2107c20a841b08423c247808f071e1a0594299849f0bf64a6c2f185dd0032040408187a70ec618cc1f884730b315e0e1e08ef6acaf0bbc24684070bbe14542a085370c763c2c78481df0dde4d0444988c6a1bb3c3c86b90dd0a2a150429b863b1e163c2424c96571dfe0bbc0ef86ef118e224c2de85e70bd63bdc4b6816314a1595e9188f0f03de039424e8053263a3bec17490d70a823c2c24c90dd0c7614f488a80c105fe3be4b2b82190c3e09a440a88390dd61ab4782934701fe4b7abc0c7190e363c1c77e82f511e95dfe3d78a14a96f191c1e28497080547e628a8541296e3c2c26d849903be47e2bbec48d01a21c7493e80628ca3195c32855ab810a0722a26d44d1dc2106c83e544d881e10547754d978f06365a528d5ab289a159c528577ba29a5de6020813094931b6c52457778a6a14ac3b157758a8a1d8ab6ad5c5134d054e0a987770a95365e3c287871b2d3e461c289fe88cf5b547c884671e0d5b56234845f1e09490606892412da95dce0e7851b027d5dc6078919aaedf05342b94135808604d2b6ac45f2da95db6176805eaed700e40355507871a541ab59c6f32d655da60a0941700220feabb3c38103d60deabb2c75f0d720eba4f0c5a50b52))) (q (ReplayFast.packedGroup 6 0x3bda037c06f03c63bdc932c1ef04c901bebf0806ea2fb198413d406f9de6072c05d8edb00de03349328f092fd204fc88887cb00c610d420f8f0d27b63c0a037cef703ca3bfc0f38f0b03c23bd405d822104f601bc31d8f0f2332126417787ef2fae2254067917ca4cb4994787822100dd499676d80cd03965f4cbf580010006466c17182e904ca3bf49328efaafd703340e597eb26d3016c0049368afd701240e580cd23d245d477a82ef03d63bfabf4cf090a325f92bf1c7f110a61002037c0bb04f6196c78694d11e0602bcbf1806f1db610844ee57e7a22604fabf1c0bb04f2052477997e30a425f9678581f303ce099477b57e3817609e40a48ef31e1a09ec31d81cb027e1fc488888530f965f8476d842100c2001c1ff57e18fba038cbd457df9126213abe9c4970932124c7818f0b09f23c128bed17d1df95e4e2908400a46f5e4c0f292371ded5e4e77f97932fa55f66bec8ef6afa73b6c77f82ef04ca3bdc0f081e71dea3c2c24c82812fae033c77e5237af0a07cc785849903d63bd403980bd1db60334be99643246e3c0abeec3b91dfd0c961688324afb7580c20357d987723bf2bebc0f500e65f560e5919aafa70ba417782e31df63bfc77e9265a2de0e6499b5237a3fa437628a84069ea30124176863f22e622840028f5082b3015c060931d05b60bfc17a8efb1df23bf403a8219246e09a406793eb102a056441c842d086649947808f070d5a3c1486e90d8afa30bb424286eeaf9f18ec38657cd85ba0ba477e8f0f01d6128490057cb8842190495757c99e1a10642448ef301c63b6c068817101ce018c3e388490fce466477a81e124024d9c31d91f508023c1429084a51e15038e071828724cd5f1e77b834d04c9488e0739222af8b3bccbe1c34d2bb15f0602a834b0ec6040c85c84f485170a1c1458efd10423c32bdfc7dd2f055e161439784af5f1f74bd78ef6af3f1f74bda5793850e5e7a3eed7931e1a5ee40b787dcaf7743ac77e57b98efe3c228f1c2f723c55ec60709266a4c7498c09f57aba2063c12bcfc3b51df95e4e07090e8a46f190431f8f03246e3c3abc6c71d2f261f82bc3c367030d595e787871d091a035c31d82db017e1454b2b8ef30096076c0078ef905f23becbc39352801f076c02593ff237205048cf800ea7ff002400593feae430bfcbc88ef8ae3301d410c93eaaceb0b6c1798ef904324f2e13487ed2795543e38e950e861b3c3c24b849909263c0c7858f050a5e3c244e8852f223e25b42e085cf160102de77981dd1e16075477a80a70c76145410c8f092cea3bfc17a8efd06063c3c3b980bf016e15348828023020a4434786830d02b210d476d567585b6076ca338268ac2b3bcc1a68efeaa5f0d340ad94d9820258529eac0eb1e0e1224245848d1e063c2c78785412bd54d1628a85212f55495617f8021020a49543b196030ee609fa92ac0ef0042145417f80550cca09fc92a813d0fe2214c9418f032a7a43f492f93d52e421adc77e8f05078257d477b90f5264949560f5834905fe08a41bb82c10d724ebcb0181a2a17f21243f390b3069a04fc77950b3a17e42cc781863b0cb61004927c4211e19450e2a08f0a962307cc3d486bb0b3217923ebc37727a6015c0f984a9263a030c3eb8efd01c63b6c5889141a3163be2588d0cb06325ba49b587750692199c3b147d786ee4f4c25481f3263a1f5c78291010b1e54bc29f81a30d7a45023ebd35f06ee4f4c25481f3263a1f5c92a8f0891231a9c16047d780960ddc3eb81a5267e536498480190c3e58aa441c51528ce220c31f92311e19220e17682668023004400993fe9013213c4289111230204ec007c00f04d115a6437886b234259d228fc41b255e0f3631d86410e261cc478643bd80a2038c0604265876e3bfa10dc41b083e3c1c2fd8f0883ff15a478583cd0a2e3c240b28ef703a6147428f919702c6012406183b71dfe0d3477c80630f961f3c404887303fe2284005826083ff074c06180b3015e02b475282df240a0bb478385ed222e07fc26083bd0da616bc46088ed119e086c392864104c915a678583cd0a2e3c240b28ef70836220a1e6cf0b02c601240618891079a106c783932501d63bdc2b48efd03a63c1403b93452e320b7cbd88efe91233c2c44885e704163bdc0e985bc8ad32104448816301660f3420a841b08423c047838f0d01d6436423984d50e5e3bf42be84550e2e3c3c35390af05c63bfc375834d0c8e3be21e6c14d02c621241e68ef70ad2220e78380eb2f0915a62f68dd0879b07d4992820501ce082c0b2841b1dfa3c242f485171622493c9f183fb11060eec1e691430ad15c660e882e11141514677e81f500b203b40bd80c30162514401280052f2e18dc9f58ef904420a14a4a8278a4eb10841fe920da41a018a8c3c07505ce46e20b1c14900a612140b18edb2f3e3c24bdd91871e06125cbdc8f0f1df20c040605187829a12142068053029a058cbcf817b2f1a3c1c7848edb013e05248c38f0f092612647828f0b24ea4aec13b8ef8a30f18ecb8c866d0cb23bec77c8f0d101610d48c3578d813e029c2448487091612347818f051e163c3cb718e552f1a3bf2bcfc485029a5e7c78384892f7b101c781579f890a05340a484071e06125424b8f0b1e1e17ec3ce85e2a4eb0534bde8f0b2f3e12c40a2814924ea3bfcbda805323ca) (q (ReplayFast.packedGroup 6 0xedc0738ef6a1bb034402e841b086610c47818f0d1e12512c33097770815429e24682ef23713d46026821900ea03448c192091dea467c9a191871e1607440ed8ef71de603fc8f2899ba4a63c22441c2f11ea11f5e17b91c68cc71b741fb86751df218ec3ee8edb083e125c2b4971710163bfc77d82f51ea115a640a919710a61f1c1fe800700c10d760b291ba85270a4c143867484cb4f4c23141f185d259ba0f3c0a30fba3bdc0f38efd03e24ad4bee41f181ca499c1418f031e1e3bf420e8ef883cf01443ee8ef724de09920f0d41707f5028e25487dd1dee0144037935f080e145429785411e123bcc0518ef90cda19847878f0d03c6078478380e52d9a46a20f0c48d03c1078e03782db05c6079a0f0c1cf009603442f78719085e15a426340a383c2028c78384a90fba3bdc03781e305b60b7c0f3c3bd1df9078e9af863b0952101c28a85411de6073c0e58eff01a2506c8fe8efb0fae3bd20f0c7dd1dee12a420385411de6073c28a935f0c7602a493141cba8ce5c5a051c7dd1dee12a420385411de6073c28a935f0c76014403780e501463c3c060813f05fa1fbc77d814ba302202a051c7dd1dee3bcc0e7888280df072c76d87dd1dee01bc78581f304c901be0e58edb0fba3bdc03792651de501be3318f070916072c76d87dd1dee03440a58f0300de3be405e81e103d63bfc17580a30c76103488185151e0a01dc8d141e180de3be40e58edb03c20b7cbdd41e19dea01cc98c86631e0e122c06897d48397072c3318f0701a2052c781806f1df202f421884331e123c342ef8407294218ec32c85150a6e3c2c7878ef3223e0bb400791fd1dfe07ac77a41cb8cc63c1c0e5848b2fc9072e0f18ef703c23b6c1e097ba814701bc77c86631e0e034405181cb28a5028e3318f0701a2052c781806f1df202f403980a31dea07a40f58ef31dfe437400741e18cc63c1c06881e100e600040048ef503d207ac7798eff29124a820f0c6631e0e03440f3806f1df2072c0f0805e83cb14dc77941e38cc63c1c068806f1df2072c3ee81e303ca5fd476d40d181a2035492641e78c76052c78180bd0bbd07861758eff13365fa20a5c6631e0e078477981e31dee035424481e91dea01cc0e5806f1df201340f78eff05d6228443581f11e1617b40a58edb0836130422e80ab112602f42dd857d0b02114c782414b83c23bcc0a5816706b9052e3318f0703c23bcc0f18ef703e23c2c2f68f090c16105c28b8a3d029637420f0c6631e0e12240378ef90396078477b80d503ce148478581f303da3bfc77a931905d601cc8cd435d815e0d720f3c6631e0e078477b80d50912079c77f81eb1dea47f40378ef905be3bf43318f0703c23bdc24480d5255a4faa0f3c6631e0e078477b848901aa4ab497341e18cc63c1c244806f1df21f740f081e703ca3b6c77a8f0b1dfe034429090a68cc7479c77e866327d743ac76d52e7af3e3b6a8f3c66323135efc76d511f892a4b9c7814663a3123bfc0f781eb1de63bd433191112331198e3318f0d23123bfc0f98f0b03d6079477b80cd23ce3c0c9738ef500e601bc77c804d0396447c05552e7893248dea2a8f0ea23f01bc77c80bb05ca0b7c88f51e7a3123bfc0f58ef500e6079477b80cd03e63c2c0f78ef30cc63c340378ef9039602ec24a8521284a590c77e82e51ea23bea8c4d1891de6078cbda518f87723bda8c4c06f1df20bac0e591892f363bdc066918aa3131fbc8c0806f1df2198c78681cb017619e490480cf223f3bec77e8f5185a2479a331c06f1df2198c0668ef703c607840f28ef31dea3bfcbcd918f0fde444400291810f965fbc31d97168e6f1cdc26d4663a5ce01bc77c81cb0cc63c0c32084212dc20bac77f923713374624031466393363c1403b806f1df25fdc78592e7039602f405a8f511e1e447c784943300b60094002840721c61dcc295863b0cc61d8c8b993eb2c260b94bf5cefd266e3beaa19c07700de3be43e387c90fce4d0cbf48efea23f01bc77c97f71e1610d403187c70f921f9c9a18eff03de07ac7798ef50a324c64a19499b80de3be4bfb867d017a02ec8819101222a18ec4cd8f01005610b402e87c7232e202c77d97eb223e4d1c277819726b60b02bf5c61f0d7619ca4cdd101220611cc4cd906d270a187cbae52e7817a02bc04f97f31e1e5fdc785849509223c0c78297eb085a440c780847313364b9c26c57eb813e5fdc78584951e065facbfcc7c700c55fde0378ef9039607c40f997f59de619e477f57f3813e02a40378ef90396126478581f125155fae8cb80a900de3be4bf5863b04cd49de160845b06c249dabf5c7e7013e01bc77c81cb2fe63bfcbf58f0b03e219e477957f383ca07bc0f581f31dee3bcc98c8f0b11e2124428a96e31e095fae24897aa80df5fac03757f1817a02bc26d57ed81a6033c926cef70fba3b6a91bc1cb03de07ac0f98ef326324934785406f80de1f1c91b9785af0a3b6a91bc06f246e5f5e1428f0ca46f01bc91b82811df948debeb806f017a02ec0678063086a10847848f030e1a19b42038f0f0a6e48dc77957d780de09ccbeb8edb05020a1477e8f0d019e5fac3e3806308665fb2bf5c06f05025fac77e57ef80b6018406897ed88423c1c8718f02af37078c0f0979aafd71f9caec97e983de07acbcdd79b1de55f862068f02afaf01bcbc2c7dd2f0a) (ReplayFast.packedGroup 6 0x1a9c31d8f0f1dea075c03981e30fbe225437845b981fe3bd41c882871df20404010866f0b723bea448c63b1e1e03fc77a81d707220a1c77c81030202078c01087630c3e19bc77d941b10b7040407f8499091a125c7858f071e06448486b466f86fa0b022dcc80b102220d495f428780de0a1c0a2834d1dfe16e413983b5076e3bf493c8ef68b730a1c1a68eff076a4d9c77e4353a64a03acbd442db892e0a2c76d90db08360a243dd863d1e190a1e0818101004209fc1438f030527199c3378762850f040c080802104fe1fec787863b04f203fc77a81e3050e0a4c76d835305b60764785849f1e0e45bc86d4353892e03bc01080d1019e3c1c77e849b093e0a247828f0b1e1a0f2c2c0842107fa216c4258efb0fe621649d682e788920d8444842db8ff60a4c76d8f0f092e18ec03982da85270fdc3ee82932f510a1e0818101004209fc3fd8f0f04f2007403780c1050e3b6c14580e51e0d0a1e00e806f0182030c0818101004209fc3fd8f0f092e09e431d80ff1dea01cc0f1828705b71eec21097d6850f007403780c103b207347858ef7264a4cec86d41e380420b6c2dc82871e1e0b9c13f81e31de6040408187fa83c70b6c1a982871e1e00842dc82e704fe1c0437f81e31e06029407791c7237701bca1b813b1e16145428d85e31e1217fc8dd51c785b600740378353050e3c3c01085b905ce09fc38080c10cb63c3431d81e31e0602a404e87f12222214c3e58b1108320ff4003805d2d123b6a588cf0701ca3b6c210806285cf0a1c78781e31e060d4c2dc80a901de01bc19f82e70c76196c33286ff0e021fec7869603020613cc77985e51e1650dc95c87f11e0a214c35d97931df610649568f0685cf078c78185b9014a027416d80ef004209ec9b38efd05c23bfc1a68ef32f0a04e488887cb00c64d44927428783c63c0c1a985b90152027416d80210dba0b8c77e82e71e0a0f2c959827b050e0a2476d8f0d0c7a49d2173c2e31dfa0bbc77f81e306a616e416d802100de0b9c13f827905125d041d642e786a60ba477d86bd05c63bf41778eff0dba078c78185b9015202741a793670c7619c417397af1db50b9e95894631e01078e1a985b905ce3c143848f0f05de078c77f470980424c8433686b7067e471a0f1c2db003a01bc1738f05094603041a985b90032008417482e303c63bec77e86bd267a1c2413f82790cde0c6415c954522a254bc0b889fc8e130b9c78284a306a60ba477d86bd067e5f6a173c5b90e120cfc1738eff069a2c449018f0f05d20b8cbf552039de619b499c84f124aa0422173c33f06a616e417782e71e1e3bec33686b9238f580c99c513386ee3bd2889c01d01ca4862588c5b922a210ec5888f0f0cda4a0a588c3530032008436e82e912023bec157825a8e1310ec1a985b905b6008413f932125650d4e2dc83531e1e0ba41718efb1dfa0b4489943838e1204ea1a9c0ef0706128425584ad094e3c1c7818f0b1e0a1c541a98ef30a4250dc384d1132be90d4e01085b905b61c2413f80ff02060d4c1a68eff2a36471a38ac41b250a3b6a384c38309563c0c2538f05079612b478584a11e0e16e405480ef0032007431d865b1e1a10641fe884b0fe61c241b09613275a1fec0838ef48e130e0c384863b094e3c142568f0b09563c0c2dc82db01de00841608efb05ce3bfc90192b91de50e0e2dc80a9013a0b6c00c801d004201bc060838305823bec16e82e71dfa3bfc1de8edb063e18ec32d86650cda3c34781916f2c560d3493a81071de6001c8f48ef4863f1c3c18f827a87070b6c00e806f018216e400c80212c260e0c3fd827f0e1e09ec38a831f07365e8c77e47fb8cca5af21c1c01d0032584c1b085b905b603bc010806f020613cc08384f11de6116c77a8f05070618ec3368f0306fa482c9228f0a870709fc38a839b27ce0e0a2dcc019003a3be417582df05ca3bfc77e8efb25ce584c1bb941d1df20b9477d82eb1dfe4b9c1bb801d0032584c95a82ed1e1e008403786b90b723c2c3fd84f12a8a150c08447fb8f522c4427985e48b733be41728efb05da3c3c35d8f050d4e0bac77f92e706ee3bd41b082df1dfa4ad400e933d1dee481478380a9014a03bc2f68581275a1fec42f8897089216e41e585152bd63c0a973cef905be3bf403782db256a0ef476d82eb1dfe007499e8ef7240a3c1c1728efb05da3c3c054809d00420b0435c83a510560cfcb0187a924de1bfc785810326723bccac58f02a56b3be41758eff05b601bc95a83ab05da3c3c2538f0509563c0c1e584ad1e1600741728efb05be3bf41758eff015203bc00c83612c260ddc77a8581275a1fec42f84490d4e507295ac2ed1e1e0b9477d82df1dfa0b6c010870505a20aea902c2ed1e1e01bc2509204a55b5f341728ef8a4df1e9435c8762a4cb129c35b9346a49b17a42188ded0f5e380a131c63f05da09a440a88392fa1007e010806f003e3bcc0ad93bf0ee6441200fc48d01a2188431d86dd0096007c1318ef905e608a413686610cde4f4477d8f0d00ea0ba438c87df1142225443586eb0d4e1ab478284a326361154277845d2f42130a131c01f04c601d41118efa84c70bb4025848d01a2085c131401f803e07740e781db1e163bdc77f84a92679479e17685210c8e4f2a8f2c48d092e3c1c47a8f02a38f0b9c77d51bb9dee460e0e78138a23f)))) (q (q (ReplayFast.packedGroup 6 0x30406182871df203fc77a81e30926034c781864705cf0d4477b81cd05cd0d4606187dd264a061687a94af1db5034e0348407019e3c3c249801d00de01a406080c3050e3be402680ff1dea01cc08081e30a2a448478581d90b0202ac44985be819f007403780690182030c0fc8eff050e3be402680ff1dea01cc081810103c6034c1e386a7019e3c141d7835109a61d8c35c97651df6054410c9209101a467c8ce885923720a940c0818486a3034c03781f91dfe0d441d643af80de03fc080810303f23bfc1e380cf1e0a18ec33483af1e05033e35b86bb019e1d8a1e3c0d3003a01bc03480c1018607e477f82871df2040c08081e32caa1c4431d86690ca21c5c7818f0d075e3c1422a845d09a23c1c2448419098648cc13343af803a01bc03480c101860a1c77c80ff1dea078c24782e7039a3bdc3ee932521ea1edc76d42e780e6446a069c01d00de01a406080c303f23bfc1438ef9009a03fc77a8073020604040f180ef00421e943d487631e1607640698f050922160405587df0fc21fdc449918110be4eb42df83610a2a061416092091df50616353861f08924ce41e58f0281a71adc8e340cf8f4a0d441d74069850e3be406782e71df6121402680ff1dea01cc0f180691e0612a478581d90fbe4604904406981a63c1c1438ef9019e0b9c77d8219090a013407f8ef500e6078c0778ea500d23c3c25684a71e163c140ec85810e2a0f2c05591b90fc245cc3fb91b510be190c32493ad030a57d4224844306ca0da428e86ab240d01a610c848501fe3bd40f1801927c2191c40a941b10a607640348f0b0796129478240d3819e0b9c77d8485016607e477f82871df203fc77a81e3093a48ac24f8f031e1e3c2c32381d92835033e1438ef901fe3bd4081806f01a216e47838f0f093a127c24d8f031e16166c78286470b02034c76d80cf019a3bf477b835d1e12107c3318de081a73bd40688f0709363c1424f8f0b0b02127478780d3246219d2069c7dd1dee034c77e8ef901a23c1c24e8f030c8e0a345d942e7890a0a1c77c80ff1dea078c17381d9039a3c2c77b84ad0952127c3ee8f0f1e063c1c76d864721ea1eda173c485050e3be402680ff1dea01cc0f1801901561f7c8dc87e10fee46048da885f05ce3c3c1e384a309363c0c78386472f2a01a624280b307fa23a420b8edb2f5a01a21e3c0ff1dea01cc0f18485050e3be402680ab0fee1f8442f82e71e1e46e48da80b303f23bfc077801900423c141e382c106c24eb478584a9093e3c0c7838647079647d41fe8edb0c66051403443c79e0a3c3c242807303c601343f0885f237246d43ef88950d4e24041e385811e1612a424f8f031e0e191c1e586eb07fa12dc22243c7890a00642248447078e11741f88f0085cf12140778021095612b42538f031e163c142c093ad07960b9a0fcc2871df2013407f8ef500e604040f180ef00420e440eb81f90b7221743fb866f090a12ac25684a70fc23c0c7858f0510be16049d683cb06ce16ec224466f90ba1fdc0fc85b901fe3bd40eb8391050e3be403981030202078c010806f102e18ec3348f0321fe3bec33788910d4e1aec7858f05092a1604bcc50ff83ae078c077821906ce506c4058187091e20342be8f05233a116c35382a4912319bc35c86bb0ec616649324817803a01bc060885d0fee07e42dc80ff1dea075c1c882871df2040c08080ef0042134c92288171e0a224433790ff1df615f4bc3481783f249144638f030b7203fc77a807303c6075c1438ef9009a0404081801d00de030426987e110be217441a839100420f2c40b866f257e3bea40bc04d00de1a9c224857d24ca1d8c35c8816a4cb1e8c2a185e4a48b07e42dc80ff1dea01cc0f181d7050e3be402681010206007403780c109a61f8442f885d0fee0e4407780211e1649147828581275a0d9c77d866f0d721a9c3b1844907963c0c2a29338a48b3bd444891c78b2a116a448c04d0d4e1aec40bc8171df5134e2698f0b092a12447818f050deb4ce4932977489a701bc4638f0309123c1c269848f1e09134e44884d109a64fdc9dd86f50ec6150c2f148c78a824ce242ec1f90b7203fc77a81d7050e3be40268073020604040f180ab10ba3c2c4638489090e3c0c78285410cd25b8a463c101020607e407f8ef503ae01cc0f182871df201342dc80ab003a01bc24280c110ba3c2c7839325242e5f62448c70f0e261adc3d1876290bb12547818669250516e600e806f0186034406084a11e0d07e607f8ef503ae0e441438ef90202078c077801d004201bc78785b9018603440608f07093a127c24d8f031e163c1432385811122145c78481f9118e2174b6e90bd0b771a9c3378efa83f30344783849f1e16126c7828581013e1fdc44981850b7606942f381f9296a3bda448d34b2fbe42ba2dccf0f01fe3bd40eb82871df2013403981e31122471c3ef80ab2372460444991b50b7214549228f030c8e100c0098268a48b145407f8ef503ae150429b8f0b1e124d04905d0e31e0d16e607f8ef500e6078c0eb82871df201348e387df112a482c78585b90c8e102c78145b983c65b7435385b8a4170a1c77c80ff1dea01cc0eb91c72502480e781864728a5471e08080ff0932125c2498f0b1e063c1489096e291233c3c1438ef9009a03fc31d88910ee616e48e3848d092e3c1c86b8f02a38f) (q (ReplayFast.packedGroup 6 0x134779801d00de121424480c11e0e03949928edb11de3bda02fd7ed050e3c3c1388ef9009a05f449c8ef303aa01a478181e301de01bc05f830305fa3bfc77d836700be0b9c0c38495091e12242be8f0b1e0a3c1c22d87070bca471427891c0850f0a1c77e97ed063d0a1e14380bf00d23c0c1388ef90c8e013477981d501de01bc17882f51df63bfc10c967506ce479c28a851b155e0c7c7858f09101a03443f98f072882061a143c0691e0609c477c864706a20c7a138c0691e06013477980ef003a00840378271050e030c06897ed1e0e3bf417992010fae485c13d849b1e1e3c2c1448f051e1a18f495c428780e6013477981d503c6012c14380ab222203bc09c428780d23c0c00e806f092e12542448f0f1e163c1c180914b242e5ea2138c17d00d23c0c026801d004201bc14382ff075e09c413c833f021213cc27882e7090a125c24a80c11e1e3c2c3d490c684e305f4026806905b60a1413842db85b63c1c14382ff075e013477981d500e601a4781804b03c603bc00e806f0cb6128478680c116221f1c3f388a1092a46ec3d48f0a85b709cc14382ff075e18ec0268ef303aa01cc0348f030096078c24482db0fc23c3c429865b1e1a1064bc992291e150ebe31d835180d23c0c0268ef301de007403780c301a20304783849f09363c2c95c8f04850f01340be893900420a1c78683512fda3bf414491d3067e0d621a8c2871e1a196c787831f80d23c0c24b82e7809a3bcc03981d5057b03bc0f1919a850f3bfc0be80691e06013400e806f0cfa09c41808287090a12240608f07264a03ac77b97dd1df90a1e026806902fa19f413883010b7218ec77981d500e63c0c02581e301de007403787df0fc22284055883310a61f1c88894371e1612b40608b1108320ff41e58f05257e0e5477d83610d765372138c9392e1219c43ae810881ff1c5c38e925f1e1d033e01580d12482130c782845d2785028e1bb8efa80d301a42548f0b009a3bcc24281dd093a3c1c06880ef03c6128c7828077233501a60268ef303c6006403784070bbe145431d80691e0e028c76d87dd2226039477b806b039e09c49318ef88147028c77e840709e214542ef804d1de603bc067852f1e16077409d91112fda18ec0268ef303c64d8477c82930cda04147878ef5093247f2067c0a31dfa5fb42ef863b080e078c78480ff22221f2c9b08ef90cc23c3421a8062814701a478385df080e007403780cf01d61f5c426830c80d3177c31d840703c6034415e8f0b0a5e3c240518edb050e03fc2188efd0fde444403491810f963be497f805c850f101c15e8f0b0a5e3c2407f911108621f2c14342bd81a2177c31d840709e214540268ef303c603bc0ee848b028201cc9ff8ef51df204141494287afda018a034c02100de033c179920111ea47940348f0682b3056402e41f9ac8e0566002826081ff013477980ef0a2a04f2067c04d1de603bc06782f305ea0bc477c8eff1df6101c2ef85150c764ef4069c7ed1015033e0268ef303c603bc00e806f018223d41de80c301ce3c1c76d8ef7039e04e48cd911100e600043e58ef500ba04140838433221a3c32034c4871e1e3c143368709063d017e3fa919f04320982026c1e301de03fc08081031dea01cc03480d300be3c3c17b830305fa0c0477e8eff1df63be4bf68367009a05640678f03118e3c2c37a8f05275a12448c940cf80d2017c78783011df20bf477d920900d2017c78783011df2013407f8ef506063bfc17e8efb06ce086417b8efd2fda034c05f807303c603bc406919f233a1fcc8dc82a5030e123c35380ce82b301a402f8f0f06023be417e8efb04320bdc77e97ed06063bfc05f80ff1dea040c08081e30c7619a478190ff0ff209a202fc06900be3bf417882f31df63be40ac880d03f218ec40541f982b22034034805f1dfa0bcc77c82f11df607e45578f0283f301a405f840882b303fc77a806900be3bf417a8eff05e23bec1b382f31df2086406980bf03c603bc8ce87f3054a061c35386ad019f15f422d8f0480bf01a402f8ef905fe576202fd7ed01a601a405f80ff1dea01cc0f180cf1e16126402f8edb02b23c0c93597ed28363bec17d94531dfd0566bc8841d1e0d017e06980ff1dea01cc0f1805f1e06191c88d405f81a603fc77a807303c601a405f81030202017c88684071e1a14dc21a8f0880bf49ac02f40cf819e123424b8f07075e3c0a067c04d2fda034c03480ff1dea01cc081810103c61f7c8c080cf1dfe034c07f8ef500e601a405f92592405033ebf680bf01620bec15e8efb1e1a086487493e11db6033c78140d380d202fc05880ff1dea040c08081e3003a026c05381d9039a075c7858ef71dfe43f43ee933d05fe3c3c76d8efd1df2033c78194af2eda108410d8f0709b61ce478640cf80de05642a08f0d0cba1032034c0ff1dea01a41738f03019e076492c8f0a819f007403780690182034c77b9325019e3c3c9118efd0e3a123406181f91dfe0a1c77c80ff1dea01cc1a8921081a7033c787885b01a50ebe2a090d681a703fc77a81cd06a2034c78280cf1e1e007403780690182030c1438ef9009a01cc0f180ef004202ac3ef87f7112a506c3788efb0d4e49da1a8c2e71e0601a493542e7819e3c3c00e806f00d2030406182871df203fc77a81e30c8e125c17340d3819e3c3c00e806f00d2) (ReplayFast.packedGroup 6 0x7403780d31e16084c09d814b1e1e0b6c25680c1027a3c1c99292271dee50f477e413d8276034c785814b1e1e0b6c1438213009a3bcc0f180ef027a3bdc0e78140827b052c78780d31e1604f477c80691e06078c00e87dd1caa43d476d8efd030a214442991810f9e07e20c2c0691e0604f477c90f5003a052c78780d31e16395477e87dd1db6522c31d804d1de6078c025821302760a1c16d87db00de12b4060805f1dea57d41fd8f050026163c1048452829704ec0698f0b003a017c77a814b1dfa489c78380691e0604f477c8647050e084c0268ef303c609c40e78ef70fba06120a5c0691e0604f477c864701a63c2c09d82870426013477981e3003a09c40e78ef70fba4aec76d976d1e0d04ee109813d1df201a4781804d1de6078c145813b057a3c3c323800f1dfe0bd417d8efd1df65c844058f07102a214c9a594b71e0a4364780413b842604f477c80691e06013477980ef01365fb477e82f705e204ec7878efb0fde191c0a542bd8426013477981e301de0c0c17e8eff1df6076c907428b8426034c785805f1dea013477981e301de163c782807705160af478783031dfe076c0a042bd8516017c77a80d31e16163c782857d042604f477c80691e06013477981e30c8e003c9a78eff0d5a0bec77d428b8426034c785804d1de603bc04d97ed1dfa0bdc178813b1e1e3bec3f488590515084e09e8ef901a63c2c0348f03009a3bcc03785150a363c2410980d12fda0a1c7838efd017e17ec17b82f10bba3c3c77d86471016503c145421380d23c0c0268ef30a363c2428a813d1df2034c785805f1dea078c00e8213039e076c77b8eff0fba0ef476d8f0f057a4aec78390f5295d0af62ff80b1017e43dc0c8939884270134779851503c603bc109834f0426013477981e301de466c0348f03027a3be432386dd01a63c2c02f8ef5003a01bc03a80770e3e3bec78284a50b1e116c06090c70d7a55a2109c13d1df2034c785805f1dea01a4781806f017e084c03a80771df63c1417e858f08b63c3c2f286bd0c8e55a438f4213809a0af4779413d827a0bcc77e82ff1dfe084c8c7428b80be3bd40348f030afa163c85e8f04842704f417c8efb00ea078c1798efd2fda0134779804b05fe3bfc0ed87e110be0c0478780bf01a63c2c02f8ef500d23c0c10985150a363c242ff835121ee3c142be90bc842704f41798efd2fda013477982ff1dfe076c17c8efb00ea078c0778140827b034c785805f1dea041c0268ef303c603bc00e806f050e084c09e8f0f05b612b4060814103b63bfc3d492550812431a09ec213063e01a4781804d1de603bc1458edb08360f1c31d8401109e444409e441d9e06106c03143c785163b6c0348f03004209ec9b390da84270c7c0698f0b050e013477981e301de084c76d87dd1dee073c145834f9e1e0b6c8cd428b80be3bd408380691e06006400e8021051609e413d962b0caa3c3407188211df9084e0348f03009a3bcc28d8f090a2a0c7c0698f0b050e017c77a81e301de01bc1a7919b039e076c77b8eff0bfe0d4478283bd078e02cc10985db081306641d542139e1e034c78585ff063e017c77a8107020a01a4781804d004201bc3d38763081209ec86d821305125f22204c0691e060f2c0698f0b050e18ec32a92751e190f1e28a80691e060134779851b1e120ef4787805f1dea041c082801d00424cec9a68efd21b61e9c410827b0ec6195478643bd895a1ea49a64351894a4dea1a7c0691e06106c0698f0b00be3bd4037807700023c1402e84a50b1e114c3e785dd08ba21cc2f384c0863f034c785828700be3bd40348f03009a3bcc02581e3003a01bc78392bb093e3bdc06081cf01ca3b6c18f85150a363c242fd85dd0afa163c782807707961f64450921310b21f1c015844316223c0422e8806863f034c785805f1dea01a4781804d1de6078c077814128b601dc20a8f051e02163c86c4287803a01bc06180d10182127c78340d381a63be414382ff009a3bcc0ee80691e06148402f8ef5020e04140f180ef004250dc3f88853063e050403a8077001a3bec782840306ee18eca6e827f0d7a0d3c3b1431f80d23c0c01097ed0b720d4477e831f1e1d0a1e0698ef900d23c0c00e802100de0a1c06180d12fda3c1c77e87d705e63c3c1a8831f8c7a18ec786828904f50a1e77f80691e0603bc0268ef3286e1fc442991a101a63be40ee852100be3bd4082804b03c600840a09187001a3bec20182f90c7609fc1ac89a70ee226b2069c2871dfa01a4781831f1e1e191c069804d1de6077429081e301de0d449ff814081a701a4781804d1de603bc1788efb01a650da18fc2871dfa013477981dd00d23c0c29081e301de0bdc2dc814105b7017c77a802100ea01dc77d82db1e090a1e0268ef303ba01a4781852103c603bcbf682871db61f7477b83bd1e1e0504010807500ee3bec782831f0d765c4a1ded7ed009a3bcc0ee80691e0614840f183af8c8e09c218fc05f1dea0ddcbee4287afda0a1a16dc4a70d760b040cc845a850f013477981e303ba462a138d2c12dbe100a02fc05f050e3c3c1388ef9009a3bcc0ea81e300de0bdc2dc82db077a0b9e8c58eda85b70a1c787804d1de6075403980691e06012c0f18485094e12b425087e11e0a3c2c78388530796148438a83fa80bf3bf402f97ed04e23be417380691e06))) (q (q (ReplayFast.packedGroup 6 0x3c2410d86051e163bdc0e9911a81a33c0c783848906a23b6c20d80d100c2007c03792011df2061416881e51df50b4617882d1064d079617287b683b30bc4192418580c201bc9008ef91e0e3c0c0088f0d0e623c3c17683511db60344b2d4061802201d405f80611e1901d61478f0c80bb106cbd2401f80223c34147801f1df218ec0088f0d23c63c3c3238f0324160044786805d05e2018639d832880bf10c42f4927d2f49017606880111e1a478c787801f1df2191c781863b22063c14249807705da0d4476d8efb04321ab42ef840b26be0c8478582c30d8607c492688191e124f240f2401f8c764d9a008c0110c76017c008806f0c7e19047878f0305ee2332008c01106a23b6c02b8f030842261c008805700aa014c33e948d2952004402b83511db63c0c210895e80230174787867d06a23b6c03781d9003e3be433a8011109a030477d818505ea01d44058eff233e465c3e3806306a23b6c21a8f0929425f4c9a18f0a803f076402e8f0f00de480400f8f03078e3c1c24d8f0506a23b6c1e5806910a61f3c210840900c10f1e1a88edb0842007411093151e02056401588530f9e5e9200fc48505e6007403788f50952128c2028f071e163c141e38025221609d400f43c780ee0d4476d82f300de23d478384330e32034402497a524821f343e787c91e0222d44398693222e131c26186271dee179c2f4845d07da3c2428285790526059477981dd23e2429c1748eff1df60d241b983a483b3076402f4263845609ea0ecc05d1e1e0d4476d806f05da004406081850bbe3c0c24b814a80230bb41a88edb00de02fc242801102963c0c47a84a909463c1c7858f050e3210ccbc7826303b2077c10c8ef51dfe3bec1bb9336829710843db401186a23b6c0a5801080bb01bc17b805d0181017e9b38ef880bb01bc02f8f0706a23b6c2538f0509563c0c8fa88530f9e21448c08485086603441e38ef900ba10261a88edb003a00ac78083fd84424c521e3c3512f963b6a1aed1431de5078624481cf082e146c0f0800d2ed1078620b81e086a35efcbdd434f83363bd20f0c1cf0a3607820acc489081e48f202ccf031df20b7c02780d1090a02ccbc88f0f094e12b47828f0b00ee1c5402c96e10fbe228432091810f8e3c340ac90e91db501660e981dd1dee3bcc3ee80591db64834afa431f83a63bda17ccefd0442128c78284a91e1612ac78797ed003a09fc16d9189057b10cc15e42db83ba077cb0a42bd80ee0b8c24291f1004a442a145d30b1e1212a43bf969d1e190a1e94d8f0a8427007403785150a363bcc1a6815a84135fb43e4806283f35fb40f3d789098e3c3438e923683c73c3432c8f0e827b3bcc0ed928a8137026c78684b1027a072e99297a8827b3bf4250806f027a5e2c0608f0900a2014c02b8edb02ee3c0c20f890a827b1cbc25084db1dfa1814bc1409f90263b6a04ec8831df5026e78684a101d61cbc04d860309b5026e786809b00a2014c0bb828f1205026e037805e80b3007403785150a2e055c0b28f0880235fb477e80d11e0e01bc02c818511ea3c0c210809f013a3bcc00885211e16485c02a8ef90c8215a413340119de65fb477e80d11e0e01bc02c818511ea3c0c210809f0136027409e8f0b242e015477c8641002220241fe413d9de65fb477e80d11e0e01bc02c818511ea3c0c210809f039604f4bc980550c823be20e5c421109e214c88887cf286e000c03041859db65fb477e809f05ee0bcc1788f0f1df23bec31f880b030a3c0c2108568830b3b6cbf68efd05e63be417b8f0f0c7e0bc477d880b1022224c41a82f51dfe033477b818503960594bdc41cb803a01bc0ab85150a823c2c9e690af101e0d842be80d2830b3bccbf68efd05e63be417b8f0f0c7e0bd477f80d11e0e026c0e5851521ad052e0668ef701a23c1c037835d2f7104f603780c301a23c1cbf68efd0fae3c3c47a80c11e06126c03483cb1e09038e17980e31e0609ec31d806f078a1054015813d1e1e47941fe88530f9e018209ec63b00aa01bc32d8f0d027a017c783413d81a2122493a40e385e609e41a68ef3069209ec31d8055003a01bca68917d05263c3c78680e323ca5e0476d88f500463c1c01280d1086643748f487cd0f9e3bd445a88730efe1a4c2618f090c4e117409e8f0108ce128c2c88452827b14141f6413b827a04ec77d413d8fce124c36e843b027a3bf414496e926d60d34959979d1de504f617f97ed26a20bfc02a884900ee01bc31d86610caa197c781804f0796100c45083fd0a2a54bc77988fb039e3c2c77b90f525763c1a09dc4930d5a210409d863b0de104ee17f935081a7068c77a406988424c3a02fc0eb0fad013676d809f014e02a402f806f009a0bdc90b405f80aa4502026cef71dfa5f7477b8edb00be3be4242806f009a04dc3d480690bc651fc069944f1e0a123c781852f1e1205cc9668a5081a701bc24287a90bc6145404f801d263223c488887cb2f6501a676d8137090a01bc2fd84cf25923c240b9925f0cda19ac32d8f031f2a123c28d8a391e0a5cbc2a6405f813e029c054918a809b0c044778ef8803b01bc00e804d1de601a4781805f1dea041408380d3090a125c24a848f09123c3c7858f051e0e163c22d84530d6e1d8c3d190df289e3bdc267830105ee3be477e81e711de3b6a069c05f1dea013477981e301de) (ReplayFast.packedGroup 6 0x128c782807701a2102c31d806881a31454008801f1df20b7cbf683511db6012402c80071e06128c78280770fc220e444b800f1e0e12ac787871d22ee0b0c2548f0b017e01d477d93410dda3c24353852b0a6a5d1a03ac00f1e0e01640038f030022007c77c82df06a23b6cbf6804928364d4c31d889522064a0c7828f0f0d5a498202ec02b084e5e92007c059000e3c0c02b8011003e3be416f97ed00de127400780c105fa3bec02e80752835017600780071e06015c24e806f01820c0c02e400f800e3c0c24e926b001d027e0e78ef6801f003c7828f0f000e3c0c24e806f00ae027c02e931d1df61ab400f8ef90432016400882df003a202c4068815233a216441c82a50dd60d8438b84d908ba111c2be818101a5027e0078f0500ee01a40038f0300eb18ec871406980b2004400f8ef905be5fb488d405d9dfe127403781db03be07447798f0b1dee15048788601245d003e0038f03220618ec00f806f000e3c0c02b91a500220c1c787805d060a3bfc24e80591df20b7c1a88edb2fda007488091150a2a003c779853d0a6e15049ad8f091e161eac01181df004a01a4786843510e901a602e8eff000e3c0c880805900225fb400f8ef905be14540078ef30a823c2c0ef849d06a23b6c024917526c224cc44991f880bb001c781849d00b2015c1a88edb0022007c77c97ed00de4c7477d90d7220618ec02e880b2e323c048cb802b0f8e591c2158f090a6e13e477981dd1e1501660038f0300d2016478784932f55016603780071e06015c0348f0f09263c142428011003e3be416f97ed06a23b6c02c813d1dfe4c74186910080d301a47858011003e3be416f97ed06a23b6c02c813d1dfe001c781805721f901a6008801f1df20b7cbf683511db6016409e8eff000e3c0c02b806f091612642488f071e1e3c1418191a480b3001c781805706a23b6c008801f1df20074037805902aa055c29e85370a823c24785848b093212447838f0f1e0a026c8d2843505fa3bec90491970f8e591c01295c52b96438a02cc0071e06015c1a88edb0022007c77c97ed003a01bc0b1815b0a6e15047848f0b091612642488f071e1e3c1404d91a5086a018c17e87c724fe3bea003c01d00de001c053806900ea14540ab816302b5001e00f8ef900b23c1c04e83511db6004416f8267232e1f1c40a883910a6027cbf6814b01363c3c3db84151e02107c784801d00de016c003979708063bdc28a80cd1de6077478590f10e2e1bba066c16502ad027e00f8ef900b23c1c04e801105be0d4476d97ed11650276323809c80eb01a4029809f091e125478280751e15027e02c8f070022007c77c82df2fda09c41d7809d8c82026c787407580b23c1c24f83511db601bc8d28075082a086c37484d680eb01647838011003e3be416f83511db65fb4a578f0f01360bf43208efb101620548cb88530f8e0ffc003964680d3004400f8ef906a2027a02cc3f70022007c77c82df06a23b6cbf6806f2eda016420d84891e1e1edc31d86411e1a01a477d82fd0182014c779809d11fe01d204ec1db1dfe0774785872d24bd01d6024807480d3007c77c821900d101d645097f880d30d4476d841b0022007c77c82df2fda5eda030d1b502b1007e00f82ff1dfe0ed4008405d830a59dca0a401f80aa01bc00f8f07234a3c14030805d1e05018600f8f0700aa01bc90c405d803e3c1c02a806f00ba4854785405d803e3c1c00883511db60074037805d0842107c786809b1e123c3c03082db03a6077477b8ef302ca0552030c2e30796123c03b97ed06a23b6c024801d00de46e48da806911f6100c77997c3268901762478077003e3c1c02a80112fda0d4476d805d1e1a026c78782e300c21eec034c63b26a101861a88edb03be3bfc09d97f880bb0f2c00897ed06a23b6c03780c109423c3c9068068803f0154008830706a23b6c037801f1e1a10cc060806105f23c0c4108f0f044212b4253827f1e163c1416d97c50a420e0cafa800310a61f3c02e406186a23b6c786843300221c8425897ed060e007403780611e0619b425484a3080a3c3c3a08f0b1e0a2e4c139826d02b601d415e40618c760d4476d843300225fb44108f0f094e3c1490691f4803f00449ed8f0326a218ec32d8f0f06a2487476d40119dfa00447868061003e3be4330936680eb0774779401f813a3c1c77e806100ae007c1a88edb00de033477d880b101a465c8ce87c700ea030417b82f51e1e3bfc2468f5080eb086403a8efd00c202fc25184ab1e0a3c3c8c881f0819b01d404e8f071dfa018402b80111e1a0d4476d806f109a0764a3184a30e2e3c04782802b084e490203acefd002201d204ecefd00223c34147806f00223c34030849d24023be402b884d1df6086439e809b1e1e007c194832305ea0b0c77f880b101a20448ce889303e20a847828ef5220214548818f0f0ca6274498d91190afa42bc785406180223c34068873d00c23be414496e680c3004478680d10e7a018478183511db6033478281851e02105478180111e1a0184068873d019a3c140c28f01078a026c04e8f0e830b11cc26c40cd9e060044068809b1e1e3c3439e806106a23b6c1e58185019a3bdc0f2809d892e469c10c809c83cb0d4476d841f09b61814784418580ee0044068809b1e1e0bb478184971e1a1cf4030801f06a23b6c3db841f09b6)) (q (ReplayFast.packedGroup 6 0x41708eff05ba3bec1718f0f05be3be405480a5000e030c05983511db60074336840d0a2a5ecc85f87c6800300040028ef9014e002c779800701860d441734005800e00141a98f06800b0014781848b091a3c2c787866d051500160058ef3000e0d442448497092a3c1c9928f0f009a3c2a001c3fd01c63c02000c00b1de6003c04f800f004a1f1c424800b1de60774785800d000a3be4000800300220d240098f03000e4c940058ef3016202b41a88edb003a08841fe8f01084e05641e2967f0c760fec784827b0a2a436c1de8f0e8027001c0058ef303ba3c2c0ea8ef505164a941494011800e4c940fa800f004a1f3c43987cd116a20940058ef303ba00340028ef90002000c77e80c301620d4476d8ea522e21c34142863b1e1a1c8421986932f121dfc18884c30db20eec2d3938c801f00040058ef3000e030c1a88edb00921faa000c00b1de6001c06183511db602840009368800b003c77e800d00163bcc00380b106a23b6c0378011000a07540ee81cf1dea3c2c77b9325004a1f1c3e7919710e6004c781976d1e1e1ea41d592090145004e003800b1de6073c77b932503ba3c2c0ea8ef5001a02cc05683511db60074952801300b23c0406787210e3a078c07f4059808a008c10b910504d214fc02e4013800e002c77981cf1dee4c940ee8f0b06a23b6c2188012804b001c0058ef3039e3bdc99281dd1e16030c1a88edb00c643d42188f03002752847844005801e3bf40058ef3000e030c05983511db6012445091b922ea50943e3919f000a1454031826907f218ecbf0401180163bcc00380c306a23b6c050918a801f002c779800701860d4476d80e71dee073c8c5400380163bcc00380e71dee073c0758f07018602cc1a88edb009222848ba87c70006018c0a0841b0a2a5ef2006c00701860d4476d800b1de63bfc0ed800d0cf23be2006c00d004a088400380ad003a008a006c00b1de63bfc0ed83511db6012400380c322ea3bfc0058ef30002002400687c70fce4a82006c00701860d4402d8eda801702740079197000e00340758f070022030c05980b106a23b6c009877700b23be403a8319241201a477d833b00160bb41758f0f1dfe44dc1cd87630a3e14f4781400b80b23be400791970026482477d8007001a01a40088777013a039c77b80c306a23b6c024826100162284a4e81cd2265027600393d5001901d60098069002205348a889d880d3016477c800f232e482477d93370019017e2f685bc80b3004c003800d01ce5f1a009c01300b23be2009c06f003a0554003800d01ce00441a88013001e2124003800d01ce3bdc0758f070022145406183511db6007420d8489266657d42008f0f1e0a18ec3208f0d2e3e3bec172945b03a60a1a02cd16f0019004e0bd85371e05003e3e38007001a03ac783801101860d4476d92531e1214dc20e400d8022003478185371e120d4476d80130862003c78340138022003478185411e1614dc78483511db63bf400380c3041221bc0078f07091617a40f3400f9dfa001c0749782801b3bf40078ef905be004428a80590f8e21248cb800d00be0274134801307fd017e008851500b21f1c424800d1dfa003c77c82df232e3c1c24483fb00260982006c0590f8e3bf40078ef905be004428a83511db6106c20f8f071e120274299800d1e1501661a88edb000e030c031841b0395003e77e800f00de0074be18154801f3bf40088007018602c405683511db600740a680591e0614dc29e85450a823c241158f0b04fe4c843308f0f00463c3424c80250e36017c00740598022053400380c301620d4476d80590f8e088413c8285249e018a02cc8490022053477e851506a23b6c02c8f0b092a01a417182dd1e1e42cc77d4069800e02c4be7800d892a212400380c306a23b6c02484010806106c0069325063e228202cc0110a2a001c0588351003a14ec2a1929b04564c9487a827f091218ec2004011803a01bc0ad80591dfa0044be18ef88023016477e80111e060074037815b02ae058c00380c301660d4476d804904be0b7c0348647013a3c3c78380ed0836082c102806304121f1c8cb81ff04c2178c00587a90ee246e477f949d03ae0d3a034c0591dfa0b7c1a88edb00223c0c00e806f02b6055c0b1800701864ac43db82671166052c780841b232e028478693250f8e514477b405980223c0c00e806f02b6055c0b1800701860d4476d80eb1e0e106c00f8eff069a3be403187c7232e07fc9578007016602c43238f0f0f520f3200fd11f000d004600380b3080d003e992817a800f0d4476d801d00de00440038f03001e3c1c034801f095212ac7858f0f03a6077477b8ef300b2033478484310bd25df202cc069000e3c0c00f84a91e16077402c8ef280bb18ec206401f803e001cbde401f801e3c1c0038f0300ae0d4476d8011003e3be4bf6806f00ea3bfc98e8efb01a218ec40591970f8e017429b899a80bb0d4476d801f1df2003c783806f000e3c0c02b80751dfe4c7477d80d10c76202c8cb87c700ba3c040348ef303ba3c2c29c852f0182011405b40d1800e177c7814059801e3c1c02c80071e0600441a88edb0a6e15047848f0b086217a4104886f03f101d603480071e06076c0ef835c80d301d477d800f1e0e001c7818057002201bc03485df263a03042038eff05fa595a034c0071e06) (ReplayFast.packedGroup 6 0x4ecc46f88770b4a532c27d84e5191a239c44f88e510ae12f421c85f9005207ec08644d7ac42458c669849d195e158c9d988e50f86323425e90b517c21694473889f0bf207ec56288df0ece45a428a887707aa327c982810b270216fa254d62122c6334c24e8caf0ac616943a1874d2ba652fc9b987810216239c44f851d22c6334c0fa81fb27fa2b1224ec49d0e2e458c3d9449d8e2e589c8b18cd3095232f42748a11093a15b48a48ac529ce07ec26b8c9f0da612e429a95d30bea16c4ab68c688a6b173ca3e906d25d5135e274871722c6334c2858075191a51cc2b384bd09ae1d0c98f45318b4e5d5a254d16319a615743b4878111ca239c3e1889f0a6e2b142548c9f0b4e1b4c25c85310bf21caca5f83bf25b912a68b18cd32a92458c669855d0ed21e0446f88e7113e14dc56284a90f1e23943e188a5216a2f845ab824319b614d431844a98f02239c44f88e50f86458c66984a9216a17e45f081f5260a047c5084537a2c6334c2ae85a903f6147229ac76922c6334c2ae878111ca1f0c85a8be111be221c28a83cf246a10ec8588cc909d650e2298c76922c6334c2ae878111ce227c2d384b9225a17c466485b1293d147e30786170f691476aa485f889f31d9c26cc6810db24b72223c4472251135e1e783e519b61a3c269d2dd0f021d2c9da44a9a2c65524669449f90a6056224ed16319a616942d48caf22922b120efc6d303bd12662d28e08892751cc4604491823e05ea243c571228d12163b895e106760e6cab244738c321a5c1398775042e57b2233c5ab27d911961c687bc88bf1a0c30786d7220e5c3a224c40b2125111eabe8628888b183c341864a8147028c846444397c20e1c1c78c79011e2b12210c4eb2a66494220ec3ed07e600fc23f441b89421cda20ad6cb02424532204c44f0d8a1b0c3ae879d0b250ffe37f92b287fb187c31082c087f7113ca2e84f30262010c01d939c879b1b1435f82fd0e250f1e1e3855f14990f1e51b855914710ef627593850ad61704b4a929d2e4e03e499394150a92182c8c692a728520cecae59102875f064c891426386b20d6c17f826287070bfc13f4361887e222c357435d866659921a9c3910f550d462e79578869f053409d95c52d350d362e793a886572a848ae95d6864b173c277888e86434534090921e863f15742984311879e5d32186cdf10aba376a182d2910d890be628083dd2b090bb6ad68dcd07ae3842175c7b124bd0b9e275844f28ba1442172c6cb28190b7e3c194c8803b186c00f939d044600f416a801c84fb196c13e42db87160e1454f42d19e2a3efa00dc01b004204c215ec127022a5162152c7872d4d0a8622f846523650a2e020942c80d30a6c03442898f7a1d2c314428781fa008a140c5c70c1612742a742718abe0fe4ad3916084db0494286826989da1732133c3332b95098607c819c845313cc869421b8ee609cc8b3814d0ec21d7c09d962a842f09cc12496d6842717cc44c85828413501465b400b80161a4434786891d3507fe02c868f2b2107e636896b883e3158c96e41e78c46007a0f2c37727a5078e010801904ad01b601b806c83bf12e439141d98d9630e20e9c4e9188d072eb8d967721ca4fba0d5c1490676551a0b1c6f924d9056e1ee944682970f9c28841418666269c1258151004504f6274896d0246044cae2955881a304f40688d410ece39f43b48e67176209cc66180d3026504f63d780d081bf1d1c3a185ad22b103460688e83199a26c43b48e6b1a921d9c74480df14d205342b780d304e609d4074813b808200dc0bb40e980460444a4a40df8ece3a246a4861918822ee2069c3330e4d03460688ccd0ece3a246a487691cd626c43b28bb9066609cc1ad81510b99034636e876901be03a406986fb01a21ebc7338e7f1a8204f4364813b061630f45d8823f198504ee6a0839b1b260e141c887490e861c9446788d51052230441f836d078606ac661813b162904f66618333125e04ca09dd15d026503fe36994c081a71d9c06940e981d21eb406840e98d22038e3d78ddc81bf1d9c37f80d38f5e39f2068c7af1d01033e0f68b3c819b0cecb5440b78eb21d841ac40a787f2193a051d44d084e3b9a050c61f0c361a7204fc05507f9027607590ee81371eb405c407589d25cd2037c56d12d901a6364951c80c71b7c343872280b7156402d405d879e18c202dc4e107ba16ac27d40598d1e18c2026c38b2b8501260f985e280570abc36240258046188c15b801f889e1b1200ec0930162037c89782ba802702b498a9164802302341f38480801f1d7c3ab8356801b11d4350400ba4b651a2003c70b0e26129c3624005811a5a92001c47726c900060078ef900163bcc1a88edb001a000400380c3003a000c77e80ed05c60b7417080051e1e3bec77f8f03013608a4210806300221f1c8fb8ef48007003c77c8007015a0d4476d801d003e3bfc11082810005004699f95ab0655003e0068001003a0bac1728eff1df6003c77a81c9267d003e0058ef300020b9477d8007015a481478382df1dfa0d4476d80c3233247a4888802b0f963c04031946308663c32006c001000e039c77e82e11dfe0b7477d82e31e1e0b7c77c80a9014a002c77983511db60014781800d0f8e42fc28a82130a423c241de8f0a801b001c99283511db6039c77e80051e06106c0618062800b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd407280b3015e5ec40368051069605343ec8763102b1f2c85c860b1b81116e87582ef05d20b8c7d397152055100e05480a50a3604fc3f88853080610041e584172b8a1f6422d909705d240fa409c81320b20ba4817481385ba0b8c81e481181ea118a39ec73d027d16ee0ee85212fce16ea407c1cf03b63fda03bc07100ee3c82406c0732355202e2c596be901341e42348f4e900f40242348f308fb71afc3ed40f5a1861f6413040d5891a012c03981d501ea1c348cd80d51fd91fe626388710ddf1234171871d0ddd1fde848948321011fd6a0881428fdf1da469f47eda17214423f5c3c50fcd1fa679f8fef256e3e0a3dbc7b71fe11f9e0278497236d1f8e16681748fbf1dd43eec33306b11f2e3e585dc863f1da418f47dba9ba0b623ecc7630faf13cc01147cf806e096430c96ea85a33c541688f1908d23f2a3e6d2b71efd1f2e3d785e48e431c8485b47c98ab2158c5d547c784422e3c3ddc41504b11ede0f09058898f123438e84c68e7b125cbf1473baee6146cbf1473781fa51e2321c61b0c860f32398c5a10c261b7c59c472f8f0a16847244729ab7652f41578ab12bb6534a392c38d156d03b6033820b01d91c7e57d81fb1bdd188e31182ad0d811c6e15782d884bb432c12e83568e2b0664279810886eb07ac1ba97628e231a043b3974a8c8f191c87c427980d602c413c42cd80a200d4166454b89de152a386c48d2a1d0e9e1d3961325e51c2e3b1834701fa4c52384c333229a1d8c28383f28df30114110825900aa5ba48a6931502320fca37acb690ac62d8a375c75b0ebe19ca374c47f289211ea357c0912b291aae36988ec8d071a0c307970e8d270cfc910468d8aa605d233cc7850f0e31ca33ac6d1054917de34685f68ce312e4395466f8b463772037c5c700dd19b62d888da8cd7158c3aa466988760ffa0fec68f0dae07f2331c5df1365197e25e950682a7172c0a9465d9ec63d841dc8f5e8ca70c0c1d5465185521b0a327c75f0eba054408440b78eee02da17fc92f0e4e0bfc324c7af0755191e9af94108c871c0c95940b78a9a02dc17f83a88ac357142b046418466090401145618eee45fcb6a4471ae1a226c1ea84b50ac24b542fc81af08e118fe2d28abe8c7b1b446504633999e07ec56046038d9200a22f9d29d0b8217ca300c4ef0b9e51ec3b792a70a9517fe6ac86cb1ac517ee2fd8a770d9629fa2fdc6d10d9229d22f9c4ef25f24a9c2a445e9a74e14cc95392f88bc705f448745d1ab362c9a0d0c1050341148e3b484e70b661e0451085228b8f044c09180228b7f1b54a5844678dae119a2ddc4952f25078606a81e08b731694a13459b88325d82164c6cf059111de01084768afb1d748e842038c4e080a2aac627117d106e075841a85ab0b542aa4569806e4fc22a7c15f2239151630f97308a87089cb7745418ada5cb229fc4e92e4d07a60f491788a771d9c6a3453980a24b7a29bc38b26ad14d63c294ac8a3b0cfcb0c44e58d96433a26bc6cb127912762d2896689271b2cadf41b3871606ca23bc0190ba111ce00c921a88db169c23644478bce4922221c33d24e110e688090d708fd033e2c780ce883f01048ad43bf807e11dc1f84185893606121d4c759290d028e051944d083e105c2088ede8147028c1d4842b08463b921d4d07308623b72051c0a320e90c2630786810ab2111a150c78724710a662d383dd0ac65d120fbc56303ed085e092806e83fb1ef496e88a70e8a4e920fbc4e311e60c5444682a10b0500a60148ce8837f169474681f0805300a43d68ce6821b17c41d48582805307f40df802905320432014d16319a607dc10b95490051085e10b83be837f458c66984b3005210e450840298952458c669849d195e158c2d2871728e606fc01483bb07824c7a0fec4a922c6334c24e8caf0ac6169438b84bf061e07f42fc889b042e124c01484428533458c669871706120a64a3980292a9206fa014c71728e600a467084a92c42458c669849d195e158c2d28b57142231a413984730f021da465e96a118f20e14a718c8c88e71c5ca398cdb2c42458c669849d195e158c46f88e508ce1f0c64f872b096211ca14cd16319a6085c1df81fb158a54b4254962122c6334c24e8caf0ac616945f08443011e1b5496e879518f21d24418839305320daa10bc02919c258848b18cd3093a32bc2b18955113a23843c08c690ed22d5c65e821714210efe8b18cd3093a32bc2b183be821b255c4a987df112a0432239c71728e6336c254962122c6334c24e8caf0ac616942498eb52b12539a0dfc4a92c42458c669849d195e16945f08443037d043650880292c42458c669849d195e32340868cdb087300a4670895518d211cc5ab410d8de217da014d16319a610e40fa810d03ee135c0fe802889af458c669849d195e158cb1093b311ca1f0c18486e72a921ca2086d16319a6127465785a50ac658842548439021a327c0fd8ac52766239c44f88e50f8622c43b384b30dca42d42f88be1092a0244325874f2a0510e6b10916319a6127465785632766239c44f83bf8b4a1472014c95312ae02ac44991b90fc658848b18cd3093a32bc2b193b311ce227c47287c30b4a00a464684bd07aa42d42fc8c9f17c207ec56284d7012232f42709502821b4ecc47287c30ece1b4c25c8d47077e1caa014d62122c6334c24e8caf0ac6) (q (ReplayFast.packedGroup 6 0x5ec48f790551e9a4234805816d1f1a4adc16182c7015240da0d7c283006e01ac05897a700a201b411082790f8e47bcbd890eb01ca1dd432a82e1035e127c79e83c11e51127e141803700d602c4bd3805100da088413c87c72f6243ac06180e50eea195405282e1019606bc2018071098a3dbc80d80f1092e466c0ea81dd101e3f6480b81e58692118c0f287d90286127a262c071050600dc03580e5018643ac0e783c120ba3e0424b9770880705b4171d05b07824052170c2210c6e1c2412c41af8196029401b828300d602c4bd3806d044209e431d80c321d65ec48f781af05c60b840ac884f10a2444444a840302da0f0479544038c76000447b86ef1e610b861718221050647bc01b827900da5ec4875806b018602c4bd3863b014a032c0d784891e8e3d2c79282e102da1c74994893108050b8e110828323de00dc13c806d2f6243ac03580c301625e9c31d80a5019606bc24480510f8e19543ba807105ba0b8c0b684031ed603c48cd81d503b607747ea8ff3200a0d2423181e50a521f6424fd3d32bb6431a201c4890096073c3f0919b107203c43778f8a85c7122402590872006073cbc642e1819604dc0528283006e01ac05897a700a201b411082790f8e19543ba80c32f620964a4a833322ba1f7c0b6881120063f740e7880c85bb0564262884b0c4e1f4c90f82c3252906be01b81af02da41847f78f3f20a2073c038840f0fd506bea4a8627035e00047918f39093e23da0d7c48900e213147f58f7d039e5dc2065c051006e0a0c03580b12f4e01b411082790f8e18ec07290eb2f6247bc17082dd05c63e647898fb11f6605b4a4a8f5d0c6e06bc7d680cb257a0562171c051006e0a0c03580b12f4e01b411082790f8e0b8416e863b01ca47bc171816d292a189c31b84031fa23c747e284c588d200bc20783c502b2210c1f14403806e0a0c03582dd01ca5ec420183c11f3d100e1708497050600dc03580b12f4e0144036822104f21f1c171816d292a18dc99482dd2f621c7420187df191e103c7cd83b71f71100e0288037050601ac05897a700da088413c87c702da525431b9329014a0b8416e804f0caa1dd407280c3016647bc1a484630fb2050c26f90b90ae6179c241845305a236f47088e1b1326131470b8769081e510c2db852485c70b7414197b107823e82170d0eb050601b41708faf02ce415a170c2832f620b741e08f9c85bb0a0c03690eb2f625c540b38990814b0a0c01b806b01625e9c028806d044209e43e3865521d65ec48f780a5102602a4161840305c60b74b8a816720d60b8482b42e388b60b8c7a7909520264adc0b68f8e88b7415c7f68f3b02da1f32201c283006e01ac05897a700a201b411082790f8e19543ba80e5016602bcbd895c5018d0b767e482e31f5d031e2a980c68353088401b828304f201ac05897a70eea5ec403697150fc504e62a980b3015e0cec063c7d90ec6050c40a40a5850600dc03580b12f4e0144036822104f21f1c32a80a50ad204e40548c530806031a054c051006e0884141827900d602c4bd3877523ba0ccc3ec806d22ba02bc86580a90ec642ec1be40c7a1d60a0c036845b1042059c063413980a200dc110828300d602c4bd3806d04f21f1c32a8775014a477419987d922ba15a431b80e5015e43acbd891ef026e1f7c23190bb0152314c201813905d20b8c7ed8f3320623f9481681a923da032a09cc0c702da4532063d06105ba410a054c283006e01ac110827901625e9c3ba82cd2d1d029605480a500a200dc141806b01625e9c036822104f21f1c31d80e521d65ec48f782c3018e1be439d873d0f760f04810816d292a3dcc31b80f1201204e424fc49f0fe11eee84d901b1eae05b495b8f928e7b02a4052851b027e1fc4429840127c6105c84086370f751cee82e8ff1104a105c39d46f9818e014401b828300d602c4bd3806d044209e43e38833014a18ec07290eb05c61f6c28d873d082e104482786370df11f6e17180c700a200dc141806b01625e9c036822104f21f1c16186550eea43acbd891ef107e1f6c16687e88fb70a0c01b806b0442014405897a700da09e43e386550eea0d243ec80e5016643ac8f7816d292a0d1c31b848308a61f6c1cd8b5a907f0b8c1778f371fd2412495b816d1ef5031e141806d05860294875883f05de0b8c42080c72e2a059c82440c7850600dc03580b12f4e0144036822104f21f1c32a877521d65ec48f78fb31f563e64789816d08c63d740a190b9005a06bc2b985e7018d210641f8051006e0a0c03580b12f4e01b411082790f8e0b0c32a87752f62154c3f182e305de0294141806d006e01ac07290eb2f6247bcb8a815f1e6e411c7f48f7b0bde00b40d780c6907f0a0c87597b1107e3edc7f89715076e412a41fc28300da5ec4170883f10825c541e08ffc90830a0c01b806b01625e9c028806d044209e43e386550eea5ec43f1483f82ce0f047d2483385860a0c01b806b01625e9c03690eb2f6247bc4e884031066116c410816720420f04830483390660ba41718fe51e6640cc95b816d1ee920ce41282dd20863cd47f3816d256e3de2412d0611e863fc40b692b71f0d2086875845b1041100e141803700d602c4bd38655044209e43ba863b01ca02cc87580510806116c40b88219f520b747db48178aa60a0c01b806b01625e9c32a822104f2) (ReplayFast.packedGroup 6 0x14497d82112b2605e2132c6cb2b81094ea05875d111d07962ac912883c3183c33f862883b71d843eb82b707010756021950083a30abc491837f0ebe0cec0f991bf25c1073e3b183792e0907363b48964835f174ca2f41ad81e23bb48e7908e83531d7c3ad87610cee2414b8441a7850a5cda0acc6bf0d8a0bf4b824139ae3610ec85840f587ae07fa078d41f0b363ba206ac4cb09a20302065d36b2939031e1f29430815303ec283841e814b0cfc4974081a7564bbc582406d8f5a2d6a035d64519ad012e614946d178500be251972f22010006028803704420a0c0358279016202ccbd380010cce050c2034001844200dc141827900da014420a8000805b104cbaf4009a10a424c207909880030a0c5a38051006e0884141827900d602c4bd380010cca43ac072865b0f9e58743ba825323de002419d871b0fb20fbcaa9847e8013088414191ef21d600dc03580e501625e9c000825304b2196c3e796ab00a209e403687750cca0024161804b2f6200bc01680811eaa3f3c95b901881031a4485b402d806e096412982c300da01ac06180af016243acbd891ef014a02a47d190111e5e03c401680c701021f548d09437278e408c91f8ffa818f1174bae40a5806e094c161825900da43acbd891ef014a02a620c872108b63eba052c0a5256e0f047a040a587823ed2017c28323de43ac01b806b01625e9c000865b00da012cbd880a502fa031c017816d01523dc41e08f84805f014401b8221050609e4036802f00d5031e01b806b01ca43acbd8806d08063dbc1e08f808153070420c81a7150d02961108283006e01ac07280b12f4e000432d87cf04f21dd4332804b014a014498a8763059a041c05440a5a3de43ac01b8253014a5d04b8982d8814b00dc035960b00da02bc87597b123de0292054cf651ed210647b340a5932205b432e81c92ec501fe6e080718f5e2d6a025c051006e0884141827900d6154c036802f81625e9c3ba80010cca5ec43f18009869605343ec97c08003088401b828304f201ac05897a70eea18ec03680e5018602cc05790eb2f6247bc02887c70caa029417080010aa6205c3fa80090096105c017807101523eb403f8f9a8153105c0ac82dd236a3c4c788886f0bde131a038cf1d05ba3f12017c489082e078428d85bb080246d4437802f098201c4403402f8aa6179c0178f2d05ba420a038c4c709823fac2348f2280971dd431d80c300963e7c8008f292036146c1e2841100e2125c2dd87e723fa405c4078fd908c604e49e9404b8aa61fd43ba863b018602cc05780a9009604e4063851b2ee61fc442980cb092e06b48d140cba10210443fb40c78c763f4478d8fc100e210443f581d1039a3eec1328f968097154c305804b0a2e12546e889a30822468c7e040a98bce17ac017804b9f9a427c7a9851b092e01c48d1402f8aa617749788dc080130a0c01b806b01ca0024bd8900b21d6415402880b12f4e01b411082790f8e00042a9865503520ee4834400980a200dc141806b01625e9c036822104f21f1c000881723de43ac3ba865505c2029407280c32f6200bc78b8f271e9e3cec7a2804b039e17bcb788423098e21bc43591a1114200248c1402f80a200dc141806b01625e9c036822104f21f1c000881721d61dd432a82e1014a5ec40178fbd084611a47ce8fc9015201c42f780c70e3a1c344c687b11301031e7d7904d02be11a49348f7e815300bc01b8283044209e403690eb00d602c4bd3877500a21f1c32a82e10152525499480c703a2032c38e8faf2e2a4112063c001050600dc03580b12f4e0144036822104f21f1c32a877501ca02cc05797b11f3a0d2c06340cb805e000401b828323de088413c806d00d602c4bd3877500a21f1c32a82e101ca07440658fbd2e2a418a065c42308d2120c6de40a9800200dc141822104f201b4875806b01625e9c3ba80510f8e1954170863b01865ec40af8fbd1f3a3ebc211807f8bde1fe2017c0710002154c01b8283044209e403690eb00d602c4bd3877500a21f1c32a82e1014a030cbd8804b026e02a48098fed1ffe123438e842308d200bc26191f301aa21b40ed8fd70fa63fd403f834908c6069407a81748153000414190eb014a5ec405483c10f6d02a614191ef006e01ac061822104f201b405290eb01625e9c3ba80510f8e195417084c5000217bc0e78137009601c4246919b114203bc402886b24ae06940548f891efe108c26340a98002154c01b8283044209e4036806b01625e9c3ba80510f8e195417080a92d5a51e2054c28300da00042a9803700d602c4bd38051044209e43e3865503521f7a000c28300da43acbd881af000205b482b83c12019000624f81af019600dc14191ef044209e403690eb00d602c4bd3877500a21f1c32a82e1014a039406197b1292a4ca40548f271e9e3cec00081cf2de21c740788931233502a624f81af01960294141803700d602c4bd3805100da088413c87c70caa1dd406197b100e202a47b6901301e212348cd81d503b607747eb8ff503ca403a054c49f035e032c0258037050647bc110827900da43ac03580b12f4e1dd402887c70caa0b8405280c3039e13147c78f891efe1234234802f0f820b0c16380a91eed13160e7807101e21f448cd848d1011127e0d780cb050600dc03580b12f4e0144036822104f21f1c32a80e521d6))) (q (ReplayFast.packedGroup 6 0x2404629859b0b9e162c880876306765d3a027c5290f3a005c24683c90806018429487a11d86173c9408ecb009e17542e987871202314c76b858f056a0bbc24b8eb7018201cc0eb80c3015620d41ca452980c2186c201852928161532294c017080601841e495150a52186c3cb854d111e007c1f48761056e1f622a6c40300c20f24a8a852908c648b4296c0450a3514a693d86a3098b08dc260c2490a3512363d780610c36118c20183c90ae6173c192852913120924351406188c61ebc201848d0b9e3704030448d8f5e118c201848d0aa63704277876f28fa15a48818592891b166c3d684c1091a1ebc231854d0a5a04842bd448d8f5e118c201848d0aa629446e084ef0ede173ca3d835128fa164c25185df0dfe15fc98487aa891b100c26285cf00c31eb423187af0ae6100c3c1852d0c76187c37f940b1dae0fb426a8ec71d9e12342078ec305de4acc3789101118a018476544c5898a1eb42a6c7af08c6100c2a6859b8eda15a637f840f0f551536005869d0a5a3b642b9857b0ede0c949d393a909aa05947688ebf0bda318a260c3c9080654543d78463098214a42b9852d0afe0adc28d452d80161a7476a4529aa2a13bc263851b06824e4a260d515098e130428dc0170045127e19a81932e660a2c491931288c7100ca998463093d13168a883c888c7005c262840309d6118c96683c90a36186cb0993930a4b1ebc2bc451b8792100c27584630a4a1442262c40309d6118c28883c9093e131428d8525802e0fc449d81990049146ea99840289971e243a595390d024ed2262c0170792100c231914509d6127c30d851107d6584c3b18771081e2d0c11b9748893f118c1e484898f06454401444638f5e005c262849f080613ac1e485790a16010cb0984630326527c2448eba88c7127c26285792c2e083c75e84631391131e00b9290898b127c20183c90082130a0e7c2b5039d130e00b947b032e173ca8a876f08f213ac097833515764e9c011923b26b6576a260c2b712b1127e0928495002e048c1e485c72c260adc207837a892b1e0c0144489802e587c1c087a726b511a6088841288c707ec51e445b8dfe46b2209c0170b99103e1e4839b002e0f2462c8335068e28645af81110b99100e3c283c9190a28ec681833525f61212200cdc10ae63b4c7658eb30a4234021e4c787145e1e1c63783c91ad60f6e092914d19d90f263c38d7b18de1e2c3c687af0f5a35c46bc856316ea091cb648d728773042c0f2437f8556024400b96a500460ddcb57434ba6460722183ca3d0b8a2912170c78521a10b761bb819e859f005c09395f8859b03dc0ab4299a9b2055a13cc61322ad087e2b385a92d9107963a1874d26e50736270915882d71a8c31c40df914e1ffa05ac12b0a2102b636f85be80af1e148d740558dae0a62029c5ad03c9014636b860f12d1011e19a852c802f011c02b855300aa24244af8927048e25ac02881cd002e087c4ae8963066a454497d823f0216245c49a838d0db2037c0ff405180aa011c4af8927048e25ac1e783d9043e258a00bc3850f0e01544af804700ae154c4848927048e25ac34781cd043e258c0b589170b5a07f44b0801702164b5436c823f1269005e05a80ad00a6014400b8171047e08440498605090505ae0298051023a08fc0b88935040e1b640df816a843f01544848057008e02d4056805300a215c42b6812504f205c43b094390421073602a804700ae154c484895f124e091c4b5801707e608fc2b68935039a1b640ff4055808e4fe43b880572182454408593f90ee2014c02a956107525004b298553122245748a2898f1376458446f88a510ee087c4958913059a24a210fc689047e091c10f89a5132e247c166c5ad2ea9087e307899d0c5a1b641ec893680af011c10f93f90ee24304488915100a601440bc915d228a5584029805507525004b298057059a0b3c2b2855f13290b3e4bf855912f50b369fc877100a601541d494012ca626ac4c781f502164fe43b8876500a601541aa83912ac20ccc4cf838d00aa014427085ad2eaa57fc43e883d11ce0f0c8b08781060e5d4c496405780ae005c48989191236248448e82470aca0fe41f9891f07b241d210fc05300a224240bc821f008e014c0288177040e049416693270b9225c2166c047039a257c4b2891712c6249c123855f071a16b411f896b126a1b649bb421f808e014c028821f2806242210fc05500a60ea4a0093f90666594c3b882791221011e02b805500a6250c49f83a9008e087c16796310a99087e0288053120e05e40bb82cd040e53844ad89470abe1da44838207122a07d4085805300aa0ea49fd8771253225041ad96db065a2524170915f0cfa53543ff4047927e256c2a9894300ae0154029805106aa0ea4a008907008e05ac1678541272e57344a285b10f5256dc4a49569129e45844a588df03ea21dc16e8170808f241c9fd8941070a1e1c47e805500a61dc41ad832d06aa0e441d48553008e0b342b88947128a1da427082e10cfa1e0446f882910ee23641b6836b043e0d2c0be96db12910d2e270859f09f65d541e483db02fe060c3f242e1924a2504029805506aa0e44a00805700a25ad414a894f28764cdc344916120763f1c81388df23fe268216ec10b0ea90b3602980550752015cb5089b50b924302141c60f1c8909e605a80ad00a6) (q (ReplayFast.packedGroup 6 0x1c2cb80c500931ec402440df809e1e0c70180070f0a379c012844f2e3637fc6fc83c901b60f3c06f804f1602132a06fc3c9009e1e146f387831c06001c01280db079e113cb8d8dff1b9e37e43c5878925960c246ed40db802e24ec0cb844f225e134406a8163056a1b0a041c01712760664447844f06ee0c1436190fd005f1344041847e804b013c6e78df90f06380c00387851bce1e2c3c48dbf07da0f74012802f0ec213bc6ed80c50b225c6c1848dfe818b0df41e44047855e4974015402f809e373c6df83dd0f06380c1e4802f008e2bf4a1f8c1900f654d475540478792013c3c280471bcd00be02783c90f06380c3c28de7105a165457e8197005e37c40fd8eb90422036c0738eab0e3601ec60c402f8f62001a012c04f1bf20fb401283c90f0a013c6f387831c06001c06f84ef0eba00bc2c5971b0d7e1bdc1758048805f013c6e78dbf07ba03140178afc81bf1d742c883770d8900be764804f0f0a379c2778ddb0ec236fc3c18e0307921e2c3a687890b2e248c21d802f18323b1403d8517183611ba062c04f07921e0c70187851bce073c6484025800e1ec40278dcf1bf236fc1ee80070f06380c1e48b010452132c2b98dff0c3e59dc3b99064800f005c02783c90f0a379c3c18e03000e031427580250076037c0a3858f2c3d051e00b84eb007646f42cc82b70332008a06fc04f018a1e146f384eb004a1e0c701803b000e0f24a8a851b06820adc1bd403b87d6563a012c785009e379c06284eb0f06380c1e48df90076113c49d896f02fa066457e802500f2037a012c017004a0f9c9ce403b809e38146df81471be2135425c81db05f2013c6df87851bce031427580070f06380c1e4943f15fa306403d8eaf01324a2401d851085f3013c3c28de7000e0f24023c0471921076e0a3804f1b7e38146f88df90f0a379c06283c90e86527c18e8afd0aa61a2c3c088e7113e06d60fd853081bf013c702868b0f0a379c06284eb0f161e243a5878d03b6154c966850b02160f3c0da80df0c51051e3c2804f1bce031418e85711489031600b80070f06013c70187851bce0f241bc861b028e113c36280c5056e00741f487d70046066449d414785f213540278e0506f2013c6f88dbf09721e0c701861b1b9e1e146f383c90f161d343a18b011d9e15cc2bd89890cfa4dcc08584010686051c38a4379809e381417c83791bf10316062938286f3013c58081da85f3013c3c28de705f2001c1e483790ec216341be4379809e1e146f382f908060f242e1800706f2163c20ed48519210de602787831c06186c3c28de7079246f41e6859906f238e46874403809e1e146f382f90b82376c6e78e051bf21e2c3c685592d910be60278e0508060be2207d68301ba0c9a201c04f07921e146f395150803005c02790d319210be600b8785009e379c3c18e03079237e417c844f111e165c3ae81970d8a0ad4267841d225d0be60278dcf009e36fc1e4878b0e9a1d2c345815b115621f417c810b22a232421e5c30706ee24ea1cac4ad22f50c1e227801f0d86187c92f4061911e5ccc3ae80608453013c6fc8dcf1b7e0fb41ee8ec6800f013c3c28de7000e154c1148b01259a0e5452242298452001c02787851bce179c2e08ddb0ab20c1c6e7804f0f0a379c9c78395824a3242114c017000e154c3c1804f1c061e146f383c9045254546e784eb293e517c97592cd0a16223c0cb837506ee114418e804318a6492cae591be84531e140278de7000e154c2ac8ddb148a13bcab68d0e800f013c3d9804f1922005c1e4804f0f0a379c00381f30bce38143c18e0303b637e4183822918a60adc15a8415075908a600b83352452497c1148e38800f013c648804f1c0a001c1e4804f0f0a379c3c18e0303b637e46298377042a1652003c01707921e140278de72a2a1e0c7018303072a373c275945f25d654cc0cb837708a21adc28d80c1000e110c98843958792013c3c28de70f06380c0e783351c0a13dc0ed8df90c36018410a85930ec611444c486572495085600b822883b71e2c3c696c8839f005c0c9849f105a049c0ed40ab82164542030c44f003e5c0c2cb404f88c61e0c02780610f5e1cd2030c7ad0f06013c231840300c202ac3b68215039e17142e98573072a0f2c1fb956717210e5623182150806073c2e28573009e174c055863b07921ea41e583951d9a163ca4284948797101c76543958f061e141e596ff091e23aa10ac403009e01840558619079213bc9c983350929073e201804f0f06118c03083c91bae103c3d78ded0ae63b4c0e791011d9614847598489278a125475e804703f62be20e7c0170f06164c11480288157013c3c18e0108c6372c20183c90f1637ecab9868511ce079444f810b015616c42e28ded11b6501c57c81f527f902ae3c1804f080601841e480ab09de1dbc0148335049a103c10a40ab8f06013c2318dcb0f1638046fd868503ca1d34ab988df10ee13ec01888e50f8622c420180610c4e262c1e48dd7081e1ebc6f685731daa3b4c76185b501561b74ac187ab0eb21d6ca9b8593221e4c3420040ab8e861e243a587230c9619340ef84bf078a21149a140618f061e2c3a187890f1a37d4a93936e809f013c2a980610c36118c20183c90f5e3704277876f0b9e51f42cd9103237a5d4401581ce809f1eb4030861b08060f24027876d0dfe) (ReplayFast.packedGroup 6 0x33f401281a70d4a013c0118cfe809f1bfc30f876d04e619ec87286be804700bc0118025034e19f400385ab00f60314027838511ae22a40ad87450141013e2d5817d000e013a062c023004a00bc2d5807b0dfe187c0be8d6f039e580489f407b82fa001c6ef8d73009f0e14024c6ff0c3e23b444296012589009600580c5005e00940a38023004a00bc34e800b03d205f41f6804907ba3f0c02783dd1bca37f40eb8f1e809f07a41ee85ab02fa001c03d93d3020e42240d193232df21ebc803907f0bda013a0ebc8ab10fa228c44285ab09c64b14a2185850a0210f428c81dd2ce61fc444b85bd2682179c26a907e80f7001c03d8de109c60e149b890d50aa615642d8938b1ba901ee00380ee809316ac03d402580160092011c02300921bfc0d386a507fe1d743ac845321ca202c05f80bd2ad21eac13983a4839f1ebcb1241a7ae82061e87283fe8093002c062800b005e009402481479b8637346e38dc9070a168400381ce809316ac011800b005e009426f807b07ba0e140038049171237f2024c00701de4dc42b181d6804b35cc6b58d750ece01543d78d708047008c87280251b6635a46de8daf1b6e1a2c36880490ece36e467e861f0dfe55a4ba082730d4901262cf804881cf001c114402580464394012861f0dfe5d04352876d034d009601190e5001600946ef8dc31bc21d9c050c05501c5009601780070b42039c012869d001600bc1f6800709c602846bc8dfd1bee0bb43b3860f1fbe40d41b49184814300942d0869d001600bc21d83ed000e051c1ee8fdf206a061c1b290a30142075e3d78dea830f0f742d08d75056a0c240f08d6d11561dbcaaa8546828f168403d40258b4200bc00386bd004a039e6b58dcd1b8e37241c281ce804b1684005802f000e138c0128dfd1bee0bb4184860f0ece37648c2832d272500962d0869d001600bc1f6807b07ba168400380250f5e135483f84b9009f03bc6f5402587ba16846ba81470612530c6b6965319d9008e01180e7000e013c00580251b6635a46de8daf181636dc6dc86d50b3e138c1c3860f0ece433426c81f1065a154c2ac8db519fa36c451a815305fd009602780e707da001c01281da81cf187c37f86c6804b1684017800700161a7407381d70b421a9c00384e307ba40d40128fdf20f610f415a836706d2419c3d486c721161834174918526be41dc32281872dfd0ad61ee8d750ece01541848d710b9235b2027c3ff0d86002c0628007009e35bc6ef8dc31bca378472585ab01df0e14aa8404f805e1a7400583ed0b42013c077822f990208fc5c340ef87ba1e7401240a1800e5542011c02307fe001c050800b01de36cc6b48dbd1b5e302c6dc87670daa167c1c3822983e21ebc6da40ef804602841ff800701de076e6b78ddf1b8637946f08c111c9616ac1c3955081df0ffc2d0802f07da001c005869d01ce03bc0ebcd6b1b9a37246068387039f3a5446b40ef87ba03bc0124187aa0a1bc20a3c72f1ae903be86590250f5e1e643ce84d52e0a422c83f80bf05e2177c82990770e3a5bb2073c00b005e001c6b98dc7182637cc1c3876701bf07c406dc7af1bd102861ff800b014203166d98d691b7a36bc6db8db90b3e1b443b38049800e1ebc0248db481430ffc34e800b07da001c0508d6f1bbe370c6f28de11c9616ac8338fdf06c65542050c3ff005e1a7400583ed0b4201ec2d08007014235ac6e680070f5e13546e28385097241bc1da92ec814316841ee906720f600943d7879d09aa1afc83f860d08c2056c7a488a905a6235c1d9905280f700bc027c00b1ae6371c6f98767000e1ebc6f48049870a07c2011c023052e0e4402480071b6635a46de8db70b4605fc1c486d125e901262d780070f5e1e843cf86bf25660284005804f1ade377c6e18de51bc20e24024404f801613541f68025009e35ac6e68dc502fe12e47f0404f8b5e001c1ee8d731bee37cc6f483890ac614ea024ce4b1c910096844907b0b023f7a011c2fb00460ae4118822f24dd008e15680070f5e1e7c64b92b3001600940118aed15ea2bac57b8ae115f60f747244025992e31fca618024805f1b4c36b8df6804b001c1d88c8f0a76322a011c2cf038e08fc16a4007802e1e0c0278e03000e00941e487851bce00bc0cc80c5009213ac01d8023047a3242017c017009e0f2400380250f06380c3c28de7018a0124275803b2c260e0400b8785009e379c3c18e030792001c01280c5009213ac2cc84510c3600ecb098763222a517c0e88c191b7e1c5c3c382b70d7600bcb52802315fa54d4077807b1d4e3ac47548ead092e0bbc37681d711861fcc0c340c5802e186c22786c528160adc06287d707d21cb493d40c5802e113c30d86c5056e020c06d83e92e9101260278007004a1e0c701861b13121a6c5ca4025809e0f2402480c5004a4b646484025802e00943c2804f1bce1e0c70183c90092066415b95330045031602783c9000e00943c18e031bf21e2c3a187890f1a0ddc3d896771bfe1a045228d0f26c60c349b74049809e0f2420e8785009e379c3c18e03004a517c1e48007005e0e043af833b24521b02017d45f03e613ac2cc8451056a0dcc35e8049275e0eb2012c017009e1e0c70180070f0a379c1e48025089e037c3ae876109de1b14a0582b70dee1f5c0628197005e058a062c785009e379c3c18e03089e)))) (q (q (ReplayFast.packedGroup 6 0x305a114c0170306373400a8081009e075c3d78def0b4a55c41c2800725ba1b643658c171c02223c3ae801f055a323c12587d683071ebc00a81830f5e020402782291b8a0e14b6485a915da33fc640915d146d08a6040804f0f5e0e1411496c90b4a1ebc2d68af3190e457451e4229ad92169468241db8d161e4c1ee80ef0e8a1d1c9c4949083af013c0408015000e075c6e68daf0da21a2c1c287af1c46371425c8183263e07661e092ec83af013c04080070f5e388c1c281d71b7a0bb4ab8802f26e21ef43a788a70c5d075e0408385002a388cb6481838aa63704528835110c503ce3a292dc809f322400a81831bee371c04087af1bd201ec02796fd047e2e32027cdf70b4a341c1c280070f7a1e54470881f2ae637cc027867d009609cc2a280f31be9013e2d28385000e07c402787691bea0c946e941cf823a4c120c1cdc71b6e060c64441c18afe41b20c1cdf7005e001c3d78de900f612e4a838d0715ea457451f4181878214c2040c7ad0101051e2d583dd00aa1d143a39389288d03be23394f4810331bc6b98d791ad633b43d78d712c4a16940408ae12d9100563d68014810f021cb3c407b8ac637a203cc091246a071c21d95e480bf1b643658c148093187c22c4015802a370c6e680490b3a1ebc6e240499ad60e146e3868b009253dc6e54049800e371c34586d1070a235c1178c0d11a21b7440e88a90da2232431582970c1a1b0200ac0150092017c03d8ddf1bca378c68180790b5a2bc4642915d147501e6368868b070a001c46b8a6d190a20743e183cf01de3044185829b216a0b2ca6384b100f210ec23e40ef847e2e2a03dc05f0092051c0779527002e167c1c280070d961e5441888d7117a002c3b6804b0c2219f43458d0d04e622ec199823f06ae305c1c8829b06de1ac40bf86dd00f61742077c04900be051c2cf838501de53dc70040ef80be01240a383850b3e03bc2b187af29ee37b20a3c59f000e37dc6fa86c9070a235c40e804f00963224079c23f1826039e14d88c881c71e7c1ab404f870a038c3648d070dbe013c6f987691ba628fc6448b8d04e6034a071c007070a1b244688c1301af2e34062c23f1911017e0248d731ade35e46bb859f0d1653dc0628cec8093005402f80d7009237941c280e70d161b4400388d701c622a43a2862a81c7001c0f880e281cf16940714049802a017c02486d10db2305c647823f1725012600a805f009219f4025800b0a8a09cc06fc68b1a19012600a805f01ae037c1c280e70b3e138c00387af009255c48ac810b229a323a024c049076203ba024c59f000e03bc2b18a511bd64574024817f15e503be2cf96c881cf001c2cf80d7070a235c454930081bf167c27180df070a001c3ca88311a121db430f83ff0dfe1b0421d829705c216c43d787ab10c60e4496e874906d5037e2cf8007070a1d9c0f887af1a09035e6b78d790b3e073c67696c9018b530c5708081a2ba28ba02fcddf1ae637dc1c28d07010237cc02f80c501ae5bf206dc2730a89035e00b86ff0c4628fc20a8c88818b005c1ff844d08761bfc30f86c10ee2167c271800700920b848ac831502fa05fc2d8810b079e2bd43d583a3263a45940e140819bbe35cc1c28df70b3e138c4c289830d4e1174003932f0ece017c9b9878125ba042c46f96fd0daa21dc443808128861b9401880d90b1205f40bf8af50122071a040c767070a167c27193730f02237c472882910ee22c4a21803101021d4430b861507c6147c42380f310320db41b883930545020646c864b06620cbc1e287b4802b1eb400a407ba29a0af4339405f8ac6036a027c00701bd00963af92fa804713842494015804638a40128db31ad236f46dd8daf1b6e001c2cf838511da209c3458015009e017c35680e70e920dc202fc59f0d160b146058b85047e31fa027c0150882001c2cf838511da209cb8583e107a61a2c4bb89750302060c2c080e70e92013c35687af06d6552c2b183b72719013e46b87c30d1607649be955f053e0a7406b87b8802b001c2cf84e3070a23b444288d7117a5c2c1f083d30d1625dc4ba8b05258e4b142c186e10dc60a7c0c0818306ce039c04080150ed20c3c44992ed00be0a82012c0231c52001c0128dc31ad625f46e58dcd12f2371c2d0843f009e37243b6868b087e16841c286ab2e16531c9dc8885104e0f441ef829f053a1b74370807b0102383c2c387530b6202861a9836c810306040c187b880f712ec18792ec809f373436f8385277100960118e29000e013c04080251bca3804308843f09c60f742d5838526e229b470794c70ef6491a012c023009e02041ee85ab1c52009403d8de2804b008c012804f010238a427183dd0b56001c1c286ab11ae4dc445b88a910ca0284a93843f160a1c6423540a18aa60f749d595751c7e29042e48d0b218a2e42040ce291bea37dc6ef843f09c616ac00383851c1e235c3de88f302fa05fc4328879113e2bd43d78de90ac619ac298846d021607d403c81c0809f16ac6bb8d731ade35e4271868b039e135a012ce290016009402783dd010238046fe87110f5e55c2040c3dd0b56001c0778dfb00f70e14b85404f8016377c6fa8df71be6138c21f86df0c12184c39883612a9a154c2b185b102fe12c46f48a3f29da2bd2012cd771ae635bc6bc8d75087e0f7436f8080804700940d386a5009e) (q (ReplayFast.packedGroup 6 0x5d2c3c092dd11be169c2ce88a518b631840f0888f1bf509fe3688d0c845700541bc83a5023e144434e91470f5e08ac8828045074e096c12c83f102de0a5404891db28ee1eac176841b094e11fa115c22b04fe0e0c18087aa85eb0c9c17a82f70f550e9e882804504b64c141f843a586f228021c9c1ef0aa10de600a812b2cda0d1c19b833906f20dc41b94379802a04ac8a6823f16bd0ddeb4096e486e7011494b4371848a146a0e9c12b2cd506763ae81d28153078c0ce4017802e02a21b6c0170fd90dae00b94a281ab005c06a4369802e1f621b3c0170fad050e00b814280df005c0374365802e107a134c01704d10d8e00b870a86c3005c320435d802e171a1a9c0170ac10d3e00b83a68687005c1a74341802e1052136c01704d904f600b813c81d3005c0744141802e0502143c017050d0cc600b9458865f005c55d421b802e086a195c0172dad099e00b826682c7005c0b14005802e001218ec01723490c3e00b96d4861b005cb154309802e5d22182c01725c50bfe00b954485f3005cb6542ef802e5a920a7c017029d0bb600b92ce85d7005cb1e42e9802e5812169c01706b90b2e00b8eba857b005cafb42b5802e133a151c0172b890a8600b9612853b005c7194265802e4e8a117c017263908a600b90fc83ef005c8734183802e434a060c017018100be00b90b8802b1eb400a802f1b9a371c3d78dc503062bb41c685a919fe0e6c51b8c8119fe26bc6e096c8830728dc6409155002903161ee8a3481435a041ac407b8dba1c743d58391078500be0508015005e323c686839b135e290a017c07b005e1ebc04080a1002a060c06296c8830700bc0508015071a2ad4566839b135e272203dc0151bee0af40178af50f5e37a4644838d03f601ec6fb80810142005400395072d9e5c343ca84b10b6220ec40f85371a0e304c1cd823f135e1a94025857b041e59a2062ca510762218c1cd89ae805f028400a84790f5e00bc2cf85a51bb901e619d839b125d00be3d7802f14a2218c8ae83b0805f01e43d7802f0142060c6f78c8f018a005423c8de503ee08bc10141f789c6001c114829f11e61ef418a888d113e23841e78d0d021a54e42d881f71bf9031600a84790716323c0628c1683075b2400a84790306080c048822f190e321427195032a7231645a38a010f22322a117c24b07e61aba0c1c1832bae0abcaed8c5883070e2c1148be9065627b203cc7af002a00bc05084791bee01ec6ef8183057a138c6f48015000e23cc3de831522b2223444f88e1079e042c086957300f216c46f98d07011e07de37f95828307005423c838b1912304c062c24b012208a41f99594805f1ebc0178015018a0ec48aa8a50818b00540628dbd1bde051c686804b14ca002a062d6c903b631fc67e915d146902ae26392e0805f028400a84791bee01ec6f48db7005e2e3405580c5011d02ae5c68ddf002a001c055853b03ee37cc2d886ff2b06341a055c38b191208fc60940a1802a1ebc6e080a10102060c11782a3002a02840c180ab0f5e02046e080070ed20a7419a82a10f7a2a8415a8265071a2bea132c0070d161e0446f826508ca2be215ac335055e248c204976704c245420c1c0ab0f5e02840408dc1002a001c6fb8dd31bd22bd464484e103f60e3419a95ff113a1ef496896fd0d92377c6fa82af081102ae3d780a10102370400a80ab058a060c117cdd915de0e34b6440ab800e37dc6f48af51b6e07ec1c6802f26f102863d78dc1002a0ad411780a11bb2374434586d10b4a5b241c58c0f190608a46eb82d30e8e2222050c0150f5e08bc15a8dc1014202ac151c6d1053e0b2c15140a1802a167c2d28ddd1bde064c3b4868b176a02841018ded01225d2c0e283cf22ca5422050c0a103aa0fca055c7af045e005415a8dc101550b4e13284931136233c1e7940909625332114c09104960abcb4592d9098e1e7c97040ab89c21da411483350156080c04882d30d161e0446f950304ca37b2114cc8f0d165b243c095d70452321a055c007066a0a843de80ab0716305c165c2af2bb63432117c2b51b82388c162822f1bb236c40ed96c8858b1b5c3688dbc845f388c00a8007045e0cd416282a10f7a0b2c169d2fb14850b2e3b4868b03b61e046dd826511bd0b1600a83351c46001c15087bd071602ac6de8c171bde051c22d800a81571da4270868b01564dca15ac2b500290af6b7e86c91bea0abcaed8d06856b322419a92fb147d0a8e36586d11c010a8627085592bfd0a7e36c86d1182d0a763b48559000e22ec55a838d25b9060e0c18559045e0cd42708183000e1da4aff87bd053a03bc1c6959a853b001c2328aea845f31fc270800707ba4dc40ed8c8e802b1eb400a41d78ede17a430041838b5a16ac57540a1889e57ec89740818b5a1694579404fa526165a00ac1831b9a075c0278081002a001c1c280a10b6217142e78def2ae237642d284e10ed23434117867d0096002c13985451c021b2c9c68a43191e457438f422f9bde1694ab880070f024b7426e86d90e3e305c114c0912a0502860408183070a373400a81d7009e001c3d78def0b4a34343b882290e921da46ec84ef064a51ec2c98e0102fa10ec36593b911da1b7441380a08453060c040804f002a37343d78def0b4a34341c282290cfa012c00582730a8a15f470085930876531c647829b047e) (ReplayFast.packedGroup 6 0x2d1c3478b52891f0bb408d8170891b1a3c5e24489ab4a00a223cc9e30d1e2772239c2cf03911156b92850c883f09fc20f847908e611e43d6845488fb1d7429e96b488f309cc33e814d0e4e0caca88959f0dd6019437d86fd24e601040b8445584e61dd433e845488e728043478a0c88c313ac230441f84fe1eb420f82730eea19f42398455866611541ab835b2c1607bc8ea919488e732443478cde883f09fc3d6841f188a337c20fc2730eea119433e841e88df16b431f443d840e124220fc245083d09fe21e868f04fd0f4e3c383d288db29bc2ae8a6088d7046428d43a58eea0e92232c33f0e7d118e1cd93e488c354cc9214117822e0db222cc53d0ec5099e1b3826688ab08fc19d877504e60d6c239841288831e0c6d0443d887a1a4413f443d8cfa012c005877504e6337453b8333048a034c1ad8145083f0cc4623441d8a3a599a20acae50b5a2c6a0fbc1f72299101e2668403a9d25022200c38d2e190f8e14393c087bf03e4098408181020f7c576426d8ae209b21f0c56b250d0f7e04085a91b890f6e2e0854a87a70e1cae143d188764a720e9c12b03a50f162bd967b0a910ece96583bc845704949c741d383a614320e8c1d1012208aa1c1c01519210c9e00a8d0e860300546fc427f802a37e43458e04827b081c0e181e902e9035e3808703018101ee38093d709464aca00ac7ad0602323c19380d7060204f403d801518b20cec1cd892f0f5e0e0c13f43278602322206bc0d700f60f4400a4301827a0c9c03d413d80f6035c1e9801481bf13a4197407b80f6005406f8c8f076e343206fc01501ae0c0403d83c507661ebc57086d107b6316409e807b0f5e0e0c06f43db824a4b341ed83df0b5219ba1efc125259a001c479888d076e341468191d712da34021e2cacd076e2ad203dc01506020ecc06b8ae11486280450c87710da2001c4ee8a2f139208fc4f6830b0f5e28f403d81fb0b52585c91c84e92ca60e44286850b001e046404f43b3878a28fa09ec13d26c50c0618083b30aa6035c00a83d107a615b42b89145191e09fe1c6868b04fd0f4e5008a19066a45443b8839b090a5784020835909865a021e8cab5228a27221e4c76d06621d8a180c3b3002a0c0451f43b3802a0ecc2b687af0aa6037e00a80d715c20f241e880df0ee209fc025800b11760e96139829f86660d6c0a2841284ff001c13f8dd91bde323c5c987690b5208fc14f92dc84ff1b44b6485a90b4637446438ddd0ed2049427587810a22575446f40df95c2001c13f96fb01be0e9496e43d1800e2bec5798aef29f21b443b48781159a2a3455a92dd11be1dc4199859d114a091411a8af10c5618341b443c9802a0f166838c89076f04948a643b38f5e035c57085530af20ecc500876f148628fc03dc6d1000e1a2c5178a3d13ba07ec2d49507047e5b3c33a89ed0b6220ec03d88d08767035c4e443ad85320d521d2cacd0b5234121cec10906ff052c28d434b959a168c68141d78b9e075a18cc31306320302194c4072e810b8605890ec85af1db437f87aa858b175c060422ba59a143427681d58696071a0e8d2cd0a1a144c27683f103aa00fc1a540d78456005400382c52292035c3d7808f03a20e9c16b8df7182e37646f78de5053e0e2c2ae87690b3a139c2d984d905c219a46fe42d781ae08ac00a82c50f5e074404783a705ae1a2cb7e80150f5e452419395d707650b5e180801483a3005411582c5023e07448a88c8e83a30054162811f03a2035cb7e801504560b143d79149023e0b5c19495d70d160e92194c22b058a0c9e8a2801485af454464440d7858a08ac06b8015228a323a06bc01504560b143d7811f2292035c04889b9260a071c102818f06020eb41938553228e144c1f3851b06fe0b5c16c839d06c20ca2193d30503ea1a2c6438c83064e32143b485b309b90eb604881c7031e092c11c851a8603451464440d7802a08ac162811f035e035c0e8c553228e144c276973d0a59035e00a91490f5e035c08f868b22a2321c64183012c8244b464241af8326527c4b781af03a211521d3c44f12dd0b1611580152c922802115c22b058a22ec64442c584561ebc00a83ad076e0e9c3d794c3002a4524275811f09da0b141d941d583aa0fc2162c29f05ee0b121d3d149023e451c2a98511079e530c64786d1074a4b9462c8771074d0f0e972851a876f08ac50043ad845632221bcc59d225908ae00a812b0456453406f8d0684570054095822b0f5e59b48a68347079e1d84286855306f2085c683827f0c6222a447296fb0f010de68e4857903da173c98b422b86f23224647868b06f2322464786d1002a28048a4822b0ee2530c3d783ad09d60ece0038c83064e0e0c61743ad9402047c28883cf228e154c8a483a525ca0e9e15187630c1a18a445488e52936320a0ecc4b903b25d621d2c00719060c046174383ac5e321a193cc870b3a3212180cc870b4e31fa115c37929861ebc00a8007074a452411584eb18c631ac630859d2df63224368868b04190bde048953084570de4635822b0d163222115c37918d61ebc63183a50456005408f85110eda0f3c8a385532986001c644827f05ee4b949218b4306c2442473d859d18c10bde1f88c5b007e12e42d381c903ea4c7a115c015074a047c28883cf228e154c1bc94c30f5e001c0058c8904561d9413f8c6318d6))) (q (q (ReplayFast.packedGroup 6 0x5a5a2c2c5850b5216bc68b46158c2a2c3c2d58b028c2b16b42d78e128c1328742d689c48bcf179c69385a915a1181e2d485a7151d18163028bf50d962fda302c6cf0db2355a2e8c34703c65de22c3c38f07122f3a2c2cacf0b4e2b5a2c1d5a318561b3c72b44158b0a16b42c141b195ca10547264109836227845d140358b0e00d41238109013e2d7a01ac109006a17422eac7870f06369a132c7691a7104262c38109048e1a2401a809f16d90426344868f006a027c6aa4085831e0bbc0e3838103860424042860727b209922e8c09f1a0e1a0468445878baa1a2401a809f18cd00d62c380350ba117be2f583268bbb13b40c14587806a175223cd75b0c4211e202fc05f18261b3c6fa45498f5e359a01ac549006a1a442c382470d2200d404f8c6a8b0f027c5b845498d1e00d4348809f1ab100d601a809f14ae00d42c3823f0a9116f6a1a87bf1dba109477240358f6200d2257c5af0b46345201ac09f0b7a1eb405c867d006a18642579329079e17722f6c2bd093e0d1a2eecd211aa62b7c5fd8d65096a17722dec7ad013e16f22eec783253d00d601a85dd0ba3174404f85eb848e2d7a01ac5dd006a174404f8691048e2dc22f4c385071630222eec5d5006a027c3488c6a87c71e1c3c18daa806b174404f8a570ba200d41f145039a4a168468843e3813e31741238b62806b1dfc01a42f18e9a13ea0d8c5ad0b4a2a5201ac5d10bd2091c3d680b9013e2a241c687b1013e17443d680b90bd2091c54485ad047a4ca402283cf0c3219f42ee833522a2449408583e302fa03e498685030ae604c443f8803036207d401a817905e25dac98892d88bbb17443d68dad013e02e42f48247151216b49948045079e0af42ee8b6f0d9e2cba2f4c7ad013e31b22f3c5ad2b5106561b381950b3117861c4838715091776a8592d48baf0e141c58c028bab027c62c45d18ba20054348868f013e35643d685d1813e0c9c2dec68f1ab5166e19a9151046a0914088833107c5164e2b28a528b23167c6a145878d1e027c6324549813e1a3c5b543638082454213fc22104f5027e04f85870b2209fa04fc09f04fe164c1b187710a91161e04f858704fd152630c85488b23091c2c845878b3616f4199823d04a200bc71c854c85b318d416c409f813e09fc12385868b9b00cc0e44447888e30942cf8c3c8b0f161c2c8c3630f5a16422c3c363013e09fc33e877104e6164c2e1409f813e1ebc1b1409f8b36027c2a6451781f604c204fc27f0b7a0ccc1b1867d0c32166c2c987710c7215cc2e1809f0a2e161a2e3c03d008207222e2c2ed0391170e30c95ec8b7b166cb16446f88de31f22c9c59b0b7a09fc2c982470b2116f613f858d0b270d8c2c9836304fe18643d6953f030658b22ddc75f04c516de2e793a68b6b13c40b4459b8f5a0d8a2c9c7ad0a99141627684c48957121ca1c43ad8c32311a1b1c3ad0d221a146ff836304fe19f430c84aa875b0eb42c985050b361414751459384fe19f41b1861b0957164c62343af86760eba1d6c5050b6a164c1b1850504fe19f43ba861904e657bc9fa85e109565c1c1d6877504e61194262441f883e38842d58e4e8b27141413f83630b1a164c2dac59b1d4516462c886852c51166e3448e048b271a143488dfe8b23323c3448ce28b1b1864a9f84c48a9319f42a4458b805e151a1b1c5050a9a09fc33e86190c721dd42c5823d06660d8a2c5c5052c59161e4f289dc8b0b2e5c2d78a908b0716ac547458182be0ea22b4c0f9224915865aa868516b115362a688f9172515363488689178d12fe3e484be8a9357b413a86390c320fac26145058f6214122a3c35d227114f630d953e804f28c47ac8eef1fa6009c7f1453ba6d656c436042f185760bc4a78453782a2098a298c14907320d52294cd830aba361a28cc10f2bd1145e0a2835b000203ec0bb450584fe1464123850482d31ddc0b445058a2e5a1216cc5050ec5025604a82d88a33145c28c451f8ebe1d5c28f452182ee5ec40ba451f86b645b41ac40c787ca031c31c861d06b914762b680748a332f245ca45178a2e09fc994851d008a18643ba867d0a3225ca28ec51704fe4ca402286190eea02e433e83e50ae63704af682a3188e09d41b485db0a3a083c51889bf2039084605980bd0421147613f9329008a1dd433e86190a2e57b413a851b05460f942b9800101f60da4be081768a2f09fc9948045054618643ba867d0a2d1466af682750985145e71c953f013e11f41ad4501a27603ea27bc38b071a2aa2273c38518ed137e2ce85a51c8d107e2d285a71c1909fe20f87ad04fd13662ae8a5e89a344eca9f441f89a2107c3448df889af29ac2b18a52883f134420f8e9c89a3107c340868f1bfd133eb40835488831e1c220418d89de0632118c2310d8500d60ba8179006a4382266c5a50b562e6a0dcc0af0371132e2758762898700bc18644bf973e15745d143fd85f60ff225dc38518e1129e0a4835489470e2c600449189220e64246449186660d7cb409484891b0d6c0abc33302ae03dc1a344798eba127c286441f883e11e413f86fb091911e6248847909460d0613a834089471dd433e86730c420d0224fc12d08d5124e249802f06ba0f9c28944958c42125224bd76b02e512563ae849386ba1432050c33b01420df216dc38d05b511e620f8478891b12345ca4491883e) (ReplayFast.packedGroup 6 0x187218ac23f0046017418a832f265613f2197c315047e008c02e82db066a0cbc27ec38b28ad0c5611f802300ba1e4c01a831505b6074c99583a5048e175ca09888911561d1c43e84fd2b6618721d2c38b070a2ffa18ac23f00460cd418a83a5224a063c20943a580ba08fc1d28023066a0cbc3c980351542091c27b88890e8e56f450e4549871a0e144e3402380ba08fc01182db0c3a1dd41998273229a0d5c1ad81152c71074e1c58385180d008e11f805d0046154c39a81d30919008e02e823f0046091c2488203071627da248c23f00ba12361c5838d1381008e11f805d09221234011838b048e15544fb402380ba00d41d28023048e13da011c6270f260e2c1c68aa728ca008c5524491866a1dd41398490891b592402e823f08f30e2c1c68a9c87730e2c1c68aa2874b0e2c1c68aac841b4b7419385650abe348a02ec23f00b9055e3d78a5080bb091c02e80f3874a055a02ec3b90e1603cc3d8805d01e60ee43d686050f1a08342f392fb078b0ce4209420d8e7e0c9a02ec0f307721eb4302878d006a049410b87ef041a42b432680350fde1e0446f88a50c0a00d46ad83c500ba26f21f1c3d91a210cbe27493850a7e046419743b981e61eb45164311866a11e214fc55f062103ce3d383a50f4e0a7c01a80f307721adc24683e30f02237c45280351ab2504c6b143e387c634ba246c26d0d6e313401a848d1ab21e0446f88a50a922b7402e966c8a9316a46a8448d824a154c966850d0dc21d8497d43b981e61e9c14f8549042e1bea079cc4d053e1e9c07983b904da1adc01a859b0f02123446f459b806a1aeca7b8e3e87c7156469e43b98d6e00d42cd8e7125ba1e0c1f18e61077245422cdc6b7006a45141f186e325b903ce14f85490f720a7c3d3859b0e1203ca3dcc29f0f4e166c1f18c4d006a15b4092850f0e1a0f3c884832701e6159c74747a782ae0a7c51546fb9aa21694697448d806a23049b786fa81e70f8c626803501e6313401a83e329b6356214fc29f074a12323a8c7a71bb615646e7448d853e055e199877504e60d5c1ad81ef02ae0c56199877504e6155a14fc29f064e0c543a8848c8f6b39442d48b0c8f4f157c2b28e428ea31fbc3a88d5b0f4e09b46988b091ac91e9e01a878111ca1f0c6a9961117f51d462af8565215a09b472143d19cb616947484315864e0a7c6268751091a1ed42cd80351ab61e9c1ec8d6519f62fec18a83d08f6b15943d3c70d1a610f4614d8d4907a252ea3a8c29f0f651cfe01a8b0125ba1d1c6b28d312b7a356a246c29f14590f1658c859d0b462c8a14fc73f078a1db4139829f06661db41ab83a309191cfe1e2827306661db42abc35b02a2104a1e2c3c5189a155c3d7870b006a1cfc04785790f4e1d4c3a847a7841e1eea39fcdc1228a585a2abc7af0aad19be092966b2271155e3d383c5002a313401a90ad0cde155c32287bf0f82169418f8d228aaf00548568c4d024a155c4de83cf0c9a1e2c37687b52e9a34d42d48ad28aaf00d4ae8864d0f161ed43dc855715c519be01a866f11be55ac3b4951917de1cfc69d466f914a00d433788c1024a1d2c2208d9725d226f23e3cad90b46350a3e0d5192e52349a3dfcd290b4a352a1e2c3c50b361ebc62683c5042e0054431866f0c9a179a337c0350cde1ef496e88a70e8a18ac6a58d5717ea1cfe18582de8cdf00d43c387430f0611043c0953b1b150f16626866f0e7e1ebc19a8a510af6023c3df86b309de51ec2e783c525511efe10780350ef61eee3c18ebd13aa04ca39fc66f189a1ebc00a8a510c9a179c39f87bd114e289450e94b30f6919be27487a7066a489433747b9953a16a45f947a78c9a1e9a3d4cd190b4e352a3d3c015189a1ebc39f87a70f521ebc3a947b7866e127c0a582bc8f531ebc01a87a929ee1ed66a7865f15b51ea66a5865f15b11e9e2b381328f2334a4b868ad88ea31d4496e477ba5ba1d1c3bd478d8f0e1e0c67c477b868e042cb6491591a511d4e4e285a914451d463b48a1e8e7f1e1c3c18a328bc31784545838f16611cf61c58bd48e77023c30b4735871627c2398cda90d02368a397c72f15ce0e3c601472f870e0e245544721870a31ea38fca5d14d51c7652985ad13a51c663b68368899b13345d185a7172d1c5666885a519591c4617c802108251c3609293848e1711a48a846fd8dfa1a1459245878b0e2a6c1c38ab28b331c2c2cc8d268e17158c2ae8d228e1335442b18d2e8dfb2ca43408b268df71e0c74f46f9813e356437bc6811abd1bc637885a50b5a2c72378ce4f0b522c2a377c5630ab232da376cd4b0b522b62375cd190b5e2b62371cd510aba34f2370c6e11642168c74046e18aba16a458946bd9a52156469b46bb9cb2156473b46b78ed234f20c5d48525b2062c15380c08b33156469a4197832e16642cb87612d1916660cb85988d630e2c1c28c048d5b1e1c3c18b808b23164469446ab8e8e1d9c9aa8d1b29ae3552132c76704c919fe04f8d4d0d02352a33bc09f276d19be24f91508cd3397c2b18e928ccb0e341c58a848cbb2cacb868e5e8cb70e341c58aaa8caf35342b18d2a86eb0dd40f592f7068d1956a0c8ca90b563262320c6411a2e16ac693464d848a08d431746459a9e169469646418b4e1694688463fab3a317231dc18d09de39eca7f462f857a0b3c1a3461d87160e145f346178716)) (q (ReplayFast.packedGroup 6 0x1e0c01a85eb0fe21dac47992dd10fa1d1c3f58d271a2e1fcc27d47eb806a13f40d7843f0bd61e0c3f8876b25ba1d9c3f587f316c2017468d47f3848e2d8c1ea8b5e8fe300d427e81af087e09342f547eb806a4b740df86cd96c601749aa45eb8f06318c62d8c5d0d9a06fc1ea8c58887f13f421f85358a6a093423c4535849a166a21fc4fd03b307a429141af89fa008c01a81af03b2049412682e9228a1dac3f58553259a17ac56b8d1717e6350467a843f02fe0a6c29a45eb8ace17aa3f5c02309fa00d40d781d9049a1dac092878325ba1f842b6850f07d60af41a347e18ed22d9402e826483b31e0c6318c5b0d9a1eec63687ad03b231aa0d7c4fd004600d43d491490b36026c12681ae8f5311e4126950c89fb008c01a87e10c8216148a4811f09fa1da43f492cd137a154c1e7974b0f511fa6b0395e68d571aac96e47e18fc21e0c3ef803500461fa43f587bd11c21fc43f987f5806a2dac3f1805d276635523f9c7e1006a008c3f487eb29ed1fc63c187df006a008c3f087e90fd61ef447088f3100204948a287ed29ee2b646a58d1916d62fd467b805d036635540bf93b329ca350a3f6c23f29ee2daa3f5c7eb228a1cd23f5c38d15ae2b3c56c814715a11fa63f087df0f06008c01a811d0fd2235c40e92fb22a20cb4a7b8cf716d608fc5fa935d076a0b223f4c0230fc204741c2859b0fcf08fc8a88b5c8fcb33c467a8cf7028e33ba3f1d5b51a511f863c187df0fc254343f147e1806a1f846318c5b18ca051c62e47e18fbe1e0c011803522921f943f081af0f7a238462f913121561e020d7c38518da317c6318c5b18d6315c0d784b905ba31823f2c7df0f061f043f1c8d71152316c632932d18b11f863d68c6c8fbf1b2c3668d188f6b1ed42d285ad163d125e09284968fb712e485a47d9806a4db23ebc8df11c2229414447d587aa001a3e9c55901dd1f46127836c84b3138412c47cf840a56aa3e6c7af18d91f262b6928683d3090c5a141738ade081c08e87af0392070c0198173001a07a401e809701624c4496b400d8ade4a742e0800d29d9128e1c284a28f77159c62c478d98c6158c62e477ba9de03bc39241cf840e073a38cc6190e3109b6092820714ce09b239dc64725f51c2638485650abe3292384cc830ab23202377c6cf17c5178e46d85e3270d1bae3778ca50aba32a2304cac70b46332a138c61304e1177611f888916d5125e1f285dd0a2109861c0976704c109b610385710a2609b4a5284968117081c0e4808b260a15c41f885128aab081c08f85712cc504362d9810c8047008c50c856714461ebc51644f9871627a2248ca050ac6282a1decbc10da22f2a03ac2e900e9008e01189da87671864bad4373a2e25ba496c407582560dccb364069937a2d3a011ca29004600d43c180690ef61c241de95f1076627f402e84f908f21e3447080750c110ece1de89fd00ba1dec0348023006a12443c184f911be22942aa878d0c120f841e793ab0dd60ecc3e343bd8f621dea03ac56b07c201d41de873a8ef727f412389fd00ba1c240348783006a181427c847911be1d4c4604555871a271227cd3b3144d01a64fe82470f921c2401189fd09f2017401a80690f5e529a034c7832be2155446f88b90f5e359c67d8bfb00d235822aad32b006a0cd42aa87bb1ab22fd41c5877a8f931ec427c478da5ba1d9c51344f993fa091c384808f0c3a1e344fe805d0f0628744f58a251446289c2d284f88f1b27f402e8035048e02d41e787c9064e08fc3c69161144d1e3646f88e5114a1f0c9d5878c8f9300d44fe805d016a0f3c12387ad144a592cba547bb8aaa1eea3e0c38b17991eee89e85908a03140409847b9a9660c9a371c38507162ff22ecc4bd1c3d0b162ec82c48047008c51443899d320fe46fa402393fa091c01a89fd004609943c088e51162237c45288e107121e0c371823f0c0a0c9c50e94b317ea0e2c3de87b10f7d1b8e13283270dc62c2450e47b79a122fa40568d0c8f4f00546e7478d9ab22fd40568d548ed71b3c3668bea8e7f0e341c58aa48e7712bc567805715a91cd61c68385159502d613480b48c4b18944e14389943227f439a838904ca00d43c088e51162237c45282690256091c288850d079e15e437093ab0f621b8a39ac38904ca00d43c088e51162237c50c8709138a0e3450f8a29144e27ac13c87830d9e28ac46087b10ea51c2611f89fc8df70fe41bc46e39ab235546ab82791a6d1b863d78d648d774b4c4e946478ec21eda291c73b2b7512a630c8646887b15c421e41478ac6051a1bcc55d0a450b762ae837883d707ac16e41e18da2078203bc783095101ce0398076821b167408642598b4a540a0dfc563037d03a6074825884e31a2413842138b3a084a0f8c5a503e10b4e3ae82d280c71b2403145ff8abe5d3224ec6cb093906ce2d481b284f31dac13c44fd9a26169c69a44918bfe1b443648d56871f2fbc1c38d3c871301744fe4387896e42d20e9c1d3071e0e1c57441d3980e0e24556405d83a6017411f849105b6457430e44918e16074a18ac79306235ca43a395bc83a70174011823f062a074c2a9831105b6454c27e43118aa60c44528432f893e25b20e9c315047e01743c980350922023c0e9832f074a1aec123914d0bae042ca09888911561d1c9ba46bb80ba08fc18a84910b37023c30e432fad86) (ReplayFast.packedGroup 6 0x145c1f083da88570fb428144298d4649ea1f7c3ef084b10ac2128435085210bc76f4317862e4f3ca11843e8b83187c2ded5430a3510c630f975a88571094218842b08463bb2218cee3086241fa2d0c47b220606b2219c6cb0d922f0a216ca312141109e04782b725b11096219842d084a109c778442d9dd610b484c41d383a622243974477a10a0c5c23b8ef08b37440499c890084fb5ba413e8c528b2351842914555a202196448043e387c6346229ac2fd0571148e26386c08a0706b41934433a10a41f42198ee089fb1e943bc404380860fca257c26525b9125e8428ef1062e109cb88909888ef109c86b909888eb47ec70241ad8b7a06b221fd3cf13510f861a3804121e50f6e333835a871f235c45483d90c521d3c9b8434b8eee15bc0a683da865b0c1415193b0862b0c5455e859f15710c562d685a3194d0b7e56485ad19650a7e549859f15210a766ca859f1b11022e08f808a84e32e6c2d78a9484db2a542d18bb084571d9c33441e9a8f6064428d41af8ed209c2011c7690aba4b72006c00d0dc20034136800d02e62b6c6a781fb0b520e3401180351aae06bc0f48d2d0ac608ac3028b6f00ba35749d987d911bd08ae006829d035d07a66a78035042e0b7c69d87691a161e044738d65113e17e425e965c82e70034370800d04da00346a78023045634ec8a48d2d0ac619140b98d631aae06bc14e81e92d910a7611f8b6e845700341158d1d1a9e008c01a87690aba1e0446f88a5053a1e3c322859d023e351468589bd079e0f9402c8d56853b00346a7855d006a1da43c088e1045634740b98d6300460a7c14e8bf7011e1b5467c878703d21ef214ec091087e0a7214fc00d1a9e157401a87690f02237c1158d1d0046355c0d7829f17ee023c1e98cf8853f024439d829d84b234b2115c00d02e6358c6a78023006a08ac69d91491a5a051c6ab826d96de091c634422b89721b4c2d380350ed21574106c78111ca239c3e1889f03b31cac0e7c3c10bf106be0068c6882e700343d68d64801b06bc0e7800d04561ebc0b9400d83b206bc0068783006a0a7411587af049a11e4af888c1119e237c10681d9039e00d4136805d16be15945b1426d84da0a7c2b287b6853f2fb40568d2a84db34bc2b28d0c84570a74174800c841b0834a5341d98f6206ba0e7c00d035e1e0c0118035039e1ea414e8497049a08ac386876b03b2091c46088cf04da4b745b2855f16bd09b63b487ef2df6344c3d6838e83b312bc56785a115a9073e8a48554801b06bc01181d9053a09b414f856f001a34a42c885ab0b5a170494e8d1915b253b4103811d08ea0722006c1af053a0764011829f0f5e09b40068173869634c2006c56f040e04740e481cf02e6080c006813c839f081c2b781cf062a170494e86a10c150a7e0d781d9053e1ebc196834b8b5a2b7a196c29d004606bc0ec826d1a610a7e0d7829f053a06bc01180350fc20f82136c57104561c340928513079e09b43e3834b0bfe34cc2d18ad284db1c3413643159876140a0ecc1af03b20a7e3d78d5a83b300d40ec94f6841b01745b941d9835e008c0ec829d053e06bc011831502e611e20ecc29d03b21e0c01180350fc2083469b8b6b1a521af4270805d0f02355446f861311b20cb411f92fb0c0a11e43c8420d89fa0a743f081d90f0600d4365820d035e008c14fc29f08ed13f614e87e103b21e0c01180350fbe13f435e92dd07160c545fa44fd8fbe0a743f081d9035e1e0c0118035041a0f8423bc31508f10f86103811d03864c343468888853f073c101861c853b1f340d741d9835e008c3378c65004606bc0ec950d0d961e0c01a8a6d11820f3c46f83e118be1da43c0855f18b107662b89149023e317c289829f18b106be01181af03b20a7423b85e70c7e12ae97d8251057911de24b851d07ca318c5a18249046e16a401784ab15610a76011829d08ee0b7c4314477853a076401a84770f7e22243b386cd0b4a148a23bc29d03b206bc0118035042e1f8439d88890dd90b7e10b90ac853b0764011863f18c631942d4859d156231848a4811f18b2317c14f89bc83b306bc01181d9053a125c431847703b20a7412685350f0600d427e92dd05be1d9c291cb6900ba353227ec6cf048e2cba16fc24d0f064b743a3874922b2042c8a88247165e2d745b9935d0f5a0ed45af82df16e111de01181af03b20a741268535092e1e0c01a8bed10c61b3c36692dc853b07643c1829d08ee18140f488c10f7a237c45387f50f72076401a829d0f0611dc0f486051182237c36688630f0111de01181d9006a1fb418ac38d070a0c5411f8a88862b04743f3429d83b21e0c0118035042e1f8485687810bba237c30288c103d3166c23c41d98f0600d414e831518c61e3462e81d903d211dc3678bcc88ef2d0c96e81bf0ece0f3c63386190d2e18e218ac29d006a319462e831505ca316218ac29d18ba1e346328035062a316214ec1af0f06008c01a829d0a3a11dc6318c5f0ed2157496e86cf03d22f3221fc3e5087d11de1f287a90a4610fe08f9235281226f4ac3429d98c61eec63286cb0f06008c01a829d14da4b741e787690f92317a14ec023006a10fc46f878127661d943b48c6718be45242b6896d09d21cd40898123053910fe452941318c906be27e81af0b0a1fa423b818318c6169c62d41af835e218c21f81af09fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0427b81e483df19bc30a8252836706cc96e41b581ce1af402a81b503de1d9c72f85ad165507be0738055013e1e0446f86bd036a1e2c16d865d00aa027c35e80e7036a1e0438e88df114a4c020dac2db036a06ce3b38a7c81cf1af402a83330ee2039c13994a900ba1bfc1ab81ef0c3e19ec22c829881cf015435e818b0a06039a0c5c4852bc20664bbd40e78d7a015407382db0726027c0d988df27661e04b628a7281cf1af402a818b0d7a039c3b4876714bd039e0738055013e1e0446f88a5060e1ebc0d843078f5e4c0437840e78d7a0154073818b8b9e4534b8e977a81cf039c02a87af03150a9625683cc84a7079420887430e8e45620dac09f0f02237c460878726de369206cc4bd01b106ce45288c10e9618ac30240e785b6015404f81a711be4ecc3c085d50e8a1ef43ca88a7103e18ac6cf8e9b1896039c74c41a7813e2294460874b0c5611020c5c2db013e062c9d987810e8a1d0c3b487bd1ce6229c315418b85b6027c46f88e511ce23043e1889f0f0e1d0c0c5936f078a368c60185b104a616fa0c5c8df1182062c3a187870e92368a0c5c8df11821e1c473889f013e4db46bf8d9b036a2b9a0bfd701060d015617c87af0c9a015205ac1b3034e19043554055816a00340c582f905b601543b686ff0c3e10c4339867d064e11b42f382a510c623b4442800d0c3e4b743a383e32566502c21d817f071e2b646a5865f1ab105fe6928cf115a205fc2c443e387c6346456c8d4b08e234a21f1d2dd0e8a1ef445381fd07c618a2236c05505f21db400686ff0c3e062c21886730cfa02d43c3837528161f92218d0cb0afd01560c580b505f201540ad886304d30a9416d8268854b191415284a284d306cc2f392dd0ece357cb648d54836706cc6ac86851aa906ce34586f682b70b6c00687890f0e1d0c3c5837509b20c940ad936f19ed056e29485590ac6363a02ac18b05b602d417c85eb15fe10c423680550f7a1e54453880304d21df43bf87e30cae1f9430785e302b634946938ad117da05fc0d945e39a2207c468b426995fe09a435540558f0a1e1c3a186051b0a13646be80551b2511b657f86010aa6069c00586aa834f1e1c0d3443185b60a262f5826515fe069c3c388c111be16643c082699c4e1bf433f86f90972541a0d3c4d90fc902d60d3812b016a0d1c02282bc834f00340c582f9034e09a40248647086109a60c582db05120dd42c28125042e09a4193800b04ca42b41e7878108da237c0ff878f0e7516161ba82db14561d4c15288c111be0c9c5138a230ace55ca152c6d10c89069e006818b05b60a2417c85eb054a085c2f181a70cfa0c9c1ba90ad0cee161496e46778ed21adca8c865f15a5178e0c582a5042e17ac16d828906ea1614856800b095d1366a3a873086eb1e143c38cf2854b00340c5828905f20a940d3867d145627143a98a1706ea289433a88ce854b17ac51589c50cee1d4c50b82a5119e0dd651189eb0fb6286a144c00d03160be42758289064a113c44783ff0b6209941ba864d04d24b3416d96f3079e154c010800b0a6a1e0430688df11ce229444f862d078a1e1c236c6450dda4b721e2cd9b11b62b9a1bac4eb02565172144c64d001a062c17c8375051204944de96f508250dd6a3d85cf03ae0dd416b4289801a062c16d83c50512154c236871f25e20f3c3a98a170f0e554426c8d4c878b0be43b6861f078a132a144c18b05b617ac2758265138a19dc3c088df11ce238445287fd113e1d4c37182a505120f3c134810b0bc633d2371c8df11821e1c67b45b78ede16da024c76d0dfe4acc88080488d031a040a3464597ea1b546ac44a38db22fe21d2c6450946175c1d281470dc51d266c08d9d1b1a1cc402a473b8da201345fc418b85f21eb40c544798f5a0be20c5c64d08f1004e009818a8e6b27cc3aa89ee88f30cd423c839106fa4544333c0f9082511e623c870b0ea6289451589c50cce1b4451189eb03f64db441d8ff88103001c04095c313d90aee05d82bb2ecd094e36e82528e5f0f74abf815a8c5f292c52c814714e113de46f88cb09ee18bc32d471387162342322c5e90d16175a062ca37018a28fa281c5030c8a27e2388c3eb057909a613485108e1b1d0c2694481a606120218ed7f1063902be885840c812f075404b80af0345192e307864b25fa18aa370c0b101661c4a366c03302de0722211c0a30522002220cca5b14c5105e73294c51cc505e6033820b02f1104673296c91cb507960f292dc805b407c1e0905e80130024a49841120fe105c83b4009801200b483e841920e910462118411211d1af612287108d431ef44539109260251aa346c68b028d0be6122823505f228b229ac6c50a6a1afa337c8cb09ee0ee40ed873e83cb4dbc0f246678cce2892334c6d9149107960f28e5a8ccf1a2c51545df8bbe4a0c88180bf0461196634c96770c3e5c6c37995768c8b1b5436889f68c0b1e143c38d9483a718140e94393939616b42cf89ce83e71d6c3b081f3072518be45293308c3b1e6c2ca46139cb21d54742445188a24aaa302c1b111121ed22ffc889260229ea2f5c5eb0daa1b4c3688c1c8bd717ac62786db1c5517ae36b86d91841177613289ef26e613845838c328a071b5436c8a76887f135421544358472092c317421389c6084a217c75d0e22131c2bd816883a7074c96e43db8666) (q (ReplayFast.packedGroup 6 0x1a92138c125137a108430c8711099509163528218846b2eec54b8235175908fe303827081931eb406441cd96c62da45b0868116d903260e687af0b32099401380c9039a1ebc1268bbf047e179c3c088df151209145b54269889e24ec2cb875d0f3a502a122c67516e101461ee8050847f009c5ae41cd8192092c0b5c2390bd9056e5b28b7116c212e416e40c9839a05ac06487ad0c8e1ebc0ad41cd8f5e0b6c0b580c90f5a073414480270eb610820e6c7af0f5a05ac0138bbf215208fc122416b804e03243d6875f06720cdc296816a81931eb4064837105b61ebc13440c986e203243d783470f5a042c013800d0c360734227801f044614d20e6c2db15fe0b1c5b290a916c62d743c381cc847f08fc59f86db17390dc61a38125060f009c4ed40c98f5a1ebc1a3810b004e0c1c1b88bbf02b61acc16d85eb019216642574371868e0dc4088818286e3009c1a383070f5e597c35982db02160dd42a684af14561b542ee43078f5e0d1c0928585068e0be608c8182859316745494245848a09b42ce85a717310a7e14f85a30b5a2e82134c28902b7009c0ad90a904d10b1e5b882bd8daa1b4c5f5428d805e44e212ec6a31311094e0f18590848f19f493d8034848b178425787850f0e2dea11fc6d50da62cca11ac5a90045037e09680de845705841a34219886215120f2c6d50e2507161578260811b1d843ad875f06720af40ac808d089e07520dac3d9002906beaab92730389069e25b85d881e71d5c3ac83e302a503263a580c881cf1b1435f8707266903263c287870e9a18146be872f1b090316836863a81471d5c3cb86be81270ae489a80bb017e1c1c3e587aa80bf114c3614027847e009a02ec7af09b5009e123802680ab1c44b0d402780aa009c34c805d0f5a0be43ba82732d65009e0738333004e017c8a88667224902063c088df114a18c444493011c59017e02f80270102039a02fc0e7071e015402f87b11b81017e02a87b100be009c073809f01e629e43c088df10ee453408580a30f1e160c04997551d421b3c61a40a3813e29e43c088df0146175c1e881a6814729e40da405f80aa1ec401380e7013e15cc062805f0b06028c46f88dd10ee220406481af1d163a820d7c02700be032407383330ee2097420581e50d9e30d462581af07f21aa481c41e586661dc4205809f1d3239d43b3838909c2149c8498137050a0d6a064c78f0d961b64a908c36818b039c8ae8027013e01543d68dad14f2074a051c78127661d1c3b48e791cde38f424e8e7281271b2c36c8c54810308d4268837080670c5c00a4027846a009c8a8849f00aa1ec4122823501ce00cc2178142806703cc02a8033004e1ec4115824501ce027c53c85752cbe1e0446f808122a2193476a88770216083cbbd83df091a407c07e893b0d760e4cae1873481031ec41228333050a0a440628399072e035432683f30816028c2468081147d009e115823501ce009c183864d048a08d48a681310bbe0b1a013c245046a039c1dc80f3006608ac122805501ce027c19983c70aee1ec48a6864d07f60f7c1f085db085a0a141488355004e582c04940c5899e0df2019c3c50c9a039c07982c9018a00cc1158055078e45440858a79013e1ec457f848d13f619a40f240c586661ddc2ab403380aa08d412283f5059208ac35380e7013e1c5c06283c70aee086414a9195006602c406442198456015407382c9046a0864129833307c20d541ad91350eae5942062c28f051a0312064c2b901910b2616483c5871e039a1dcc46b22990b26000828501ce08ac122823500aa027c16481430f6210ba164c3ed01890b1e8a68143082254f42fe842e818b0f1c2bb8497018a421214cc73f08ce0ee2115c4690433453407340c9a0523d6c820905f01920864163882284531d5c23240278bb6009a0bfd0c70bca08a42534153aaae5adc2ca40f38f5a0152073c47900ab0b2402a80f300aa027c073822b02fe054c626829914fa4c044528a8113f62a0c46780ac8533164c51f417f80aa0914073855305321ddc069817f04d6146a14cc0e70ea208ae122864d0d7a01543b881530a0245320bfc1110789055e3b883a12399054e073855300aa0ccc0a99151046a09140ab817f288a050c1438169098d05fe385815282af1dc41cd96a306b1054e326817f00aa027c07381570d7a511411a824502861d742a982db0456054c0cf84c70822193a0bfc0550532015404f80e702ae1af4a22855302fe17cc31784d6882303f40b4422b9b32140c1158a5903e229c21f1c30305f61b020abc0e702ae01541228235229a044428d43c5828a11940008176871f08d4183c49f2299039e07382c9848a08d42f6429d8ee200bc1b6852d028a48841ac83a3033d06d63c088df114a17fa068c09f036a034414e830705924ecc53942c991be206c43b861306160b2453a43079856167c61f40d1860e1d9c26f80d10b3e2952183c7811112237c45293011d0e167c72e40e780aa039c14cd14d04a7045420941b5813e06d446f93b30f0229cc35885d503df1d14a6d41b5914a069c2f485d726621ac2073c05506661af4073827303670f84a5440e78d7a140c073417f889e08d429a875d0eae24ec44792a702fe5b02073c0e70d7a015404f8333036a4544bbd8235021603f407c912303de24ec1c982530e861d9c32d81b284a7) (ReplayFast.packedGroup 6 0x9c232835b00ea04840b0815f00821a7c5df802d047202bc2968032805b00943b8833306b605740b08125004e0c8c3d784bf005901060128771003601d40908465047a146a00dc7ad00820094af0801b066601d407c808d01be062a046d5db2bc20e6c3b88333004e4dac1af955d275e173cac182fd0d725204955870e80831eb404a80250666006c0208275011a092c2e0807501fa1dc408c851702620f6c306953d03121ebc2d885cf0aa6085c3598d970a9204cc2fd94db0d764e3208cc275093d03f63b883330c320ecc1288516812b010401283330366023411c849f00e90236013801b008202540f1808d2ef6009204ac0250666010400d808d1c7213c4bbd408d804a1dc419983b309d203f40b9404b8c3e1bfc4fa4041803600943b88333004e012c020822122da02340a0815a811b0ccc0c1815106b10106013804b26d6006c01283332762075c27487af045a023413d9659258602c405d87ad05e6067c0008041049a025434f832f002a43bc29985a10a120e72020c02500360ccc9d8822d09d2009c020921f01fb04b40a58c428083127c020404b80ea006c012877106660d6c0a883e109d20d92020c01b09d2009419993b10c6a144200dc7ad00ea00943b88333004e046400d80410a2e0f8430c94a900021ebc2ba965f0086012a00dc02500ea046400d87710666009c07e827b2cb202ec166835881fb01d401380250ee20ccc0b580fd01ee098a0b5c0250ee20cccb33409381260afa08cc075025a05ac012833300ea06343b881190eba127c13a841c823306340128075025a046419983c8831b0634012852500ea04b43b88173004e141c8e181cc831b0be403a4173804e4942054c6ff18a5012e00a804b0d4a11da046c0270ff656c203ad14d004b009419a807525f60c1a03ac0a90ede009419a808d09de01d41c0819906ca4542046c025066a05cc03ac02500ea02a43b78025066a06341c0824509de06641b2808c848b009419a818d02e508fe2b6850e839b1a8c0d4c015062e438c2128014831b02a43b78025066a009c8a8804104460a1ca30876306ca186c2b4417384c24542054c0a90019056e01385d08153056c0548025066a06344918199049605ca0c6c0250152056c01381e306c605ca0c3c61f2e7105ce0128335004e22b4263837b0d8a148cacc86ff09f9056e0ad800c8147113c051415b804a094411e80a9066a085430d87630a361e64a8a40a98152056c0068239004a092c19a8923031e146a0adc7af02b60094054808d024e023c013825704a61e7c2134167889a03020adc0a9011a047611e82ce81531eb405440b58222048428d40a9804a0cd4046826100ea02d40128335011a098408e822301510476013973b004902d605a824d023902d60138025011a093419a82610446153413287af093e1acc14b810b097e1e0446f881b10ee02d44648ba7176e19ac5de4155a352002208ec7ad023902a619a80270152448a08ec027004a0dcc3b683350c3208f43b1811d04fa151208ed123057642ea054c2bb015102d659b9755166902368a8802480eb0abc0064025816a009202ad105251d0096006802500aa0234204802705d2518416a80452739009602a808d004e01d40aa92a90b9e51ec3d6811d004a056c83692fb03520934352415b8afe4c2416b4025823a0554046805500ea1eb42e792a909de45243b787af004e093434f802520da51f42a88167087d047604681550b9e13bc3b7811d001a15fcb8082d6823b0554046805500ea1eb495491490f5e0474013802520da51f436684d50d4610ac97d875f04b90096046805502aa173c73d807509de1dbc08e956308a2441428d85c7040a0bb406287ab05f600943604155816a00343d780270f5a056c1b882451b82009c5df817302a903163838705018101d603a80b5886a015203ac08d00aa01d406285cf031a02d416b93070afd05ce2f584cd058e1e1cb3e818682ab2e0c5bc8b7f16fa1a345bb40c580ea01240b98054816b1dbc95485cf018901d602a802700ea02343d787ad05d22efc2f583a5016a1dbc2e7818d1cf605542a58553099a2d743c38288816b597c05a418796762ccc59a87d3166d02363d6808c82b701540138074811b0154183811d001a056c1a3811d06720bdc046415b801a009c0ad876d0c3e1bfc11f81870cf5056e3d7830700aa009c1b8815b039a2daa0add149004e2efc5b4815b16cd0dc602a84ab060d0a261d285eb0d5501563d68054842f19f4ba08034819338bc36b8e9a80ab01540138b7080ab01540648027001a187c37f823f13ea085c006423f8dfe5ba44e84217804e0dc437f87af0ede314c480974f042e0c945b48b6715122d7c2d481fb0f0a12f42b3931f0daa09345974217880a187cb9790e52726173c19c82d7267e51ea02ac02716e21ebc00680550192009c1b8823f064a09344ed82170d662dac3688b5d0f0e1ef44708288847f009c3d78b61047e0dc402a824d16ba1e1c5b68b6b08be0c9a028c78500a10dc61c2838d15150156006802700aa2dc219bcbf90db6347a02ac0c903ae009c19b8055053d0cde01382db0f5e2cbc36a8b5d0f0e1ef4470805505132db437a957280ab1ebc06482170b0a009c30d8055085109f637f828904fa5602064c0c9001a1db4013861f0dfe1b04b749738858f1da45b242898aaa))) (q (ReplayFast.packedGroup 6 0x24ec4478191098e502c3d181588327064c13442f3ab6e382c65442f19cf6146a169c4eb0ba6112a166c49b2ab50a9e34e85a08237046ca7d41678d821afc1538166832f113ca0597330326065c1ca4289818a548a132c22d0ce2324a02dccb71952016c64c41b5851238c2009c0130d1e17bc00986270d1e0e0a009c62705d200141788c6304ca004c0da82e9000a0bc431382d3059a0bca17cd3f327650b3600282d318c627f45a1800d059a317c3b4878111ce227c17c84eb0f5a223c63583270b6245a217ccc5f18c24b440fd8ab085e70ba400295bb179a1b64b6341b585d2001462e800d036a0bcc22d8c672766237c45293312c450bce174800505e2318c2d286272b760bca0dac2e9000a0bc46318c5d0b4a189ca5e82f918d61b440da42f98f5a0ba2179cbcd0db206d60da818285e31ebc174cb73004e31b216dc6d903e10b4e55885a918c50b3e1ec8182859b08cc03742c9958e16b465842c79986009465442bf889e13bc4718837111e07b415f847f011203040b18650857f1ccc32880d4857b2f540128bd882832f445ea83d90281018636886d917c5011e6599521198100ae227802b008e1d74030426d84da16a416442bb857616742d18b2085773a042d48b16855f332c0128cb085133a4c0a38e5e804b0f6401240138026316c4ef8ab10b5e003414487cd18c6099c62c42abae7a5b4a149c7af19bd0a261c68728850f09ac393427f914a233caaf427d992631fc12b8c9483fb07f41c1427b84ce2802028ccb3199a014467242718ee21bfc139818684cf159c0fe42658ace00520fec6d703fa0f5c386425d842e060c3eb87a70f021d0c0fe40d781ae1b0212bc3d90429094e36c86d717a50946ab592dd11be1e143c38605273e361210bc627042d065600c8194849b186428f417382e6490a041c6cb063d018604183cb00c1092e05f8642845b08b465042458dae18f211ccbdb17a6051c5ea4235879e0db2116ccd5028e32c2115cc9d07ba32b210bc3dd07ae1e9a10ac5650f8907be2d5856507aa060a0dbc1b725b9078e8949443196900f601e8e3683af195496e4085abb60aac04241d5874209bca8841d39b2236a48528d78839b574c96e8485297906ce2af8a068347534c0cfd4b925b90636ae494bd01c636b40b492dd291e090c5ad40a18ee20e6c050418ba5e226f41ae8578823b4d8c08e418996ae1e0c06594bd25b9032e3b8839b0196576a0c1c09711be1e043a18e8c812f21dc04b4175a9de1594a6f416b8f5a28520b4c7690ece32ea0afc4170aca11d2099c75702660514182415b829a15bc0bb414b8d7e202c3d5414197aa44a45eb41338eba16ea098cc1f0b0e2302097c4e902d20fac196412d803204a40ea412781f651e2090c17b2ede05c208cc4e912da115408c411da70a14fc274856b023305a40974039829a05dcb95803927b9045607191492c9e282a088c2bd066d021615082cb005e146c2848084820f093c165410381f2332c02b8ca0812b23943e188df10c2025207cc0f917c61b6c65040fd970e157c5cf40f98da61b545e940e3ac9a3122027c44f281600ac1e684ad017a013a06fc77305fd0346bb580e102e902be227940b079a1b8425086e8812f0bc4460409591a6077c21d86dd1201023e8ec81c880eb39946188e13070e373a01ecc231c6202b471a4033800a009c5d48559175d00b6002802713cd00962b2944280371b5c36c8b32802700140138b72800b0094199801b005a1ebc01995e12bb6063c002824b05560cc42de8771073645740504005abc2063c231839b011e109c1ff82d7094a5afc002801308e500ce00d80d100361eb4012802d0ee20ccc013803d006601d409382cf079209d40c1835b0d4a11f201ec02d004a006c8ae8771066600f403a8115024e099c13a9666807b006c012802d066600f408a812b015d00f6012801b0f5e45743b88333004e0ddc04a81e303aa025c01e83a3243e0d7a068c239059e01d2019c025005a1dc4199801909e200ca057c12709ea0f22016c0250ee20ccc013802d0736576c9b58356805b006c03a80af004a1dc404a801b00ea049c0b98333022a4574013921f2cce13bc3d787ad005a3134095810b14a20342057c239059d025e0d1960e812b006c08e8074805b009400d802d0666009c03a8127086a1dc490f80e304a50106a4c81d5007a025a016c7af22ba1dc4199802704a208f430d851b0a761d8c08a810306be041c1d1960e803700943b88027003600b41cd95e122a21214aed949d03320884090826726d500b63d68025003607dc00d802d00820094069814d0f5e09d41998027012a000412b8121008a04ec0b882112ab6005435281ad0a560a4a04ac025066600b402082d31c71010601680250036010404a914d0472092c0888266812b00b4012801b0682009c06f802500361dc401680af0a8a010404a87af189a0b6c08486ad097e00d40e981ef0469037e0128333005a02bc020857d1c7102be01386a5004a00b40208333042a38e204ac02704e1010600d804103ee0092046c43307790106016801b004a1dc403a8125024243ec19980339c7205ca016c0250036009cb4c802500361dc41998027005a010434f916d0442000413f87dd017e0514296840d045600ca020c02d004a006c3b8802722da1f740a28182805b009400d87710666) (q (ReplayFast.packedGroup 6 0x16c04086eb0112027c31387ad2a52237c2b983ed068e4212035c631260208aa02dc02b01021bac0b4809f0f02237c47287c300b6024419686d1064e01ac75a83cf281212c439583bb2d9101ae46f88a50301016e122805a805702043758169013e11bc042802b0f5a03b40d1402b810a020404f86270f5a03142b9806b089e00ac119824129d20d840ca836708f61874b43929280d7027c37580890bb601ac85040c586620bf2042c0810dd605a404f878111be239c4528877113e02141918306810b091417e408185c20a7408f86270f5a03140408091260a071c100808503220d82042c7710d5e03341f380852d620152040c09f02d2038c1228080818b0a743d6809f02d2038c3138015018a00441228234818b0a743d68627023e085c14481d1013e05a4071878111ca215c46f8829114a1dc40648091260a0bdc09681c7054608040b2802109da0db40be81570ec60d6406080c5079e18341c89395089a1b0ca4884b1052e1c841b781d28193027c0b480e30f02237c45280c885130cec74b839b051108d63c088df114a4c0407a8c9c819308cc120823501910c36a098ce8860b0a94ae788c0853b0a74170c09f01c654a446f88a504660904017835d0a220f3c316860f19c90a7611980e3013e05a43c088df114a090414e8771013e0a8c265860d0c5a0f3c0c5429d848212141b08113867e044c14e408985c200b404442e183ee0222147c769175d0a160a6813b061e0a8c8b687268113022403680890c4e1a9212cc4bf169a2d445a5876904b21e0210dc77529520d5c33d81490ca502ae5a48b51028e2d2a044c0ab0f62189c34e80270112086c055415182a252a210dd77f017715bc10d40ab8112009c04f80ab076202ec5008a0b140a15ec1ec82850d32283c30790c927650a160138a0107b2027c313869d142609cc25e85f72742126436e88550b6210dc1fb8a152ade55a205dc2850176022210fc877055d02ee3bb8334815702ac0448027017605ac3d986270d3a29941398089015602ec0138a13141628042748241051e087c9c8830d07fa003a10fc9c3297a087a05dc7c90a8220bc9b183e70cc20a8ca3740ab804e027c05583050156022404f80bb0d320df40da82e081df009c1d881b501de32ca170c0270762027c3c088df10ee229414296a105c20dfe63f837b86f60164316878f0e9e183c27d8e0c85c31b5c07a82e0836b1d9c0da437d8f5a02ea1bdc3d9192502ee044814d0c4e02ec34e42e19c46530cb634267829a02ee13994a904820a8a055c0ab0112009c8a48a0b140605ac01386270d3a28542d3809f004e280405d8266815702243bb8027013e57241198285052202acb50951108ca01bca5e94790762048417092730f5a0c7e12296c68157572404f8a011416280c13394bd063e2852044c02701125dfc04496170156009c04f8a0114160dec50283d906fa1a640b48a0f0f02183c864437d8b4a009c500809f0c4e1a74509877504e617dc9d086dd11be061c3c080290e8e13921bdc579037b090411982ca817729947c84089837a02ac31383770632101c31381bd01560ddc013870906321ebc048809f0d3a1dd413995290176237c04488a5004e504c014431986ee0c643d98739080502ee05d8531029206bc1aa43778122022c08f930504020c64047831b04824e44119828506c20bac0a2882b06a90c663b887ad06321a721a3c70906be09f4233834686bf0d7c1b9c3d907ae324a1afcc7f0b5632021a3c3d7190106f619b81bc863309cc19a4217823e1f3a0dec6270d3a1ec40138319013e06f4384816906e209f410b835e837b0c642b9802702d2027c1b883190c4e1a7418d802702d202ac04f8291068e0cec38d81bd12450dc63c9878f0f1609921a3c70904fa0d1c07784ba863302ac313869d04821ec408f87ad0632009c0718169013e222467443198e5a188c1f8836c8157009c05583190d32284c368977f0367009c5008a0b142a009c4e185a90366027c5328271297a52fcaa7802313990c6601380ab0c4e05ac34e40ed8d9600a2044c1870e061c0415a80c10632022407640ab866e02aa1b1d4ef03b6544a055c6270d3a1ec4055435fae9600a2055c02701561c24313869d0f5a11bc0b4809f0f02237c43b804707050d1e384827d0dae5b1a055c33701550c0e05f83032a3d0d0613991cb29e60cf42a3433989d6110c1ae837e866f09cc3ba833588ca0d82114c2452b92038cb6340ab8c4e1a743d886270d3a009c0b480e30f5a0a14013809f04820a444448029066a1cb4055822925c10cd6119836106ba05140b8835505c249ca199c3a3094d0cc636b8ca2865f5b1c980957a865b335465f825919610c9e0b486eb0f02237c45293010e29099637581d683034c04656405b82d2027c375878111ce227c47287c311be21dc452805b030203bc9808c9c830308b4649818104c90c8e23786eb0d961b4465f8cd5158e00a4658912903f60f3c2fc92d1096244bc665431f87365272183d3012af61bc4b634305940a280c0a38a0a85fb55040b486eb0ef65b1a156c021067a09acb3340c98c4e18b4318860f0da20322152c785199907f66e086270caa07f413e4269854a1afa008c44f00221ecc134840903220ab428d41178466090408b836082df05b40b79304832f25443ae819682b313ac1d3844f25ca) (ReplayFast.packedGroup 6 0x214ae496c6810b047c042408984a608d4aeb408584a61e0403d83cf0f5a26f415281b6810700ac04f86270eea095423086990f5a072c042407ba29e237a020c07b013e00ac041811f01c61dd4313825508c209cc232804114ca58fc70e831e810756ec114407b8056189c2f5809f02d2038c3c088df114a08d4043404f800a009c147402b805600b40fb802a80971dd40474043a3de499c07284828057010c015977e8087010c01589d90096090413982a302a20d82025c02b141628042b3809f141e183c8b088df114a012c0158a01141e282c2b3916111be229430789d9013e01ec027862c80f7010c0158a01141e282c2b3916111be22943418a03013e27644e1807b14261eb408c84e90ece183c12088890c5a00a41e782bf285e0d8415180f7038a269c1a9808c80f716a42b3916111ce227c25e81fb0bf1013e1e78116808700acbbf802b13b2022404f8a0b00861dd4156816b14261b442bc8a0103661ecc06d80290c22090431595af059622ac3a38a0510fa16e2021c02b2c6a022404f8a0f0c1e4ecc46f88a51402010c025ca0507b218b2021ca0b141e58d4500857913b2102c84983f9037a083c4e6901e8057022404f86270056013c03d814d009615bc5a38083169615941ec9085008602ce0688176810714fc195827500dd012e027806d009e027c5a88089005601ec5a3856701062d2c2d2831116ae02ac3138b5b0096116c19280b304ee0062059c09f16a22d1c2b38083169616941888b570c4e02cc30f804b2e8214ac29782d706924e4a059cb4701062d2c1ec8b510b4a159c0a6809f0c4e42141a88485297a0b945ab861f009654fc000813502ed020e274844300dd01ee027806d009e2d343b4802b0112027c03d8b470abe020c0528b4b07b208543c781fe814b1dd42b8808f892a57b413a849281072d1c2af87691692091407a407b809e2d445a6802b0eea022404f8b5b01062d5c03d8328810b038c029d52911be2294186404f866e00ae015807100561ec40158053029a15bc0bc809f0c4e013c8a482070f5e5b6414080652a4a172c060826f016e544448683f722060fcc925822f0d8e48d4a1080c919ca1d9c325815f0109013e01580530696027c08e8315011e1ebc15280c9014a33943b380b322c2237c4528877009e0aba059c1750aca5544658408f8696047418a856f0b6a053404f824528f2056c00096a10e4e52f4b5d85c9054a1a82029c02b0f6200ac029809f0c4e022c38487af011d01ae13783130529014e0b4802b0112027c0358b4d168e157c3c088df10ee2d541fc8a8700fa2d2c1ec805280fb15c4224406b813e01ac384807d011f54a446f88a510ee023a052c3d91965013eba586d129220784306957b09a60c540278028811f05a40438cb303f20f6465f80590f1e5482043cc8f2662322a03ec7af005501ae120802b0466162a02dcc8f191611d413f81e0806f142c2c08512805700dc04f802b2292016c05580911696069404482c30c4e0a140b78b4729d20f6403e405b806e00ac02d831b00d64e44043826f05f65442043c2330482053c11987ad012209040d780a50a3501ae01580372292016c1d8809f0f5a06d403580858f02237c43b88a5046a1b5c1bd406b81de31fa02dc02b006e189c02d87b3029a1ddc1a681d500320cecafe401981220214035801902364c8c72040858166021c08785c480d745241f99409063a48d202dc02b006e45241d882450112027c02d81b50f02237c452806a80b70ec426a862707da053428a809f03aa005402d90851f8641fc042808f21124c2c16280670359023e0ee848b285604fa042c4bd0459016e3138373002900de01b806d006e00ac02d862716b64d8c0a68777292e53a4a3c80c50a7200041d4405b813e02ac2b68284806f00ac3bb8089013e00dc02d808506361eb404796a10356097c13780d50e821b740648ce50ece0a0c8b0408fa97a027c015936308de053412094f700520d4c015814d0c4e4d8c04287ad00b6090405e808f0dba032c0b880670002058ca88872703e60fdc67283830ece45844578444819700ac0a69273061d03263138382817b1cdc046830e811f188c187851b09e20232042c0850f6502361d596b7017a198a042c02b006e0d3424294bd00b6189c044936308de05343bb809f04825b2400a8085011a023c1f980c500020cd2062c1710422556c1538014811f00540b6873729d2335404781bb1369023e2d8930b01e217c2046c21f1135021601585b506c1016e0159363076100de0159363013e0ec401b87ad036a1e0446f88a510ee0c1c36b837e806f11bc12296c706c61c92015c02b00da00ac5a88b4d0aba05a404f862700b600dc0488259023e525c041808f16ae032c00882f6806f027c0b4802b16a22d342ae805b0f02239c44f88df10ee2294042803702120c8c1974085813e189c0468a870b5206240d14037805600dc5ad40818226146a01bc02b013e05a45a88b4d0aba2d1c3c088df114a00dc1e7862d00b2183c3688ce2806f00ac06594bd0112027c0b48b51169a157402d8b470c4e0b9c13696c908161dc401b91050c4608843cf94f2806f027c074803701e20b745db405b848a08d45a3402b82d2022404f80810dd600ac02d8085018a222401440c586364e4404886eb0f5a1c6c15481af0ae6417c1da9070810b)))) (q (q (ReplayFast.packedGroup 6 0xd2c313801b013e081c3d782812a4a172c060826f2d42185c0288ca2806f00ac1298627002e006c04f865504720e2c1d896c6803713a42b6814d0eee04ec0b94017802e00ac01b804700361b4436c80270f622cfa00dc017004e00dc00d80fd0ab2291a00dc02b002e009c8ae8665013e5b1c01b801722ba009c14f878b009e027c3c088df114a006c31394e9111218ac306804b174a100454c404ba73a0b5400f4047a2ba0014013802b097e011c36c8b40808f027c01580270cca0424b634037876e005a010ccb30f5a32c200bc017005600845a6807f006e011a024c3d9168d011e04f87690f02237c4528b4b168e0f6402c40378db22cb2007c0dd081e4a340074021802e00ac04f8021006e1ebc38481690f02237c43b804b019205a43c088df114a32cc1ec8f1f19c900de010801700361ebc13986270f620e0c04f802b0eea1c24a9488e50f8632cc46f887700962294023939f2692100401481870dba00dc16485bf153500de103802b00961dd4384809f19660f649a48629005218343a784ff030e042c36e8037057a16fc15740378eea061c22793fd2bd614d419e821a8043005c00d802b013e008401b809f00561c240b4878111be21dc02587ad0091012e384878f0db20502024c70902d21e0446f88770096011c02495bb08de2302025cbd1000e320464385a50099012643b80470092012c15e82c71c160132024c877008e22940b4861711821c5478f83d9009232a2025c1970405011e3c58046809307c465940378c4e1ecc00a86270d3a1c240b4878111ca1f0c2b9803300820fe422440218eea09cc01086990f5a5acc04f870900a500863d9802b0e12027c313801514ca185c02494bf00c200a40108ca5196e0f640df40218ed21e0458488e5196232a46138bd4802f005c3d88021169a1da404f8b470abe1e04033801b00562d4401b8b5507f20de45a788e7113e13ac02586cb0db2016a025cb5511be22944ce403780422d445a68769013e1e0446f8887002e00ac03395bb003600dc02586cb0db22d5c09c8bd88097027c3c0804b11bd00de3ba84eb06720cfc0a2959708ca0d6413b87ad02a5008600b87b1004200ac04f80370db22f440348bd917be2f6c37d8bd680d300dc36c86cb004205a404f80e30f02239c44f8067003600ac275805b80522f6c54d866d111d00de0108169013e038c3c088df002e00ac03395bb00f60f3c01b804b8f5a0c1201bc0e3004205a400d802b013e189c97889bd02460584151803706b6096c3b888890446079c674403784d6062a010c0170056019cadd801b013e189c3ba82730d321eb423296b30096029419c85532a52237c2448304802f005c5a68769003600ac04f8627168e1a942af808f014a01f41fc8b54802f00ac033801b00d215c4249826b002e021400d85710926088c113840b0c4e1a74010802b00c2019cadd809f010e02dc01b83cf0a0e016c3b88364806f189c01b83170705016e2b8802b00c2006c04f8631114a233c056805b06aa53cc36086c5089a057428586e102fe061430540b7813e00acadd8061010e144c28683cf29e618c445288cf0f5e02b602d86c10d8a11349254087ad8e182417c8ac30b46331a042c5710056018404f87af25e20f3c111863103ce22a445288e5119e54a402dc0290992016c2af8cbb015a2f5a02dcbd10616016a00bc571092609ac19e80210eea02941a08495067252a418181492aba0ad41118291002e05ec10580d70f5e44941d540178ae2005c0ae847b0c161ebc8d8406980d2038c04f81690f0223943e188df114a00ac043406980ce006c3ba827308ca0ce4071802b2b76027c03095cf00d2235c96e87c3010901a61528a650cf1019e015809f00ce02dc3d880e3169a1da43c088df114a2d4408f8b2d2c761b64b6386310b3a0f3c03440b78036019c015809f016e1ec407181690f02237c452811f017a1b645eb8bd117b62f7c30783f90c5a0de41e789bd17b102f698086312bbe33441e796c7137a219a05bc77504e61a640ce8c4708ca18841e14067823e00ac04f8067016e081c21e91ef039102de5a68b470abe1da4047c78111ca1f0c5a8808d96b258445964067803600ac03380e30056006c033809f011a05a43c088df11ca22943e18087810e00cc030899c811b00ac00d8067011a027c313877508c20184b6395dd2bae58dcb04960d097a0b72033c11f0ae2081c243843d2d22124c289875d00ce04f40e4800304060adc362408d8f1e00ac04f808d282618ac98087450f0223943e18029011e00cc043408f84e21eca046c02b013e22a445288e5119e1e04042c769008332fc10490b517ad00ce6688bdf2c22338a00dc02b013e0104042808d22ba1ec40138415003600cc313866f2d8d0236020808d013e00ac12986270e1209f412e873d03b658dc3d6963e811b010404f802b04a60214384835f0c6222a447287af2a510226ac69692810b00ac04f8085004e457402784bf00362bfc3c096c70532237a042c02b013e02143c995dd0e7a051c13e4085813e07f2020c627008215c4042812517e2144a042c0410056189c12a80830ae20aac285851325e21d841ae8221044653cc1d482610292153c3d8850b0eba1d64042869d052a06a48ea408586061922041c207023e173421e4041876e00ac1298041013e038c04181690112) (q (ReplayFast.packedGroup 6 0x1b74ad08c9d014e325202cca03096a016200dc0630f661a6c03882370492146c05c80412b76027c2b38a790f02237c182878f291e59c450a835d003605140f58355000205c40fa964509b901c6063857900d5018e00b8cde80831dd434a80410eea4ca434a85c3008a5b4201dc4eb0ee2186c265803b0545010613985c28037092411b835d005e1a4c262400f80362d44031801b002e003c5058ccf008e4d8c179834d19ad003e031878b0f1e1e4c00d8017199e01c403b846f05e6118c03e80e3013e1c5c0b4956b04ca23943e1803301c605a4ab588e50f8622c42b98017199e027c38b804117b60fe413c830b001e00a203bc0710ee2005c00d8ccf1416018c0288069810e5722007c61b0b36007c227806920ae432c20d800f08fd018e00d8b510036005c04f8a0b00c6012c6678bdb008e334466b807903aa31d415c878703ca1b7436f8c530051018eaee809f002e038c6678cb717b61da436a956b25ba23943c2878700ee335c3e18cc318ea186c3b885bf06760e6c3b186dd00d2052a028c3e5011d011e13982490655006e38b8017003601442d285a7013e159c4ec8b4b16922d4c28e80471699014600d89d92c7601445a68b2d16b601e403187871689018e36a8567013e0152028c567013e1c5c023c7690f0223943e1808c803701ec3c7859d0b5216942d3856700c6006c0408085140a11bc0a6804b03aa014402340858eee0214ae48a03010f08dc1248066810b14744db89c3025208dc0f48a08810332cc04280812b91021628e8a148037005c506801b1955018e04f85a70b4a0214043877100c6572450182370492019c1b887691c0d019e08f802f06da143415182d880c7021404e807d0ace027c2d2878f097a05a4656878111ca1f0c391872b00c61b7403380692c2230b204ec06b07ca15e4047c23704920d741b640878ace027ca9488e50f8658445f240858b4a005c042952b19561dc42304085802e159c04f952911ca1f0cb088c5081034524501407f87ca08dc0c5407d8d2e0eb203dc01700e201ec36a86c917ba00a403e853d098901f636480290ace027c25e827102d21e04473889f0bf2027c2b3878111ca1f0c00b86d517ba12f436a871700820f0407c973f00f901ee0388567013e12f403d807f0e861d9c04095df00a9020653295ef0c2e5d0a03fc567013e12f4106407b80e2159c04f801726fe283403d807903aa012c00d82b9010215fc03f4081802e283403c8567013e33643b3834d04a101ee00b937f0ee2159c04f807b14ca09c403fd4bf00a901ee9bf8567097a336403d916111ce227c0e7407d8c362404a05843b2be62f6202ac4bd00aa4bb203dc71700161a749768ed11d8203ac04e82f480e31c5c3d9406b8a0a5cd2034c61b2815019e18584468073186c01c84f30989018631c80450285016e1f482a280b3275c2fc40578902135202ac3c12a9d014e04883190872424a027c69d001641fa026c24105461dc42758054809301243b882a30466146c040802f028a223c3d0835880930cec1cd92da8073223ca05801f127606e40f6836a806f012c274856d047e16d401c402b823e4c14100809106ee1ecc18d8241272208cc17582cb02de01ac2e282c101aa4e52012c44d046100868938cb2802f005c01680172efe005c50580210056027c4f495bb2c9e1b644e185a92d8d008600b8a0b005613e44f486d9004228243c2859d11e621f401b8a05004a280201bc02b002e27a450580211412167436c84f9013e0454b6340218056005c4f486d909f2282c04f8021140a12442d2804c804300ac00b84f90042282c04f80371406169c13d403789de00ac4f486d9013e4b9408a8a1508c64aa419281e913fe10ec01484430c220a6c50794fd0d69008600b802b013e008450589c30b52083cadd96350c4a281c4f487690db24b742bc8ebc8043005c505802b013e00840508617006e0124502404da9d6060a024c9ff140e27a43c3876905b500de00b8a0b0056027c27c8a0713d21b6401b8a090f0a16740114037802e282c010802b09f227a4b1a809f140e1da43c088df11c200dc50189d90ee20ab427592e50af20b2a01bc6d90b4e015c1e98a0908c627fa010ca15002f005c01586270042034c013832080430084038802116a2189c0158017003600845a585a50ac6027cb1d8b2d0db201240c140218c4e00ac00b801b013e00dcadd802106961ebc18a87b100c2014c3138cb30aca0e0a010c0370c4e00ac00b801b08de56ec04f83b1009a005402780210f5a0182010c2cf0041013e3bb834d28f609cc53284650666066a026c3b108de56ec02986d917c900de00b86270056013401b80610db200ac3d68be4809b012c2b782072db2019412d4037802e189c015801b006e012c1d8804d029a027c02c81d5002a013c01083d9273e060c46f861727662994aef40218e7a2f546548ca70f0a235c3e1961100410166015809f2c7e014e3138cb3059e0e0a026c04b029a01340ea805185e6013e47181e900ca123a026ce1919ad00de313802b002e006c04f803700e202aa01bc02b04a6189c00b801b029a027c02580372b76550412d96c70aa604ea023c04b013e1e4c3c5808903ae13bc3b38e25083e07542e7846325524e5c15c81c0806f00ac3138017003600dc1a58089008d012e19e8286808f05342b781790176) (ReplayFast.packedGroup 6 0x1dd40338572805f031c2b980368033002c5a880210056003c00480070d2a2d1c00c802f1692135401c8b4b0ae6266201cc23b023e1f42017c00f000e008400586950032093c11d802b00120244021940900ae085c10285730a32146a010c02b000e003c004800b005208ec01c802116aa2d342058b4707f2026c5a88b47169212d45ac84d50d0e423a010c09b005e008201cc639049e04ca014c00f0012002c04d86a2803318dc007400980121eb40194009800e003c11d8019001e002430c8007003f093c0a14019801e002430c87750056006400f8028806f146c0a280fb016500ce0058b5a803f15cc00cc00f000e002430c824f098500260158007001e002c00496610ec2093c00f4009800e002c007802b00322d445a386a31b8215cc205800916b212f43d98771006651c40aa976b22d603841714033843a0c5c01084d4801302c405f84db00125dac10e402180b60fa401040198032093c28d82a3028a098c017c7710f6500ae00589d88053003c09380070016093c28d81450a41008628d814508ca59641ac401f8eee0a8c29b851a8033093c017400f8016005c5a9400b800e090c00b8021000e090c014800704860064005800f029a005c04f84d5005645241f68cdd199e322464d8cab003e1b4c1ea81ef009e253427340198016003c00380190057002c007804b00de005c20c8007036233746678c89097a099c66c957311ce227c31985f880331ecc03c81d504ce0d3400c400b8016090c003400b802e002c010c7ad19bd002e0038243002e0a4c0058021002e13546e08573013e00ac3b487810602237c43b8cab1ca6326a015c3ed1cda38ec6e989991c29007e0d384b91b6d002e00b8cdd0042001c00f84d5002e322466781a7066e32e4644869d001633641fc908f2dc64a04975909d0b663312010c0210053005c1494021802e337400b8007003e00846448ccf197212f42ad80290ae60cdc00b8cb9199e32242ad800b00a60fe466c4029802e333c0038091023e00ac1209305038e0a8c0be815710d20bb41698cc48043005c6448ccf1972156c66e84bd004206c42b9802919be299413884e70882180c04f8c2e8053156c34e800b19b242641fc97112125008600b8ccf191232e400f84bd19be1dc4010827308ca0ce404f80288043005c66f8c89199e12f4003801f1972002c010804d00530b7466240218482012200fc0070486003e00b8a0c800f003c01b80070ade0d0c0078007006e02ec2b785b50071001e00787af16b6003c3d8801f01f2003c3d78041003e08dc0078037000e00cc384809f2a5223943e1802100fa05a46598029075e185ca5f92dd0b5600f2014c23704920d9c30d82f104d2163c26282a32d3d0086384952911be21dc15280891182575c39e81e307aa58ca00fc00f0f5e007c02c8be4803f003c01b8041000e00cc384809f2a522394458807d0076008400f802919ca33ac6608279192100ee04f81690076007cb1f819e8077027c0b482a52c7e4b72019c03b0105001e0208037013e003c0198249046e162c3d787092a52237c47287c301f25504add88c100ea001c0f78ca28067010401b809f001e01f40b480470e121ebc5f282df0066016636a8cea806756ec0cf92dd00660a92023c57100d5010600b8293001d00ee08f83e527bd00e6025806f0ade00e4b9196d9040e51e201cc0650a35007e30d844f003e09a412594ab266900debbf800e8067186c05740238c36006e22780e6801f006c0078b468037006c0078c86803700e43d68023008200cc00d4023801e010400d80230072322c3b38c8f17a21b54500807903aa053401d95d7000e145404f88c125ba233c2a983b106a201ac254961b105e452401b8123025e068422b84d518fe02642d882c500e612e40ef82d1018617d437286e72345010601c87710036010413986970b850106007801b008216942d38c7f013a3202020c00f02d2027c0038c8f01c6575c9ac8bd08037006c01cc00f192100ce2d2800f004628049b18c808047003c0238a0080370054007c01b001e33543d68cd70037003c00d80230f5a2d62011c01b0f5a010400d8567013e003c50996370046011c03c803b297e00e402c8cb10b4a07c446b87670f8600ca02cc039142601e4a5f814d013e45242db851d057607340988767119e00ca01dc04b0a7a1302011c01b0046571c00d877100460e6c19d8359026e003c532809f0ace32fc3b4878111ba220447287c311c2010401d8cb1149e0fe40194023801e32fc3b496371426010400d8771013e0164a5f803903e2008c658806900fe092411b80670575016604f8567001e32fc3b4878111be21dc4708a130082006c138861b0b3600ec2b98cb10b4a0854baa83cf021649ec14880e708460b34090403bac6e284c01d80510205010600b800f19ba1eb400dcb5b0036159c04f80630f661a6c05c82370b1a33945f28a150ece01849b1861b08de068c3678ce880731bbc014401b96b61ecc2b3809f00c6010434d80b914f2102cadd801b0ae611bc76a909325ba0164038861b00725d7493d407180e20fe4672407180521b3c5eb40598ace176cb2290a080371ecc0318041013e159c53c878111ce227c47288b10d3608dc05c82490a360a8c038801b2b92062c2a184cb00b20d740a29597031a03cc1aa825f0002432c0b88c5303ea))) (q (q (ReplayFast.packedGroup 5 0x44002803700061ebc3d68001001a00f400280490072013402180530ac6009433e8006804b0014026927b04320f3c00b94432a2e00ba003c4e30ac6001400c80210c2e1a5c0178017000e12f43b39161008e0b749b988df004a00cc085887705da510c1e7806b2bc61312001c7af000200340188005016202fc383804b008a010430d8c5312020bec15980930876114c3d592a30b62146c07d84f10ec604049f4810503ea56e40e3800324f6477c14881770aa6012401c82130099011605f862305524e6c02f939128120114a3b404b817e02c43d6805c80831ebc008806e804b1c1401240318f5e01040028011006e00143b6806d00c2019c46f80310ee200f4024804b00e21b4c04b87d5118101c60028046809701c40258c5a80e31c5c2b086850486577a025c8e50f860eec025406f800a00da018c03100c3001403040318ee20034051801100da00f4002876d0ede01bc03388df11ce21dc443889f006239a427d83cf00e2043465c4071802200146624031800a1db4036806711be21dc3b8800d014600c41e794430099019eab98016806301bc3b8800d01461174353801100da00f4002876f0eca091c3c088df10ee221c0199755225200c403382dd216212cc06c406f800a0122036c76f1b8101ae148927a80d300140274065800a0192033c005009901960008d4880c700140104015a6524364a6740118c4e013c00280490002018c0068013003a00540328039229200cc3d68043097a019c16e85a7009a004402340678ace1da43c088e7113e23943e186d1097a0762032c627002a159c002800100c600342d2814707b201940238033064a0134a21887b10fa22a447387810e8a1eb4a48804280cb1a3c12b4063800a1a2c030c7ad0085016e121802080b3004c01b405780022d82029c00106e9013e00082e8809b0004630404b8da619c2024c00118c5011e0008c5a805b0004006401d805a0062007c00f0039010e0008c6a807b000401e8001004e18fa020c00118ba009c5b1403d96c616945b4403b80022daa01cc00118b900de0008c648067000462f402b805600be0008c58805700042f74029a3c2071a011c35d137900860008b42803f04ac08f8019800227f200bc00118cd00460088158801f064c22792350045002e08f82070391002608f93de80030024000823d001602d4016400ba29a0002004c001000a009c00b8bc4800300043d78032800f16ac07f40018002003c0038009001600ac0a6824d04760182004c001000e003c01486190476007a000c00f0042186400380190c72093c11d800b0eea00ac0048b470b8600040178037020e0fbc03684d4806f) (ReplayFast.packedGroup 4 0x37c880800f0029002e03480208013011c013805680070024001804e80130064009801f00320044009800d003a15c4243800b040e0024045875d077e00fc8f581c30d8a0a3430582b727a5006601b80270075003e150951503321c64184968d069d001e032804c800700b40018007000b0014010861b04921ebc3d68003000a00c4093801b007a012401c80190086005c2b186852ae6237c4738877113e08dc01283cf00d600bc00784bd0bf2146c0fa95e2804b237c43b85630f5a00140219443012a44a40268047064a00ca007c7ad0f5e00f400280490072010c0178033097a394c89582dd008e0f3c007804c803700c4020802d0dfe24040548619000a0004010974f04861a5c12491010432088c06f4007800a000402c4003804a000c00d822500021ebc0088007000a0a2c12d800d0c36018c01882ef098a0a8417f839f0f3e03ec3b185732dee059ca52960e804b00c43d78001001a000c00880070036010430d806304920094262401b8006063c03184c50081001e0068005056200da001c0050f5e004401b80030f5e000400680310c36001c00d80310f5e00040018007001a186c03184c504920644012c0fb2625001e006861b000a090c127823b05e20da43ce85cf068a314c48080cf01f600a2001c0050006016c02040038f5e)) (q (ReplayFast.packedGroup 2 0x1c2b38048800f001c0018005800a013a003c0030016001c028801c800f002c001823704860044034800f005613540888009003a01243e084bd00aa1e1476880070c6e008a004c0490b4e0022008c0690085003e034802b0d22010c001803500d200ac344800b002e08dc12182490c365c6c37986590a36) (ReplayFast.packedGroup 1 0x2000c3d6804e800700340058003000e001411b82490b160072003c0690056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43559 : (runProg 6 (evenMask 217) (s43559,get4 s43559 0) p43559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h69 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s43559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7463,(R u1 Z4 1)⟩,⟨Z785,(R (R (R Z4787 u12 12) u26 26) u100 100),Z785,Z785⟩,⟨Z1790,Z5228,Z1790,Z1790⟩,⟨Z2489,(R Z5702 u100 100),Z2489,Z2489⟩⟩,⟨⟨Z270,Z3716,Z7811,Z270⟩,⟨(R u82 Z997 82),(R (R Z4900 u12 12) u63 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5353 u26 26) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u60 Z2668 60),Z5820,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u65 Z427 65),Z3955,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z5005,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u58 58),(R (R Z5445 u27 27) u100 100),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2863,Z6893,Z2863,Z2863⟩⟩,⟨⟨Z615,(R Z4485 u100 100),Z615,Z615⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5111 u20 20),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2310,Z5539,Z2310,Z2310⟩,⟨(R (R u60 (R Z3092 u58 58) 60) u64 64),Z7123,(R (R u60 (R Z3092 u58 58) 60) u64 64),(R (R u60 (R Z3092 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,Z7485,(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z4805 u12 12) u27 27),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1828,Z5265,Z1828,Z1828⟩,⟨(R u121 Z2548 121),Z5733,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3763,Z7849,(R u7 Z308 7)⟩,⟨Z1044,(R Z4925 u100 100),Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R Z5370 u26 26),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z5859 u63 63),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z480,Z4102,Z480,Z480⟩,⟨(R Z1229 u96 96),Z5039,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2207,(R (R Z5463 u27 27) u63 63),Z2207,Z2207⟩,⟨Z2897,Z6926,Z2897,Z2897⟩⟩,⟨⟨(R Z650 u69 69),Z4594,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1597,(R Z5149 u20 20),Z1597,Z1597⟩,⟨(R u62 Z2356 62),Z5573,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u128 Z3247 128),Z7198,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3620,Z7683,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z902 82),(R (R Z4845 u12 12) u100 100),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1885,Z5288,Z1885,Z1885⟩,⟨Z2623,Z5758,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3818,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1075 u69 69),(R Z4946 u26 26),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2052,(R (R Z5389 u26 26) u63 63),Z2052,Z2052⟩,⟨(R (R Z2767 u118 118) u125 125),Z6527,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4258 u26 26),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1279 121),(R (R Z5072 u20 20) u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R Z5481 u27 27),Z2233,Z2233⟩,⟨(R Z2927 u118 118),Z6990,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4734 u12 12),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5179 u20 20),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2428,(R Z5663 u100 100),Z2428,Z2428⟩,⟨Z3328,Z7267,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3672,Z7729,(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4873 u12 12),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1928,(R (R Z5319 u26 26) u27 27),Z1928,Z1928⟩,⟨Z2649,Z5783,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z365 71),Z3860,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z4967 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5408 u26 26),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2828,Z6859,Z2828,Z2828⟩⟩,⟨⟨Z576,(R Z4326 u27 27),Z576,Z576⟩,⟨Z1447,(R (R Z5091 u20 20) u27 27),Z1447,Z1447⟩,⟨Z2253,(R (R Z5502 u27 27) u63 63),Z2253,Z2253⟩,⟨(R u121 Z2963 121),Z7057,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4761 u12 12) u20 20),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,(R Z5204 u26 26),Z1732,Z1732⟩,⟨Z2451,(R Z5682 u100 100),Z2451,Z2451⟩,⟨Z3390,Z7390,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3472,Z7467,(R u1 Z12 1)⟩,⟨Z799,(R (R Z4791 u12 12) u26 26),Z799,Z799⟩,⟨(R (R Z1814 u97 97) u100 100),Z5232,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u128 Z2500 128),Z5709,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z289,Z3737,Z7815,Z289⟩,⟨Z1003,(R (R Z4906 u20 20) u27 27),Z1003,Z1003⟩,⟨(R u7 Z1984 7),(R (R Z5357 u26 26) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u60 Z2674 60),(R Z5831 u63 63),(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨Z436,(R (R Z3990 u12 12) u27 27),Z436,Z436⟩,⟨(R u32 Z1191 32),Z5015,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2177,(R (R Z5449 u27 27) u100 100),Z2177,Z2177⟩,⟨Z2868,Z6897,Z2868,Z2868⟩⟩,⟨⟨Z626,(R Z4495 u100 100),Z626,Z626⟩,⟨(R u62 Z1510 62),(R (R Z5129 u20 20) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2320,Z5545,Z2320,Z2320⟩,⟨(R u62 Z3181 62),Z7145,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7628,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z4809 u12 12) u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,Z5270,Z1832,Z1832⟩,⟨(R Z2581 u58 58),Z5739,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3780,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,Z4931,Z1053,Z1053⟩,⟨(R u71 Z2021 71),(R Z5375 u26 26),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2723,Z6067,Z2723,Z2723⟩⟩,⟨⟨Z484,(R Z4150 u20 20),Z484,Z484⟩,⟨(R Z1233 u96 96),Z5048,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2216,(R Z5467 u27 27),Z2216,Z2216⟩,⟨(R Z2903 u64 64),Z6941,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z654,Z4610,Z654,Z654⟩,⟨(R Z1602 u96 96),(R (R Z5156 u20 20) u63 63),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u62 Z2364 62),Z5578,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3257,Z7237,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,Z7701,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z906 82),(R Z4853 u12 12),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1897,(R Z5297 u63 63),Z1897,Z1897⟩,⟨Z2633,Z5764,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z337 7),Z3823,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1098 u18 18),(R (R Z4951 u26 26) u63 63),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2058,(R Z5393 u26 26),Z2058,Z2058⟩,⟨(R u62 Z2774 62),Z6619,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z525,(R Z4282 u26 26),Z525,Z525⟩,⟨Z1378,(R (R Z5077 u20 20) u26 26),Z1378,Z1378⟩,⟨Z2237,(R (R Z5487 u27 27) u63 63),Z2237,Z2237⟩,⟨(R u57 Z2941 57),Z7014,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4739 u12 12) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1669 1),(R (R Z5186 u20 20) u63 63),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2433,(R Z5667 u100 100),Z2433,Z2433⟩,⟨Z3353,Z7277,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3679,Z7777,(R Z189 u100 100)⟩,⟨(R Z943 u27 27),(R (R Z4882 u12 12) u63 63),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1937,(R (R Z5323 u26 26) u27 27),Z1937,Z1937⟩,⟨Z2656,Z5790,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z369 71),Z3866,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),Z4975,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R (R Z5414 u26 26) u63 63),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2847 u63 63),Z6867,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z583,(R Z4342 u27 27),Z583,Z583⟩,⟨Z1464,(R (R Z5095 u20 20) u27 27),Z1464,Z1464⟩,⟨(R Z2264 u12 12),(R Z5521 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u60 (R u57 Z3021 57) 60),Z7066,(R u60 (R u57 Z3021 57) 60),(R u60 (R u57 Z3021 57) 60)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4768 u12 12) u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,(R (R Z5210 u27 27) u100 100),Z1757,Z1757⟩,⟨Z2459,(R Z5687 u100 100),Z2459,Z2459⟩,⟨Z3424,Z7435,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,Z7472,(R u1 Z16 1)⟩,⟨(R Z808 u96 96),(R (R Z4795 u12 12) u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1820,(R Z5250 u100 100),Z1820,Z1820⟩,⟨(R u57 Z2512 57),Z5714,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z293,Z3750,Z7826,Z293⟩,⟨(R u82 Z1012 82),(R Z4911 u20 20),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u7 Z1992 7),(R (R (R Z5362 u26 26) u63 63) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u60 Z2683 60),(R Z5842 u63 63),(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨Z469,(R (R Z4046 u12 12) u63 63),Z469,Z469⟩,⟨(R Z1205 u20 20),Z5022,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5454 u27 27),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z2875,Z6902,Z2875,Z2875⟩⟩,⟨⟨Z632,Z4535,Z632,Z632⟩,⟨Z1553,(R (R Z5134 u20 20) u100 100),Z1553,Z1553⟩,⟨Z2339,Z5556,Z2339,Z2339⟩,⟨(R u62 Z3192 62),Z7158,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z7638,(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z4819 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R Z5276 u63 63),Z1836,Z1836⟩,⟨(R (R Z2586 u18 18) u58 58),(R Z5746 u63 63),(R (R Z2586 u18 18) u58 58),(R (R Z2586 u18 18) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3789,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,(R (R Z4937 u26 26) u27 27),Z1060,Z1060⟩,⟨Z2030,(R Z5379 u26 26),Z2030,Z2030⟩,⟨Z2741,Z6099,Z2741,Z2741⟩⟩,⟨⟨Z488,(R Z4179 u20 20),Z488,Z488⟩,⟨(R u57 Z1254 57),(R Z5059 u20 20),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2221,(R (R Z5472 u27 27) u63 63),Z2221,Z2221⟩,⟨Z2911,Z6945,Z2911,Z2911⟩⟩,⟨⟨Z675,(R Z4646 u63 63),Z675,Z675⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5165 u20 20),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2401,(R Z5654 u100 100),Z2401,Z2401⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7243,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3649,Z7708,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z910 82),(R Z4861 u12 12),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1911,(R Z5302 u63 63),Z1911,Z1911⟩,⟨Z2640,Z5770,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z341 7),Z3829,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u82 Z1103 82),(R Z4956 u27 27),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2072,(R Z5398 u26 26),Z2072,Z2072⟩,⟨(R u62 Z2783 62),Z6683,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z535,(R Z4295 u26 26),Z535,Z535⟩,⟨Z1386,(R (R Z5081 u20 20) u26 26),Z1386,Z1386⟩,⟨Z2241,(R Z5491 u27 27),Z2241,Z2241⟩,⟨(R u57 Z2946 57),Z7023,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4744 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1718,(R (R Z5196 u26 26) u100 100),Z1718,Z1718⟩,⟨Z2440,(R Z5673 u100 100),Z2440,Z2440⟩,⟨Z3372,Z7286,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3694,Z7792,(R u7 (R u1 Z195 1) 7)⟩,⟨Z950,(R (R Z4888 u12 12) u63 63),Z950,Z950⟩,⟨Z1950,(R Z5330 u26 26),Z1950,Z1950⟩,⟨Z2660,Z5799,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z4994 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R Z5421 u27 27),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2851 u63 63),Z6879,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4366 u27 27) u63 63),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1472,(R (R Z5099 u20 20) u27 27),Z1472,Z1472⟩,⟨Z2281,(R Z5525 u100 100),Z2281,Z2281⟩,⟨(R u121 Z3057 121),Z7080,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4775 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1761 u97 97) u100 100),(R Z5214 u27 27),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R Z2475 u64 64),(R (R Z5692 u63 63) u100 100),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3430,Z7443,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7481,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4801 u12 12) u27 27) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,(R (R Z5257 u63 63) u100 100),Z1824,Z1824⟩,⟨(R u121 Z2535 121),Z5725,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3758,Z7844,(R Z298 u69 69)⟩,⟨Z1025,(R Z4917 u20 20),Z1025,Z1025⟩,⟨(R u7 Z1997 7),(R Z5366 u26 26),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2699,Z5853,Z2699,Z2699⟩⟩,⟨⟨Z476,(R Z4074 u100 100),Z476,Z476⟩,⟨Z1220,(R Z5035 u63 63),Z1220,Z1220⟩,⟨Z2196,(R Z5458 u27 27),Z2196,Z2196⟩,⟨Z2884,Z6911,Z2884,Z2884⟩⟩,⟨⟨Z644,Z4571,Z644,Z644⟩,⟨Z1591,(R Z5140 u20 20),Z1591,Z1591⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5565 u63 63),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u128 Z3243 128),Z7191,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z7669,(R u65 Z65 65)⟩,⟨(R u82 Z895 82),(R (R Z4840 u12 12) u100 100),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1844,Z5282,Z1844,Z1844⟩,⟨(R (R Z2607 u118 118) u122 122),Z5754,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z3803,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1070 u69 69),(R Z4942 u26 26),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2044,(R Z5384 u26 26),Z2044,Z2044⟩,⟨Z2758,Z6319,Z2758,Z2758⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4218,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u121 Z1271 121),(R Z5066 u20 20),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,(R Z5476 u27 27),Z2226,Z2226⟩,⟨(R u128 Z2921 128),Z6984,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z679,Z4699,Z679,Z679⟩,⟨(R u32 Z1614 32),(R (R Z5171 u20 20) u63 63),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2423,(R Z5658 u100 100),Z2423,Z2423⟩,⟨Z3319,Z7257,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z7717,Z141⟩,⟨(R u82 Z914 82),(R (R Z4867 u12 12) u63 63),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z5315 u26 26) u27 27) u100 100),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2645,Z5776,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z361 71),Z3835,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4960 u27 27),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2079 u100 100),(R Z5403 u26 26),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 Z2790 62),Z6703,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z544,(R Z4302 u26 26),Z544,Z544⟩,⟨(R Z1390 u92 92),(R (R Z5085 u20 20) u26 26),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u60 Z2245 60),(R Z5496 u27 27),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u121 Z2956 121),Z7031,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4752 u12 12) u20 20) u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5200 u26 26),Z1726,Z1726⟩,⟨Z2446,(R Z5677 u100 100),Z2446,Z2446⟩,⟨Z3384,Z7302,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z247,Z3710,Z7802,Z247⟩,⟨Z964,(R (R Z4893 u12 12) u63 63),Z964,Z964⟩,⟨Z1963,(R Z5336 u26 26),Z1963,Z1963⟩,⟨Z2664,Z5807,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z418 65),Z3879,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z4998 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2147,(R Z5427 u27 27),Z2147,Z2147⟩,⟨Z2855,Z6888,Z2855,Z2855⟩⟩,⟨⟨(R Z597 u92 92),(R Z4473 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1490,(R Z5105 u20 20),Z1490,Z1490⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5529 u100 100),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R Z3069 u124 124),Z7117,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z773,(R Z4781 u12 12),Z773,Z773⟩,⟨Z1773,(R Z5219 u27 27),Z1773,Z1773⟩,⟨(R Z2480 u64 64),(R (R Z5697 u63 63) u100 100),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3447,Z7457,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7464,(R u1 Z5 1)⟩,⟨Z788,(R (R Z4788 u12 12) u26 26),Z788,Z788⟩,⟨Z1791,Z5229,Z1791,Z1791⟩,⟨(R u128 Z2497 128),(R (R Z5704 u63 63) u100 100),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z286,Z3729,Z7812,Z286⟩,⟨(R u82 Z999 82),(R (R Z4902 u12 12) u63 63),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5354 u26 26) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2669,(R Z5822 u63 63),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3978 u12 12) u20 20),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5011 u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2162 u58 58),(R (R Z5446 u27 27) u100 100),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2864,Z6894,Z2864,Z2864⟩⟩,⟨⟨Z618,(R Z4489 u100 100),Z618,Z618⟩,⟨(R Z1499 u125 125),(R Z5112 u20 20),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2316,Z5542,Z2316,Z2316⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7124,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3546,Z7486,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z4806 u12 12) u27 27),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1829,(R Z5267 u63 63),Z1829,Z1829⟩,⟨(R u121 Z2551 121),Z5734,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3775,Z7851,(R u7 Z309 7)⟩,⟨Z1046,Z4926,Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R (R Z5372 u26 26) u63 63),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z5867 u63 63),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z481,Z4103,Z481,Z481⟩,⟨(R Z1230 u96 96),(R Z5041 u63 63),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2210,(R Z5464 u27 27),Z2210,Z2210⟩,⟨(R Z2899 u64 64),Z6935,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z651 u69 69),Z4595,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1598,(R Z5150 u20 20),Z1598,Z1598⟩,⟨(R u62 Z2358 62),Z5574,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3254,Z7200,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7684,(R u65 Z70 65)⟩,⟨(R u82 Z903 82),(R (R Z4846 u12 12) u100 100),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1893,Z5289,Z1893,Z1893⟩,⟨Z2629,(R Z5760 u63 63),Z2629,Z2629⟩⟩,⟨⟨Z334,Z3820,Z334,Z334⟩,⟨Z1076,(R Z4947 u26 26),Z1076,Z1076⟩,⟨Z2053,(R Z5390 u26 26),Z2053,Z2053⟩,⟨(R (R Z2769 u118 118) u125 125),Z6587,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z520,(R (R Z4266 u26 26) u100 100),Z520,Z520⟩,⟨(R u121 Z1280 121),(R (R (R Z5073 u20 20) u26 26) u27 27),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,(R Z5482 u27 27),Z2234,Z2234⟩,⟨(R u57 Z2938 57),Z6991,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4735 u12 12) u26 26),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5180 u20 20),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2429,(R Z5664 u100 100),Z2429,Z2429⟩,⟨Z3335,Z7270,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3674,Z7769,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z940 u20 20),(R (R Z4875 u12 12) u63 63),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1929,(R (R Z5320 u26 26) u27 27),Z1929,Z1929⟩,⟨Z2651,(R Z5785 u63 63),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z366 71),Z3861,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z4971,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5409 u26 26),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2829,Z6861,Z2829,Z2829⟩⟩,⟨⟨Z577,(R Z4330 u27 27),Z577,Z577⟩,⟨Z1450,(R (R Z5092 u20 20) u27 27),Z1450,Z1450⟩,⟨(R u60 Z2254 60),(R Z5503 u27 27),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7059,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4762 u12 12) u20 20),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1735,(R Z5205 u26 26),Z1735,Z1735⟩,⟨Z2452,(R Z5683 u100 100),Z2452,Z2452⟩,⟨Z3415,Z7392,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,Z7469,(R u1 Z13 1)⟩,⟨Z802,(R (R Z4792 u12 12) u26 26),Z802,Z802⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5247 u100 100),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2502 u110 110),Z5710,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z290,Z3738,Z7817,Z290⟩,⟨Z1006,(R Z4907 u20 20),Z1006,Z1006⟩,⟨(R u7 Z1986 7),(R (R Z5358 u26 26) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u60 Z2677 60),Z5832,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨Z440,(R (R Z4002 u12 12) u100 100),Z440,Z440⟩,⟨(R u32 Z1197 32),Z5016,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5450 u27 27) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2872,Z6898,Z2872,Z2872⟩⟩,⟨⟨Z628,(R Z4499 u100 100),Z628,Z628⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5130 u20 20) u100 100),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2332,Z5547,Z2332,Z2332⟩,⟨(R u62 Z3182 62),Z7151,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,Z7634,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z4810 u12 12) u27 27),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z5271,Z1833,Z1833⟩,⟨(R (R Z2582 u18 18) u58 58),Z5740,(R (R Z2582 u18 18) u58 58),(R (R Z2582 u18 18) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3782,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z4932,Z1054,Z1054⟩,⟨(R u71 Z2022 71),(R Z5376 u26 26),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2729,Z6071,Z2729,Z2729⟩⟩,⟨⟨Z485,(R Z4154 u20 20),Z485,Z485⟩,⟨(R Z1234 u96 96),(R Z5050 u63 63),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2217,(R Z5468 u27 27),Z2217,Z2217⟩,⟨(R Z2904 u64 64),Z6942,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z656,(R Z4618 u63 63),Z656,Z656⟩,⟨(R Z1603 u96 96),(R Z5158 u20 20),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u62 Z2365 62),Z5581,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3263 u125 125),Z7239,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,Z7704,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z907 82),(R (R Z4858 u12 12) u63 63),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1899,Z5298,Z1899,Z1899⟩,⟨Z2634,(R Z5767 u63 63),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z338 7),Z3824,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1100,(R Z4952 u27 27),Z1100,Z1100⟩,⟨Z2059,(R Z5394 u26 26),Z2059,Z2059⟩,⟨(R u62 Z2777 62),Z6639,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z526,(R Z4286 u26 26),Z526,Z526⟩,⟨Z1381,(R (R Z5078 u20 20) u26 26),Z1381,Z1381⟩,⟨Z2238,(R Z5488 u27 27),Z2238,Z2238⟩,⟨(R u57 Z2942 57),Z7015,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z705,(R Z4741 u12 12),Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5187 u20 20),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,(R Z5668 u100 100),Z2434,Z2434⟩,⟨Z3355,Z7278,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3689,Z7778,(R Z190 u100 100)⟩,⟨Z945,(R Z4883 u12 12),Z945,Z945⟩,⟨Z1945,(R (R Z5324 u26 26) u27 27),Z1945,Z1945⟩,⟨Z2657,(R Z5795 u63 63),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),Z3868,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z4991 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R (R Z5416 u26 26) u63 63),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2848,Z6874,Z2848,Z2848⟩⟩,⟨⟨Z585,(R Z4346 u27 27),Z585,Z585⟩,⟨Z1469,(R (R Z5096 u20 20) u27 27),Z1469,Z1469⟩,⟨Z2269,(R Z5522 u100 100),Z2269,Z2269⟩,⟨(R u57 Z3032 57),Z7074,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4769 u12 12) u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R Z5211 u27 27),Z1758,Z1758⟩,⟨Z2461,(R Z5688 u100 100),Z2461,Z2461⟩,⟨Z3425,Z7436,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,Z7473,(R u1 Z17 1)⟩,⟨(R Z809 u96 96),(R (R Z4796 u12 12) u26 26),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1821,(R Z5252 u100 100),Z1821,Z1821⟩,⟨(R u57 Z2518 57),(R Z5716 u63 63),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z294 u69 69),Z3754,Z7828,(R Z294 u69 69)⟩,⟨Z1015,(R Z4913 u20 20),Z1015,Z1015⟩,⟨(R u7 Z1993 7),(R Z5363 u26 26),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2689 u20 20),(R Z5846 u63 63),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z470,(R Z4050 u20 20),Z470,Z470⟩,⟨Z1209,Z5026,Z1209,Z1209⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5455 u27 27),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z2876,Z6906,Z2876,Z2876⟩⟩,⟨⟨Z635,Z4543,Z635,Z635⟩,⟨(R u32 Z1555 32),(R (R Z5135 u20 20) u100 100),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5559,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u62 Z3193 62),Z7166,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,Z7639,(R u65 Z62 65)⟩,⟨(R u82 Z891 82),(R Z4822 u12 12),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1837,Z5277,Z1837,Z1837⟩,⟨Z2589,Z5747,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z322 71),Z3795,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,(R Z4938 u26 26),Z1062,Z1062⟩,⟨Z2038,(R (R Z5381 u26 26) u63 63),Z2038,Z2038⟩,⟨Z2743,Z6219,Z2743,Z2743⟩⟩,⟨⟨Z490,(R (R Z4187 u20 20) u63 63),Z490,Z490⟩,⟨(R u121 Z1265 121),(R Z5062 u20 20),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,(R Z5473 u27 27),Z2222,Z2222⟩,⟨(R u128 Z2912 128),Z6971,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z676,Z4655,Z676,Z676⟩,⟨(R u32 Z1608 32),(R Z5167 u20 20),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2402,(R Z5655 u100 100),Z2402,Z2402⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),Z7244,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,Z7710,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z911 82),(R Z4862 u12 12),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5307,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2642,Z5771,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z342 7),Z3830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,(R Z4957 u27 27),Z1105,Z1105⟩,⟨Z2076,(R Z5399 u26 26),Z2076,Z2076⟩,⟨(R u62 Z2786 62),Z6691,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z538,(R Z4297 u26 26),Z538,Z538⟩,⟨Z1387,(R (R Z5082 u20 20) u26 26),Z1387,Z1387⟩,⟨Z2242,(R (R Z5493 u27 27) u63 63),Z2242,Z2242⟩,⟨(R u57 Z2947 57),Z7028,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4745 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R Z5197 u26 26),Z1720,Z1720⟩,⟨Z2441,(R Z5674 u100 100),Z2441,Z2441⟩,⟨Z3373,Z7287,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3696,Z7798,(R u7 (R u1 Z205 1) 7)⟩,⟨Z952,(R Z4889 u12 12),Z952,Z952⟩,⟨Z1951,(R Z5332 u26 26),Z1951,Z1951⟩,⟨Z2661,Z5802,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z4995 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z5423 u27 27),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2852,Z6884,Z2852,Z2852⟩⟩,⟨⟨Z594,Z4403,Z594,Z594⟩,⟨Z1484,(R (R (R Z5101 u20 20) u27 27) u63 63),Z1484,Z1484⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5526 u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u121 Z3058 121),Z7081,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4776 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z5215 u27 27),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2477 u64 64),(R Z5693 u100 100),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3443,Z7453,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7482,(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z4802 u12 12) u27 27),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,Z5261,Z1825,Z1825⟩,⟨(R u121 Z2538 121),Z5729,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3759,Z7845,(R u7 Z304 7)⟩,⟨Z1032,(R Z4921 u26 26),Z1032,Z1032⟩,⟨(R u71 Z2007 71),(R Z5367 u26 26),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2705,Z5854,Z2705,Z2705⟩⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,⟨Z1221,Z5036,Z1221,Z1221⟩,⟨Z2198,(R Z5459 u27 27),Z2198,Z2198⟩,⟨Z2885,Z6912,Z2885,Z2885⟩⟩,⟨⟨(R Z646 u69 69),Z4574,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1592,(R Z5141 u20 20),Z1592,Z1592⟩,⟨(R Z2347 u125 125),Z5566,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u128 Z3244 128),Z7194,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,Z7671,(R u65 Z66 65)⟩,⟨(R u82 Z897 82),(R (R Z4841 u12 12) u100 100),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1871,(R Z5284 u63 63),Z1871,Z1871⟩,⟨Z2613,Z5755,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z330 71),Z3805,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1072 u69 69),(R Z4943 u26 26),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2046,(R Z5385 u26 26),Z2046,Z2046⟩,⟨Z2761,Z6331,Z2761,Z2761⟩⟩,⟨⟨(R Z515 u12 12),Z4235,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5067 u20 20),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2228,(R Z5477 u27 27),Z2228,Z2228⟩,⟨(R u128 Z2922 128),Z6985,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z680,(R Z4706 u63 63),Z680,Z680⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5172 u20 20),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R Z2425 u63 63),(R Z5659 u100 100),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3322,Z7260,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3665,Z7723,(R (R Z162 u12 12) u20 20)⟩,⟨(R u82 Z915 82),(R Z4869 u12 12),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z5316 u26 26) u27 27),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2646,(R Z5778 u63 63),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z362 71),Z3854,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z4962 u27 27),Z1129,Z1129⟩,⟨(R Z2081 u100 100),(R Z5404 u26 26),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 Z2792 62),Z6713,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z545,(R (R Z4310 u26 26) u63 63),Z545,Z545⟩,⟨(R Z1391 u92 92),(R (R (R Z5087 u20 20) u26 26) u63 63),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2247,(R (R Z5498 u27 27) u63 63),Z2247,Z2247⟩,⟨(R u121 Z2957 121),Z7032,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4753 u12 12) u20 20) u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1727,(R Z5201 u26 26),Z1727,Z1727⟩,⟨Z2448,(R (R Z5679 u63 63) u100 100),Z2448,Z2448⟩,⟨Z3385,Z7332,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z267,Z3712,Z7806,Z267⟩,⟨Z966,(R Z4894 u12 12),Z966,Z966⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5337 u26 26),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2665,(R Z5810 u63 63),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z3881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z4999 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u58 58),(R (R Z5430 u27 27) u63 63),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z2856,Z6889,Z2856,Z2856⟩⟩,⟨⟨(R Z598 u92 92),(R Z4474 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5107 u20 20),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5531 u63 63) u100 100),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u60 Z3079 60),Z7119,(R u60 Z3079 60),(R u60 Z3079 60)⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4783 u12 12) u63 63),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1787,(R (R Z5221 u27 27) u63 63),Z1787,Z1787⟩,⟨Z2485,(R Z5698 u100 100),Z2485,Z2485⟩,⟨Z3449,Z7459,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,Z7465,(R u1 Z6 1)⟩,⟨Z795,(R (R Z4789 u12 12) u26 26),Z795,Z795⟩,⟨Z1808,Z5230,Z1808,Z1808⟩,⟨Z2498,(R (R Z5706 u63 63) u100 100),Z2498,Z2498⟩⟩,⟨⟨Z287,Z3733,Z7813,Z287⟩,⟨(R u82 Z1000 82),(R Z4904 u20 20),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1977,(R (R Z5355 u26 26) u100 100),Z1977,Z1977⟩,⟨(R u60 Z2671 60),Z5825,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3982 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1177,Z5013,Z1177,Z1177⟩,⟨Z2164,(R (R Z5447 u27 27) u100 100),Z2164,Z2164⟩,⟨Z2865,Z6895,Z2865,Z2865⟩⟩,⟨⟨Z621,(R Z4491 u100 100),Z621,Z621⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5127 u20 20) u100 100),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2318,Z5543,Z2318,Z2318⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7126,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3550,Z7610,Z35⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z4807 u12 12) u27 27),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1830,Z5268,Z1830,Z1830⟩,⟨(R Z2556 u97 97),(R Z5737 u63 63),(R Z2556 u97 97),(R Z2556 u97 97)⟩⟩,⟨⟨(R u7 Z314 7),Z3776,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,Z4927,Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z5373 u26 26),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2718 u100 100) u124 124),Z6031,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨Z482,(R (R Z4126 u20 20) u26 26),Z482,Z482⟩,⟨Z1231,Z5042,Z1231,Z1231⟩,⟨Z2212,(R Z5465 u27 27),Z2212,Z2212⟩,⟨(R Z2900 u64 64),Z6938,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z652,Z4598,Z652,Z652⟩,⟨(R Z1600 u96 96),(R Z5153 u20 20),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2360 62),(R Z5576 u63 63),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3255,Z7201,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3635,Z7698,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z904 82),(R (R (R Z4848 u12 12) u63 63) u100 100),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1894,(R Z5291 u63 63),Z1894,Z1894⟩,⟨Z2630,Z5761,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z335 7),Z3821,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1078,(R Z4948 u26 26),Z1078,Z1078⟩,⟨Z2054,(R Z5391 u26 26),Z2054,Z2054⟩,⟨(R (R Z2770 u118 118) u125 125),Z6603,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z522,(R Z4274 u26 26),Z522,Z522⟩,⟨Z1282,(R (R Z5074 u20 20) u26 26),Z1282,Z1282⟩,⟨Z2235,(R Z5484 u27 27),Z2235,Z2235⟩,⟨(R u57 Z2939 57),Z7009,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4736 u12 12) u27 27),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R (R Z5182 u20 20) u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,(R Z5665 u100 100),Z2430,Z2430⟩,⟨Z3337,Z7271,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z181,Z3675,Z7772,Z181⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4876 u12 12),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1930,(R (R Z5321 u26 26) u27 27),Z1930,Z1930⟩,⟨Z2652,(R Z5787 u63 63),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z367 71),Z3862,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),Z4972,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R (R Z5411 u26 26) u63 63),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2831,Z6864,Z2831,Z2831⟩⟩,⟨⟨Z579,(R Z4334 u27 27),Z579,Z579⟩,⟨Z1455,(R (R Z5093 u20 20) u27 27),Z1455,Z1455⟩,⟨(R u60 Z2256 60),(R (R Z5505 u27 27) u63 63),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3018,Z7061,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4765 u12 12) u20 20),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,(R (R Z5207 u26 26) u63 63),Z1755,Z1755⟩,⟨Z2453,(R Z5684 u100 100),Z2453,Z2453⟩,⟨Z3417,Z7423,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,Z7470,(R u1 Z14 1)⟩,⟨Z806,(R (R Z4793 u12 12) u26 26),Z806,Z806⟩,⟨(R Z1817 u97 97),(R Z5248 u100 100),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2507,Z5712,Z2507,Z2507⟩⟩,⟨⟨Z291,Z3739,Z7823,Z291⟩,⟨(R u82 Z1008 82),(R (R Z4909 u20 20) u100 100),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u7 Z1987 7),(R (R Z5359 u26 26) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2678,(R Z5834 u63 63),Z2678,Z2678⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4022 u12 12),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1198,Z5017,Z1198,Z1198⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5451 u27 27) u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2873,Z6899,Z2873,Z2873⟩⟩,⟨⟨Z629,(R Z4501 u100 100),Z629,Z629⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5132 u20 20) u100 100),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2334,Z5548,Z2334,Z2334⟩,⟨(R u62 Z3183 62),Z7153,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,Z7635,(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4812 u12 12) u27 27) u63 63),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z5273,Z1834,Z1834⟩,⟨(R (R Z2584 u18 18) u58 58),Z5743,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3783,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1056,Z4933,Z1056,Z1056⟩,⟨(R u71 Z2023 71),(R Z5377 u26 26),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2735,Z6075,Z2735,Z2735⟩⟩,⟨⟨Z486,(R Z4170 u20 20),Z486,Z486⟩,⟨Z1235,(R (R Z5057 u20 20) u26 26),Z1235,Z1235⟩,⟨Z2219,(R Z5469 u27 27),Z2219,Z2219⟩,⟨(R u128 Z2909 128),Z6943,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z657,(R Z4619 u63 63),Z657,Z657⟩,⟨(R Z1604 u96 96),(R Z5159 u20 20),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u62 Z2367 62),(R Z5583 u63 63),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7240,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,Z7705,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z908 82),(R Z4859 u12 12),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1900,Z5299,Z1900,Z1900⟩,⟨Z2635,Z5768,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z339 7),Z3825,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1101 u18 18),(R (R Z4954 u27 27) u100 100),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2070,(R (R Z5396 u26 26) u63 63),Z2070,Z2070⟩,⟨(R u62 Z2780 62),Z6659,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z529,(R Z4290 u26 26),Z529,Z529⟩,⟨Z1384,(R (R Z5079 u20 20) u26 26),Z1384,Z1384⟩,⟨Z2239,(R Z5489 u27 27),Z2239,Z2239⟩,⟨(R u57 Z2943 57),Z7017,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4742 u12 12),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),(R (R Z5193 u26 26) u27 27),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2438,(R Z5669 u100 100),Z2438,Z2438⟩,⟨Z3357,Z7284,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3690,Z7787,(R Z191 u100 100)⟩,⟨Z947,(R Z4885 u12 12),Z947,Z947⟩,⟨Z1948,(R (R (R Z5326 u26 26) u27 27) u63 63),Z1948,Z1948⟩,⟨Z2658,Z5796,Z2658,Z2658⟩⟩,⟨⟨Z386,Z3873,Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z4992 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z5419 u27 27) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2849 u63 63),Z6876,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z587,(R Z4351 u27 27),Z587,Z587⟩,⟨Z1470,(R (R Z5097 u20 20) u27 27),Z1470,Z1470⟩,⟨Z2272,(R Z5523 u100 100),Z2272,Z2272⟩,⟨(R u121 Z3055 121),Z7075,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4772 u12 12) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z5212 u27 27),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2463,(R Z5689 u100 100),Z2463,Z2463⟩,⟨Z3427,Z7437,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z7479,(R u1 Z18 1)⟩,⟨(R Z810 u96 96),(R (R (R Z4798 u12 12) u26 26) u63 63),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1822,(R Z5254 u100 100),Z1822,Z1822⟩,⟨(R u57 Z2521 57),Z5719,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z295 u69 69),Z3756,Z7829,(R Z295 u69 69)⟩,⟨(R Z1021 u92 92),(R Z4914 u20 20),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1995 7),(R Z5364 u26 26),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2693,Z5847,Z2693,Z2693⟩⟩,⟨⟨Z472,(R Z4058 u26 26),Z472,Z472⟩,⟨Z1212,Z5029,Z1212,Z1212⟩,⟨Z2189,(R Z5456 u27 27),Z2189,Z2189⟩,⟨Z2877,Z6909,Z2877,Z2877⟩⟩,⟨⟨Z638,Z4554,Z638,Z638⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R (R Z5137 u20 20) u63 63) u100 100),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5560,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R u62 (R Z3194 u58 58) 62) u64 64),Z7168,(R (R u62 (R Z3194 u58 58) 62) u64 64),(R (R u62 (R Z3194 u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,Z7665,(R u65 Z63 65)⟩,⟨(R u82 Z892 82),(R (R Z4838 u12 12) u100 100),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1838,Z5279,Z1838,Z1838⟩,⟨(R u82 Z2596 82),(R Z5749 u63 63),(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u71 Z327 71),Z3799,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1064,(R (R Z4940 u26 26) u100 100),Z1064,Z1064⟩,⟨Z2041,(R Z5382 u26 26),Z2041,Z2041⟩,⟨Z2744,Z6271,Z2744,Z2744⟩⟩,⟨⟨Z491,(R Z4194 u27 27),Z491,Z491⟩,⟨(R u121 Z1268 121),(R Z5063 u20 20),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,(R Z5474 u27 27),Z2223,Z2223⟩,⟨(R u128 Z2913 128),Z6981,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z677,Z4675,Z677,Z677⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5168 u20 20),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2406,(R Z5656 u100 100),Z2406,Z2406⟩,⟨Z3317,Z7246,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3653,Z7713,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z912 82),(R Z4863 u12 12),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5309 u63 63),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2643,(R Z5773 u63 63),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z343 7),Z3832,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u82 Z1108 82),(R Z4958 u27 27),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2077 u100 100),(R Z5400 u26 26),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 Z2787 62),Z6695,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z540,(R Z4298 u26 26),Z540,Z540⟩,⟨(R Z1388 u92 92),(R (R Z5083 u20 20) u26 26),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2243,(R Z5494 u27 27),Z2243,Z2243⟩,⟨(R (R u57 Z2948 57) u58 58),Z7029,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4747 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5198 u26 26),Z1723,Z1723⟩,⟨Z2443,(R Z5675 u100 100),Z2443,Z2443⟩,⟨Z3375,Z7299,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3707,Z7799,(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z4890 u12 12),Z958,Z958⟩,⟨Z1954,(R Z5333 u26 26),Z1954,Z1954⟩,⟨Z2662,Z5803,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z398 1),Z3877,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z4996 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u97 97),(R Z5424 u27 27),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2853,Z6885,Z2853,Z2853⟩⟩,⟨⟨(R Z595 u92 92),(R Z4469 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1485,(R (R Z5103 u20 20) u100 100),Z1485,Z1485⟩,⟨(R Z2291 u124 124),(R Z5527 u100 100),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u121 Z3059 121),Z7107,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z758,(R Z4777 u12 12),Z758,Z758⟩,⟨(R Z1763 u97 97),(R Z5216 u27 27),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2478 u64 64),(R Z5694 u100 100),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3445,Z7454,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7483,(R u65 Z25 65)⟩,⟨(R u1 Z827 1),(R (R Z4803 u12 12) u27 27),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1826,Z5262,Z1826,Z1826⟩,⟨(R u121 Z2542 121),(R Z5731 u63 63),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3760,Z7846,(R u7 Z305 7)⟩,⟨Z1038,(R Z4922 u27 27),Z1038,Z1038⟩,⟨(R u71 Z2010 71),(R Z5368 u26 26),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2713 u100 100) u124 124),(R Z5856 u63 63),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,⟨Z1224,Z5037,Z1224,Z1224⟩,⟨Z2200,(R Z5460 u27 27),Z2200,Z2200⟩,⟨Z2888,Z6916,Z2888,Z2888⟩⟩,⟨⟨(R Z647 u69 69),Z4578,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1594,(R Z5145 u20 20),Z1594,Z1594⟩,⟨(R u62 Z2351 62),Z5569,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u128 Z3245 128),Z7195,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3616,Z7672,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z899 82),(R (R Z4842 u12 12) u100 100),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1873,Z5285,Z1873,Z1873⟩,⟨Z2619,Z5756,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z331 71),Z3806,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1073 u69 69),(R Z4944 u26 26),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2047,(R Z5386 u26 26),Z2047,Z2047⟩,⟨Z2764,Z6335,Z2764,Z2764⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4242,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u121 Z1276 121),(R Z5069 u20 20),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,(R Z5478 u27 27),Z2230,Z2230⟩,⟨Z2923,Z6987,Z2923,Z2923⟩⟩,⟨⟨Z683,(R Z4707 u63 63),Z683,Z683⟩,⟨(R u32 (R u28 Z1618 28) 32),(R Z5175 u20 20),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R Z2426 u63 63),(R Z5660 u100 100),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3323,Z7265,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3666,Z7726,(R Z163 u12 12)⟩,⟨(R u82 Z916 82),(R Z4870 u12 12),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1924,(R (R Z5317 u26 26) u27 27),Z1924,Z1924⟩,⟨Z2647,Z5779,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z363 71),Z3858,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z4963 u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u100 100),(R Z5405 u26 26),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2825,Z6856,Z2825,Z2825⟩⟩,⟨⟨Z573,(R Z4314 u27 27),Z573,Z573⟩,⟨(R Z1392 u92 92),(R (R Z5088 u20 20) u27 27),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u60 Z2248 60),(R Z5499 u27 27),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u121 Z2961 121),Z7042,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4756 u12 12) u20 20) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R Z5202 u26 26),Z1729,Z1729⟩,⟨Z2449,(R Z5680 u100 100),Z2449,Z2449⟩,⟨Z3386,Z7373,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z268,Z3713,Z7808,Z268⟩,⟨Z968,(R (R Z4897 u12 12) u63 63),Z968,Z968⟩,⟨(R Z1973 u118 118),(R (R Z5339 u26 26) u63 63),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2666,Z5818,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z422 65),(R Z3911 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R Z5001 u63 63) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u58 58),(R (R Z5443 u27 27) u100 100),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2858,Z6890,Z2858,Z2858⟩⟩,⟨⟨Z599,(R Z4475 u100 100),Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5108 u20 20),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2295,Z5534,Z2295,Z2295⟩,⟨(R u60 (R u28 Z3081 28) 60),Z7120,(R u60 (R u28 Z3081 28) 60),(R u60 (R u28 Z3081 28) 60)⟩⟩,⟨⟨(R u32 Z778 32),(R (R (R Z4784 u12 12) u26 26) u27 27),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1788,Z5224,Z1788,Z1788⟩,⟨(R u128 Z2486 128),(R Z5699 u100 100),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3452,Z7460,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3470,Z7466,(R u1 Z7 1)⟩,⟨Z797,(R (R Z4790 u12 12) u26 26),Z797,Z797⟩,⟨(R (R Z1813 u97 97) u100 100),Z5231,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u128 Z2499 128),Z5708,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z288,Z3735,Z7814,Z288⟩,⟨Z1002,(R (R Z4905 u20 20) u26 26),Z1002,Z1002⟩,⟨(R u7 Z1981 7),(R (R Z5356 u26 26) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2672,Z5828,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3986 u12 12) u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5014,Z1182,Z1182⟩,⟨Z2171,(R (R Z5448 u27 27) u100 100),Z2171,Z2171⟩,⟨Z2866,Z6896,Z2866,Z2866⟩⟩,⟨⟨Z625,(R Z4494 u100 100),Z625,Z625⟩,⟨(R u62 Z1509 62),(R (R Z5128 u20 20) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2319,Z5544,Z2319,Z2319⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7127,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7616,(R u1 Z36 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z4808 u12 12) u27 27),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1831,Z5269,Z1831,Z1831⟩,⟨Z2560,Z5738,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z315 7),Z3778,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,Z4928,Z1051,Z1051⟩,⟨(R u71 Z2019 71),(R Z5374 u26 26),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2719,Z6039,Z2719,Z2719⟩⟩,⟨⟨Z483,(R (R Z4130 u20 20) u27 27),Z483,Z483⟩,⟨(R Z1232 u96 96),Z5044,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2213,(R Z5466 u27 27),Z2213,Z2213⟩,⟨(R Z2902 u64 64),Z6939,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z653,Z4603,Z653,Z653⟩,⟨(R Z1601 u96 96),(R Z5154 u20 20),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u62 Z2362 62),Z5577,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3256,Z7227,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7700,Z88⟩,⟨(R u82 Z905 82),(R Z4852 u12 12),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1895,Z5294,Z1895,Z1895⟩,⟨Z2632,Z5763,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),Z3822,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,(R Z4949 u26 26),Z1079,Z1079⟩,⟨Z2055,(R Z5392 u26 26),Z2055,Z2055⟩,⟨(R Z2771 u125 125),Z6615,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z523,(R Z4278 u26 26),Z523,Z523⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z5076 u20 20) u26 26) u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2236,(R Z5485 u27 27),Z2236,Z2236⟩,⟨(R u57 Z2940 57),Z7012,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4737 u12 12),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5184 u20 20),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,(R Z5666 u100 100),Z2432,Z2432⟩,⟨Z3351,Z7276,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z184,Z3677,Z7774,Z184⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4880 u12 12),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1931,(R (R Z5322 u26 26) u27 27),Z1931,Z1931⟩,⟨Z2655,Z5789,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),Z3863,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),Z4973,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z5412 u26 26),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2832,Z6865,Z2832,Z2832⟩⟩,⟨⟨Z581,(R Z4338 u27 27),Z581,Z581⟩,⟨Z1461,(R (R Z5094 u20 20) u27 27),Z1461,Z1461⟩,⟨(R u60 Z2259 60),(R (R Z5507 u27 27) u63 63),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 (R u57 Z3020 57) 60),Z7063,(R u60 (R u57 Z3020 57) 60),(R u60 (R u57 Z3020 57) 60)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4767 u12 12) u20 20) u63 63),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,(R Z5208 u27 27),Z1756,Z1756⟩,⟨Z2454,(R (R Z5686 u63 63) u100 100),Z2454,Z2454⟩,⟨Z3422,Z7433,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,Z7471,(R u1 Z15 1)⟩,⟨(R Z807 u96 96),(R (R Z4794 u12 12) u26 26),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1819,(R Z5249 u100 100),Z1819,Z1819⟩,⟨(R u57 Z2509 57),Z5713,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z292,Z3741,Z7825,Z292⟩,⟨(R u82 Z1009 82),(R Z4910 u20 20),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u7 Z1990 7),(R (R Z5360 u26 26) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u60 Z2680 60),Z5840,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨Z467,(R Z4031 u12 12),Z467,Z467⟩,⟨(R u32 Z1202 32),(R Z5020 u63 63),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2186 u122 122),(R (R (R Z5453 u27 27) u63 63) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2874,Z6900,Z2874,Z2874⟩⟩,⟨⟨Z631,(R (R Z4510 u63 63) u100 100),Z631,Z631⟩,⟨(R u62 Z1520 62),(R (R Z5133 u20 20) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z5552,Z2336,Z2336⟩,⟨(R u62 Z3191 62),Z7157,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,Z7636,(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R (R Z4814 u12 12) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,Z5274,Z1835,Z1835⟩,⟨(R (R Z2585 u18 18) u58 58),Z5744,(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3784,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,Z4934,Z1058,Z1058⟩,⟨Z2024,(R Z5378 u26 26),Z2024,Z2024⟩,⟨Z2740,Z6083,Z2740,Z2740⟩⟩,⟨⟨Z487,(R Z4171 u20 20),Z487,Z487⟩,⟨(R u57 Z1253 57),(R (R Z5058 u20 20) u27 27),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2220,(R Z5470 u27 27),Z2220,Z2220⟩,⟨Z2910,Z6944,Z2910,Z2910⟩⟩,⟨⟨Z663,Z4631,Z663,Z663⟩,⟨Z1605,(R (R Z5164 u20 20) u63 63),Z1605,Z1605⟩,⟨(R u62 Z2368 62),(R Z5653 u100 100),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7241,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,Z7707,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z909 82),(R Z4860 u12 12),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1905,Z5300,Z1905,Z1905⟩,⟨Z2638,Z5769,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z340 7),Z3827,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1102 u18 18),(R Z4955 u27 27),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2071,(R Z5397 u26 26),Z2071,Z2071⟩,⟨(R u62 Z2781 62),Z6675,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z531,(R Z4294 u26 26),Z531,Z531⟩,⟨Z1385,(R (R Z5080 u20 20) u26 26),Z1385,Z1385⟩,⟨Z2240,(R Z5490 u27 27),Z2240,Z2240⟩,⟨(R u57 Z2945 57),Z7021,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4743 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5194 u26 26),Z1712,Z1712⟩,⟨Z2439,(R (R Z5671 u63 63) u100 100),Z2439,Z2439⟩,⟨Z3359,Z7285,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3691,Z7789,(R Z192 u100 100)⟩,⟨Z948,(R Z4886 u12 12),Z948,Z948⟩,⟨Z1949,(R (R Z5328 u26 26) u100 100),Z1949,Z1949⟩,⟨Z2659,Z5797,Z2659,Z2659⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z4993 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),(R Z5420 u27 27),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2850 u63 63),Z6878,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z590,(R Z4354 u27 27),Z590,Z590⟩,⟨Z1471,(R (R Z5098 u20 20) u27 27),Z1471,Z1471⟩,⟨Z2275,(R Z5524 u100 100),Z2275,Z2275⟩,⟨(R u121 Z3056 121),Z7077,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4774 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1760 u97 97) u100 100),(R Z5213 u27 27),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2472,(R Z5690 u100 100),Z2472,Z2472⟩,⟨Z3428,Z7440,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7480,(R u65 Z19 65)⟩,⟨Z811,(R (R Z4799 u12 12) u27 27),Z811,Z811⟩,⟨Z1823,(R Z5255 u100 100),Z1823,Z1823⟩,⟨(R u57 Z2522 57),Z5722,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z296 u69 69),Z3757,Z7836,(R Z296 u69 69)⟩,⟨Z1023,(R Z4915 u20 20),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5365 u26 26),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2696,(R Z5849 u63 63),Z2696,Z2696⟩⟩,⟨⟨Z473,(R Z4062 u27 27),Z473,Z473⟩,⟨Z1215,Z5033,Z1215,Z1215⟩,⟨Z2194,(R Z5457 u27 27),Z2194,Z2194⟩,⟨Z2878,Z6910,Z2878,Z2878⟩⟩,⟨⟨Z641,Z4566,Z641,Z641⟩,⟨Z1590,(R Z5138 u20 20),Z1590,Z1590⟩,⟨(R (R Z2345 u110 110) u125 125),Z5562,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u128 Z3242 128),Z7183,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3611,Z7668,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z894 82),(R (R Z4839 u12 12) u100 100),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1839,Z5281,Z1839,Z1839⟩,⟨(R u82 Z2602 82),(R Z5751 u63 63),(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u71 Z328 71),Z3801,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1067,(R Z4941 u26 26),Z1067,Z1067⟩,⟨Z2042,(R Z5383 u26 26),Z2042,Z2042⟩,⟨Z2757,Z6279,Z2757,Z2757⟩⟩,⟨⟨Z493,Z4214,Z493,Z493⟩,⟨(R u121 Z1270 121),(R Z5064 u20 20),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R Z5475 u27 27),Z2224,Z2224⟩,⟨Z2914,Z6983,Z2914,Z2914⟩⟩,⟨⟨Z678,Z4695,Z678,Z678⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5169 u20 20),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2414,(R Z5657 u100 100),Z2414,Z2414⟩,⟨Z3318,Z7247,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3656,Z7714,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z913 82),(R Z4864 u12 12),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1921 u69 69),(R (R Z5313 u26 26) u27 27),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2644,Z5775,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z344 7),Z3833,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u82 Z1114 82),(R Z4959 u27 27),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2078 u100 100),(R (R Z5402 u26 26) u63 63),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 Z2789 62),Z6699,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z541,(R Z4299 u26 26),Z541,Z541⟩,⟨(R Z1389 u92 92),(R (R Z5084 u20 20) u26 26),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2244,(R Z5495 u27 27),Z2244,Z2244⟩,⟨(R u121 Z2955 121),Z7030,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4750 u12 12) u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5199 u26 26),Z1724,Z1724⟩,⟨Z2444,(R Z5676 u100 100),Z2444,Z2444⟩,⟨Z3382,Z7300,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3708,Z7801,(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R Z4891 u12 12),Z961,Z961⟩,⟨Z1957,(R Z5334 u26 26),Z1957,Z1957⟩,⟨Z2663,Z5804,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z415 65),Z3878,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z4997 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z5425 u27 27),Z2136,Z2136⟩,⟨Z2854,Z6886,Z2854,Z2854⟩⟩,⟨⟨(R Z596 u92 92),(R Z4471 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1487,(R Z5104 u20 20),Z1487,Z1487⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5528 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u121 Z3060 121),Z7111,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u32 Z768 32),(R Z4778 u12 12),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1765,(R Z5218 u27 27),Z1765,Z1765⟩,⟨(R Z2479 u64 64),(R Z5695 u100 100),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3446,Z7456,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,Z7484,(R u65 Z26 65)⟩,⟨(R u1 Z830 1),(R (R Z4804 u12 12) u27 27),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1827,Z5264,Z1827,Z1827⟩,⟨(R u121 Z2544 121),Z5732,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3762,Z7847,(R u7 Z306 7)⟩,⟨Z1041,Z4923,Z1041,Z1041⟩,⟨(R u71 Z2012 71),(R Z5369 u26 26),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2714 u124 124),Z5857,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z479,Z4098,Z479,Z479⟩,⟨Z1227,Z5038,Z1227,Z1227⟩,⟨Z2206,(R Z5461 u27 27),Z2206,Z2206⟩,⟨Z2890,Z6925,Z2890,Z2890⟩⟩,⟨⟨(R Z649 u69 69),(R Z4586 u63 63),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1595,(R Z5148 u20 20),Z1595,Z1595⟩,⟨(R u62 Z2354 62),Z5572,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u128 Z3246 128),Z7197,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z7673,(R u65 Z68 65)⟩,⟨(R u82 Z901 82),(R (R Z4843 u12 12) u100 100),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1879,Z5286,Z1879,Z1879⟩,⟨Z2620,Z5757,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z332 71),Z3808,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1074 u69 69),(R Z4945 u26 26),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2050,(R Z5387 u26 26),Z2050,Z2050⟩,⟨(R (R Z2766 u118 118) u125 125),Z6343,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4254 u26 26) u27 27),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u121 Z1277 121),(R Z5070 u20 20),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,(R (R Z5480 u27 27) u63 63),Z2232,Z2232⟩,⟨(R u128 Z2924 128),Z6988,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z689,(R (R Z4733 u12 12) u20 20),Z689,Z689⟩,⟨(R u32 Z1620 32),(R Z5178 u20 20),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2427 u63 63),(R (R Z5662 u63 63) u100 100),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3326,Z7266,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3670,Z7728,(R Z164 u20 20)⟩,⟨Z917,(R Z4871 u12 12),Z917,Z917⟩,⟨Z1925,(R (R Z5318 u26 26) u27 27),Z1925,Z1925⟩,⟨Z2648,(R Z5782 u63 63),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z364 71),Z3859,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R (R Z4965 u27 27) u63 63),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R (R Z5407 u26 26) u63 63),Z2083,Z2083⟩,⟨Z2826,Z6858,Z2826,Z2826⟩⟩,⟨⟨Z574,(R (R Z4322 u27 27) u100 100),Z574,Z574⟩,⟨Z1393,(R (R (R Z5090 u20 20) u27 27) u100 100),Z1393,Z1393⟩,⟨(R u60 Z2250 60),(R Z5500 u27 27),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u121 Z2962 121),Z7053,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4760 u12 12) u20 20),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1731,(R Z5203 u26 26),Z1731,Z1731⟩,⟨Z2450,(R Z5681 u100 100),Z2450,Z2450⟩,⟨Z3388,Z7375,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z269,Z3715,Z7810,Z269⟩,⟨Z969,(R Z4898 u12 12),Z969,Z969⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5352 u26 26) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2667,Z5819,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),(R Z3927 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5002,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u58 58),(R (R Z5444 u27 27) u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2862,Z6892,Z2862,Z2862⟩⟩,⟨⟨Z609,(R Z4478 u100 100),Z609,Z609⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5109 u20 20),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2304,Z5536,Z2304,Z2304⟩,⟨(R u60 (R u28 Z3091 28) 60),Z7121,(R u60 (R u28 Z3091 28) 60),(R u60 (R u28 Z3091 28) 60)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4785 u12 12) u26 26),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1789,Z5225,Z1789,Z1789⟩,⟨Z2487,(R (R Z5701 u63 63) u100 100),Z2487,Z2487⟩,⟨Z3454,Z7461,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43559 ok43559)
