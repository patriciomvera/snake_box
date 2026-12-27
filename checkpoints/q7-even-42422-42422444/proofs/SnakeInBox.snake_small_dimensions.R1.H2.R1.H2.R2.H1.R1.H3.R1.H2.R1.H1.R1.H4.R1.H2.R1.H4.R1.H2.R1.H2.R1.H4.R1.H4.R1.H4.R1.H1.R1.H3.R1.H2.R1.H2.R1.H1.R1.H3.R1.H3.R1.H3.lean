import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s27873 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963856089681149980) (lf 155653) (lf 155653)) (node (lf 12148170899) (lf 8412634137495366893632) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 1130525563669954602) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277079) (lf 7674737337554715590692) (lf 3277079) (lf 3277079))) (node (node (lf 14161207443) (lf 1026915280557473836) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 8265105227498765598796) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 936831191234035720) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375437) (lf 7969885260326791331908) (lf 3375437) (lf 3375437))) (node (node (lf 6375858207) (lf 9150593965840568942644) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964839556) (lf 1008926170815397978) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1884388) (lf 693631310173995020) (lf 1884388) (lf 1884388)) (lf 837755296490422283)) (node (node (lf 90068884532267570048622602) (lf 981884781841825846) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1958097) (lf 134701180551188) (lf 1958097) (lf 1958097)) (node (lf 8523817079) (lf 909834881834975252) (lf 8523817079) (lf 8523817079)) (lf 1008926169741606923))) (node (node (node (lf 872488965) (lf 6862999537914772619308) (lf 872488965) (lf 872488965)) (node (lf 134152768102578) (lf 8634112159970596012096) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332287332425) (lf 1130514569895690302) (lf 53332287332425) (lf 53332287332425)) (node (lf 3408169) (lf 8191183122324250886182) (lf 3408169) (lf 3408169))) (node (node (lf 117659959222418) (lf 8412535051706494795828) (lf 117659959222418) (lf 117659959222418)) (node (lf 96111964126363120197550110) (lf 8265105231896812109908) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321425) (lf 792724797103849480) (lf 15101321425) (lf 15101321425)) (lf 3490135)) (node (node (lf 12013887651) (lf 7896044233139708969014) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1053965465624068192) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444022773874507946) (lf 6272568601973985820684) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 94566456066059)) (node (node (lf 1351106279510458404) (lf 7822284280641524072506) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396716473473078722576) (lf 1130493676490096662) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16712130777) (lf 6494001593950499291158) (lf 16712130777) (lf 16712130777)) (lf 128651317035019))) (node (node (node (lf 598025) (lf 7084387488397454164012) (lf 598025) (lf 598025)) (node (lf 105015642841255) (lf 1008922871206674504) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354006221012) (lf 1130534363252768862) (lf 136354006221012) (lf 136354006221012)) (node (lf 3424565) (lf 7969822198936891752496) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 9150449850652492824628) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1035944470044786772) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 936845484885409800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408231)) (node (node (lf 1026919682631049378) (lf 864791191529979958) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15772262603) (lf 137998775795720) (lf 15772262603) (lf 15772262603)) (node (lf 16040943847) (lf 765694402843820052) (lf 16040943847) (lf 16040943847)) (lf 102259413696523)) (node (node (lf 1062946280693907596) (lf 7896161328929044070458) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8043744303020015894674) (lf 1130504671874973722) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438225983) (lf 7674674279463350894614) (lf 69826438225983) (lf 69826438225983)) (lf 8412526031313100505116))) (node (node (node (lf 112161729912964) (lf 918828890439909420) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362543157) (lf 123152819290184) (lf 4362543157) (lf 4362543157)) (node (lf 9224362949183415074970) (lf 104457765552136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 8781532985775163473976) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 8486457135990288580660) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 1008923971792142422) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365607) (lf 891820483057057800) (lf 61029808365607) (lf 61029808365607)) (lf 3391859)) (node (node (lf 3825606695) (lf 918834387998048310) (lf 3825606695) (lf 3825606695)) (node (lf 112713566560397) (lf 137998104690700) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 882796790993436692) (lf 2007219) (lf 2007219)) (lf 1026932871938015243)) (node (node (lf 7583703085) (lf 1008908579568877626) (lf 7583703085) (lf 7583703085)) (node (lf 52232775720983) (lf 1130496976098770982) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 7305739400187512029210) (lf 3350935) (lf 3350935)) (lf 1116978477548503068)))) (node (node (node (node (lf 286739) (lf 9150593952646429409308) (lf 286739) (lf 286739)) (node (lf 12550824099) (lf 954868681635692608) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 1130512369932877872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522841) (lf 6789167522324991524902) (lf 3522841) (lf 3522841))) (node (node (lf 3557007381) (lf 1053936878321745964) (lf 3557007381) (lf 3557007381)) (node (lf 102816351084699) (lf 963882477960216652) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913288357382577635358) (lf 972862187813158920) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3539277) (lf 8781587036667273412678) (lf 3539277) (lf 3539277))) (node (node (lf 1835200) (lf 1026919679543509044) (lf 1835200) (lf 1835200)) (node (lf 12027664485213765386246) (lf 1035947768579670106) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 61030076801099) (lf 792710503452540940) (lf 61030076801099) (lf 61030076801099)) (lf 963856087935844363)) (node (node (lf 129205167038635) (lf 9150593966940080570422) (lf 129205167038635) (lf 129205167038635)) (node (lf 1827015) (lf 138000520839188) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 972886377069330452) (lf 8523800631) (lf 8523800631)) (lf 1053965465221333003))) (node (node (node (lf 4630618117) (lf 7896017206044386557996) (lf 4630618117) (lf 4630618117)) (node (lf 34638441930775) (lf 9150639008433912496192) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973385289) (lf 1130512371275055172) (lf 5973385289) (lf 5973385289)) (node (lf 3260715) (lf 7674728331454972461094) (lf 3260715) (lf 3260715))) (node (node (lf 3825393685) (lf 7896044232040197341236) (lf 3825393685) (lf 3825393685)) (node (lf 106115691405495) (lf 9150548947436481200212) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714764496) (lf 909818389160312840) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473755)) (node (node (lf 3557072931) (lf 8486340043499488362550) (lf 3557072931) (lf 3557072931)) (node (lf 48933703852041) (lf 1117015861346893920) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 7674521151578461880332) (lf 15906676941) (lf 15906676941)) (lf 963869282075574283)) (node (node (lf 97318390292645) (lf 8412580091001303466042) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 1130504671606538262) (lf 5839167571) (lf 5839167571)) (node (lf 2056427) (lf 7674593214670058078230) (lf 2056427) (lf 2056427)) (lf 6641602571436743295004))) (node (node (node (lf 614411) (lf 7896071249239915102252) (lf 614411) (lf 614411)) (node (lf 7010591510958326464662) (lf 1117009263874179144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 792710503452475400) (lf 52232909905947) (lf 52232909905947)) (node (lf 3359031) (lf 7674728336952530599984) (lf 3359031) (lf 3359031))) (node (node (lf 85231410240267290920763402) (lf 1008905279020531764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 1117009263874408532) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 882806686598234120) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391851)) (node (node (lf 1368103) (lf 981884780365283382) (lf 1368103) (lf 1368103)) (node (lf 1053962173263995074) (lf 138000118136840) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129856716849) (lf 909809593067159572) (lf 62129856716849) (lf 62129856716849)) (lf 105560632983563)) (node (node (lf 3288719399) (lf 8043744288718243676218) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 1130517866014703642) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040449) (lf 7969849206241004863510) (lf 1040449) (lf 1040449)) (lf 810733703289798684))) (node (node (node (lf 1140957193) (lf 954857687458938924) (lf 1140957193) (lf 1140957193)) (node (lf 991289) (lf 125352782102600) (lf 991289) (lf 991289)) (node (lf 14832853197) (lf 114354578161672) (lf 14832853197) (lf 14832853197)) (node (lf 3227973) (lf 8191246182614638837816) (lf 3227973) (lf 3227973))) (node (node (lf 156132597514252) (lf 8043744285419708792884) (lf 156132597514252) (lf 156132597514252)) (node (lf 97926681079912863791333380) (lf 8634103164865969160278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 999906875724562440) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539315)) (node (node (lf 3288637449) (lf 8486457137089800208438) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323533) (lf 1130494775330652172) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 999890383049900052) (lf 2023603) (lf 2023603)) (lf 112158642372619)) (node (node (lf 91882494649641645491191824) (lf 1035930177333149754) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 1130507971215212582) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7305658340891777351716) (lf 3195149) (lf 3195149)) (lf 9150503880653881835548)))) (node (node (node (node (lf 1204357) (lf 1035913683719208988) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 963875881829974080) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 1130534360165761072) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293467) (lf 7969786164642314584102) (lf 3293467) (lf 3293467))) (node (node (lf 46732801187861) (lf 94566456623148) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126002723126591642) (lf 1008918475173527628) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967070935) (lf 828752495148040200) (lf 14967070935) (lf 14967070935)) (node (lf 3342673) (lf 8191291228506517274698) (lf 3342673) (lf 3342673))) (node (node (lf 3422904355) (lf 9150639001836842729524) (lf 3422904355) (lf 3422904355)) (node (lf 127008023044291) (lf 1117012562409291866) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 891789696731086860) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85770362912779)) (node (node (lf 128655344107691) (lf 1035927977370370102) (lf 128655344107691) (lf 128655344107691)) (node (lf 1712209) (lf 138001997414420) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 999917870841004052) (lf 16712130791) (lf 16712130791)) (lf 1053967664244621323))) (node (node (node (lf 13221798021) (lf 810742499382820908) (lf 13221798021) (lf 13221798021)) (node (lf 93696104703966975552176150) (lf 1116998269160849472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901705) (lf 1130517868967493702) (lf 8120901705) (lf 8120901705)) (node (lf 3440941) (lf 6789194546121779052586) (lf 3440941) (lf 3440941))) (node (node (lf 5973155863) (lf 864790089333997620) (lf 5973155863) (lf 5973155863)) (node (lf 12819316918) (lf 8486511196778003169364) (lf 12819316918) (lf 12819316918)) (node (lf 15504023779) (lf 792726996127137800) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 55528894341157) (lf 7527136373262611120182) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 1053968765098475622) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 6789149493632830849036) (lf 1957999) (lf 1957999)) (lf 98964502642699)) (node (node (lf 130303739125925) (lf 918836583665827898) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698586323) (lf 1130517865746268182) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 7969759134248457289750) (lf 2056413) (lf 2056413)) (lf 7895981168451274506268))) (node (node (node (lf 81000833945388945089052676) (lf 864785693971841068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651826838) (lf 1117010363385823304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224209946) (lf 936825693675814920) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359035) (lf 7969930285327948841008) (lf 3359035) (lf 3359035))) (node (node (lf 102814874558611) (lf 98964502806580) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 8412697199984778100822) (lf 15235342531) (lf 15235342531)) (node (lf 15369789637) (lf 972878680487821320) (lf 15369789637) (lf 15369789637)) (lf 3539307)) (node (node (lf 12215181474) (lf 100063074910262) (lf 12215181474) (lf 12215181474)) (node (lf 42336231399437) (lf 138001863180296) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 747682203089190932) (lf 974899) (lf 974899)) (lf 119852807815179)) (node (node (lf 4228243499) (lf 963872583295090746) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 1130494776941264932) (lf 121510599237829) (lf 121510599237829)) (node (lf 925793) (lf 7969885235038023893014) (lf 925793) (lf 925793)) (lf 819740901605031964))) (node (node (node (lf 5435957257) (lf 8634040091381441675308) (lf 5435957257) (lf 5435957257)) (node (lf 136902151184565) (lf 128650377510984) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304989) (lf 738672804676943880) (lf 15101304989) (lf 15101304989)) (node (lf 3293511) (lf 8781623057767711047736) (lf 3293511) (lf 3293511))) (node (node (lf 14832345243) (lf 963869283820683316) (lf 14832345243) (lf 14832345243)) (node (lf 125908377247941) (lf 1035945570495938646) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 999907975236206600) (lf 16040911047) (lf 16040911047)) (lf 3539321)) (node (node (lf 1333096278577676296) (lf 8265105215404137693238) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 8117504253868195217548) (lf 1130507969470382092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 972874282441244692) (lf 1859795) (lf 1859795)) (lf 1026937269984591883)) (node (node (lf 12886352044) (lf 1116994970223247418) (lf 12886352044) (lf 12886352044)) (node (lf 119311441748167) (lf 1130525563401519142) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326221) (lf 7305703376888051138596) (lf 3326221) (lf 3326221)) (lf 8486457122796149047324)))) (node (node (node (node (lf 1597587) (lf 1116978477548830748) (lf 1597587) (lf 1597587)) (node (lf 1387137825643986964) (lf 1008911877164236864) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288983) (lf 1130517868027969592) (lf 6510288983) (lf 6510288983)) (node (lf 3522845) (lf 7305739406784581795878) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546408279781031942) (lf 7822239241346715402292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 1053954470507790412) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338129) (lf 936838887815544840) (lf 6510338129) (lf 6510338129)) (lf 3473749)) (node (node (lf 15235063971) (lf 1116991672091082804) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 9150612004428334268512) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 999876089398591500) (lf 131407411765419) (lf 131407411765419)) (lf 1026915279751708683)) (node (node (lf 26941055131685) (lf 1116992771199991862) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 138003608223764) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 6272631657866327261206) (lf 16577781943) (lf 16577781943)) (lf 126451354222603))) (node (node (node (lf 319495) (lf 7896026213243641315372) (lf 319495) (lf 319495)) (node (lf 105015777091751) (lf 1053954470104891464) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930389) (lf 1130525565817438282) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 7010591507102250238000) (lf 3178801) (lf 3178801))) (node (node (lf 5973155849) (lf 8412580087702768582708) (lf 5973155849) (lf 5973155849)) (node (lf 12953575601) (lf 1008922873220038740) (lf 12953575601) (lf 12953575601)) (node (lf 15772475619) (lf 855780690384781320) (lf 15772475619) (lf 15772475619)) (lf 3457381)) (node (node (lf 125906229502117) (lf 8265006136212335362102) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175328511995280900106) (lf 1117021358905032810) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 69826438324327) (lf 7453313345080875483148) (lf 69826438324327) (lf 69826438324327)) (lf 981884780365135883)) (node (node (lf 130304007577741) (lf 8486421110491804434490) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 1130493676758532122) (lf 14430134467) (lf 14430134467)) (node (lf 137455329968348) (lf 8191147084731138834454) (lf 137455329968348) (lf 137455329968348)) (lf 7084360458003596869660))) (node (node (node (lf 112710479093893) (lf 94565516771372) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825655861) (lf 119854284357704) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 91262015406088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522875) (lf 7453367412465659838520) (lf 3522875) (lf 3522875))) (node (node (lf 102265051635858) (lf 918833288486420532) (lf 102265051635858) (lf 102265051635858)) (node (lf 1613893) (lf 981902374967394390) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 891817184522125320) (lf 15369543845) (lf 15369543845)) (lf 3309935)) (node (node (lf 126456052375714) (lf 7896125297933001785398) (lf 126456052375714) (lf 126456052375714)) (node (lf 1495239061920104460) (lf 138003205521416) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1666396739890462770) (lf 891802890870751252) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 954875276826345483)) (node (node (lf 7449600047) (lf 981886980865081402) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653364932) (lf 1130514568150859812) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 7969930271034297679894) (lf 3195139) (lf 3195139)) (lf 7822284264148849655836))) (node (node (node (lf 1812111379) (lf 8412724198492798189612) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261812) (lf 136347898544200) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826911) (lf 828744798566531080) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 7969885257028256448574) (lf 3195211) (lf 3195211))) (node (node (lf 4228112411) (lf 981883683269722164) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839618) (lf 1117010363788755030) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15503777959) (lf 972891874627551240) (lf 15503777959) (lf 15503777959)) (lf 3383707)) (node (node (lf 58827831877675) (lf 963870383332311094) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898083468) (lf 1130525561656688652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 972878680487821332) (lf 2040053) (lf 2040053)) (lf 981902372551442443)) (node (node (lf 3959873587) (lf 963875879145504832) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1130507971483648042) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 7305739405685070168100) (lf 3260687) (lf 3260687)) (lf 8043744272225569259548))))) (node (node (node (node (node (lf 286725) (lf 963856090620674076) (lf 286725) (lf 286725)) (node (lf 12550856883) (lf 8633995066380284166208) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 1130534359763107882) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326231) (lf 7969885242734605287460) (lf 3326231) (lf 3326231))) (node (node (lf 12013756563) (lf 9150611975841031946284) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 8412679180088710447180) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451415) (lf 972859988789870600) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440973) (lf 7969930296323065118788) (lf 3440973) (lf 3440973))) (node (node (lf 15101075613) (lf 1008905281033994292) (lf 15101075613) (lf 15101075613)) (node (lf 1630279) (lf 1008926171754922074) (lf 1630279) (lf 1630279)) (node (lf 2031846) (lf 738667307118788620) (lf 2031846) (lf 2031846)) (lf 85766739034123)) (node (node (lf 90068884532267569981440010) (lf 981884782781349942) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663175) (lf 137999715434516) (lf 1663175) (lf 1663175)) (node (lf 8121147479) (lf 936856480001851412) (lf 8121147479) (lf 8121147479)) (lf 1026940568519524363))) (node (node (node (lf 2483101701) (lf 7084360466799689891884) (lf 2483101701) (lf 2483101701)) (node (lf 134152566751396) (lf 1035933474928508992) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526963769429) (lf 1130517868430622782) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457321) (lf 8781478932684030279718) (lf 3457321) (lf 3457321))) (node (node (lf 14362787991) (lf 819754095744565300) (lf 14362787991) (lf 14362787991)) (node (lf 96114251527134608856825886) (lf 8412679184486756958292) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305049) (lf 828753594659684360) (lf 15101305049) (lf 15101305049)) (lf 3359067)) (node (node (lf 15235113123) (lf 8043618185729653817398) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1053965466563592288) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 6493929530858903093260) (lf 15906726117) (lf 15906726117)) (lf 98960878764043)) (node (node (lf 1351106279510458380) (lf 7896071256936496496698) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101206733) (lf 1130494776001740822) (lf 15101206733) (lf 15101206733)) (node (lf 16712130745) (lf 6789149499130388987926) (lf 16712130745) (lf 16712130745)) (lf 136347495825419))) (node (node (node (lf 106507) (lf 8412553061706957799468) (lf 106507) (lf 106507)) (node (lf 105015642841239) (lf 1035944469373550664) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007638) (lf 76967156219912) (lf 136354476007638) (lf 136354476007638)) (node (lf 3473717) (lf 8781478938181588418608) (lf 3473717) (lf 3473717))) (node (node (lf 50029725442067) (lf 864790092957876276) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 1035944470984310868) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 972874282441244680) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 1026915284114751620) (lf 864791192469504054) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 137999044263944) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040935654) (lf 792716001010696212) (lf 16040935654) (lf 16040935654)) (lf 954865381221548043)) (node (node (lf 1062944631225090188) (lf 8634031091878768312378) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1130507970409906202) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040505) (lf 7969822184643240591382) (lf 1040505) (lf 1040505)) (lf 8486313007608072929308))) (node (node (node (lf 112161730035853) (lf 7896161321232462676012) (lf 112161730035853) (lf 112161730035853)) (node (lf 466997) (lf 1117015860944044104) (lf 466997) (lf 466997)) (node (lf 9224371956382669815962) (lf 107756703088648) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 7453376419664914595896) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 954862084565925940) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734143692805) (lf 9150593984532266614870) (lf 46734143692805) (lf 46734143692805)) (node (lf 65428391780423) (lf 909834881834975240) (lf 65428391780423) (lf 65428391780423)) (lf 3424627)) (node (node (lf 3288653833) (lf 7896161326730020814902) (lf 3288653833) (lf 3288653833)) (node (lf 130305886871693) (lf 1130485979237498892) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056439) (lf 909818389160312852) (lf 2056439) (lf 2056439)) (lf 1053954470104891403)) (node (node (lf 62126769446957) (lf 1026922978078392378) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1130500274633703462) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 7674674281662374150170) (lf 3514795) (lf 3514795)) (lf 85770363273244)))) (node (node (node (node (lf 548883) (lf 1008892086894460956) (lf 548883) (lf 548883)) (node (lf 12550824083) (lf 954868682575216704) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 1130514568956166192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162395) (lf 6789194543922755797030) (lf 3162395) (lf 3162395))) (node (node (lf 5704491029) (lf 9150638997438796218412) (lf 5704491029) (lf 5704491029)) (node (lf 1126004372998078634) (lf 8486511192379956658252) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025195735) (lf 747687700647411720) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178833) (lf 8191327255104513048646) (lf 3178833) (lf 3178833))) (node (node (lf 15033958556) (lf 1035926877858742324) (lf 15033958556) (lf 15033958556)) (node (lf 12027736542807803314182) (lf 1035947769519194202) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076604459) (lf 828739301008375820) (lf 61030076604459) (lf 61030076604459)) (lf 981870486713761803)) (node (node (lf 129205167022243) (lf 1008906380545622070) (lf 129205167022243) (lf 129205167022243)) (node (lf 1958087) (lf 138001057775636) (lf 1958087) (lf 1958087)) (node (lf 7986798679) (lf 936859778536783892) (lf 7986798679) (lf 7986798679)) (lf 123152819290123))) (node (node (node (lf 4630683653) (lf 8264952087519248678956) (lf 4630683653) (lf 4630683653)) (node (lf 34638307581975) (lf 1053947874377547840) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 1130525565414785092) (lf 8120901717) (lf 8120901717)) (node (lf 3309867) (lf 7969876236634862157862) (lf 3309867) (lf 3309867))) (node (node (lf 5972877333) (lf 8633913994989921583156) (lf 5972877333) (lf 5972877333)) (node (lf 105565935583414) (lf 963886876946251860) (lf 105565935583414) (lf 105565935583414)) (node (lf 6913040483) (lf 936839987327189000) (lf 6913040483) (lf 6913040483)) (lf 3539291)) (node (node (lf 3557138469) (lf 8633913996089433210934) (lf 3557138469) (lf 3557138469)) (node (lf 12101460473106039095364) (lf 1117018059967430756) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906676909) (lf 6789140486433576091660) (lf 15906676909) (lf 15906676909)) (lf 981883680853491723)) (node (node (lf 97318390292621) (lf 8486367067296275890234) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1130507970141470742) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 7969741119849947774998) (lf 2056411) (lf 2056411)) (lf 6715389547731715719196))) (node (node (node (lf 1155085) (lf 8412580083304722071596) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 116556688949320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 828739301008310280) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408183) (lf 7969876242132420296752) (lf 3408183) (lf 3408183))) (node (node (lf 85232590831888008332066826) (lf 1026919677798449204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 116556689178708) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 891813885987192840) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003)) (node (node (lf 6912663591) (lf 1008906378532159542) (lf 6912663591) (lf 6912663591)) (node (lf 1679437) (lf 138000520839176) (lf 1679437) (lf 1679437)) (node (lf 7583965233) (lf 936831191234035732) (lf 7583965233) (lf 7583965233)) (lf 105561572507659)) (node (node (lf 4228259887) (lf 8412679170193105797178) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 1130522264061280282) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991345) (lf 7453367393773962166294) (lf 991345) (lf 991345)) (lf 6863008536317934354460))) (node (node (node (lf 3288473613) (lf 8265105209906579554348) (lf 3288473613) (lf 3288473613)) (node (lf 106115288719541) (lf 1053968763756265544) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853149) (lf 118753161543688) (lf 14832853149) (lf 14832853149)) (node (lf 3162439) (lf 7674755362948341383224) (lf 3162439) (lf 3162439))) (node (node (lf 1279038238836817932) (lf 8265105214304626065460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 1026938370301657174) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238163494748198) (lf 1071964470836232200) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3252619)) (node (node (lf 3825508361) (lf 954863184077553718) (lf 3825508361) (lf 3825508361)) (node (lf 121509793800333) (lf 1130496974353940492) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 972870983906312212) (lf 2056419) (lf 2056419)) (lf 963886874261880843)) (node (node (lf 12886352044) (lf 1053944574903140410) (lf 12886352044) (lf 12886352044)) (node (lf 103367511432038939215151174) (lf 1130512369261789222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 7969741127546529169444) (lf 3244301) (lf 3244301)) (lf 7896161312436369653788)))) (node (node (node (node (lf 1335429) (lf 1035913684658733084) (lf 1335429) (lf 1335429)) (node (lf 1387139475112869924) (lf 8634058116775067467840) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106603593) (lf 1130507972423172152) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326235) (lf 8781442903887011250214) (lf 3326235) (lf 3326235))) (node (node (lf 1237015) (lf 1116987274044571692) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1026932872743518284) (lf 1564735) (lf 1564735)) (node (lf 123160269373654) (lf 882795691481792520) (lf 123160269373654) (lf 123160269373654)) (lf 3375445)) (node (node (lf 11208532131) (lf 1053941277307781172) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 119855224062042) (lf 15503909063) (lf 15503909063)) (node (lf 1630361895557480490) (lf 909804095509004300) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 918828887084204043)) (node (node (lf 1053944578930204834) (lf 1035927978309894198) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53331750395977) (lf 138002265882644) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130775) (lf 1071975465952673812) (lf 16712130775) (lf 16712130775)) (lf 125351842578443))) (node (node (node (lf 107763146522757) (lf 6863008545114027376684) (lf 107763146522757) (lf 107763146522757)) (node (lf 105015777091763) (lf 954875276826345544) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509781) (lf 1130525565549002822) (lf 123709622509781) (lf 123709622509781)) (node (lf 3457325) (lf 7969786166841337839658) (lf 3457325) (lf 3457325))) (node (node (lf 3825377289) (lf 7822284277342989189172) (lf 3825377289) (lf 3825377289)) (node (lf 1581121) (lf 8634085149367948017748) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 828755793682972680) (lf 15772459235) (lf 15772459235)) (lf 3375461)) (node (node (lf 125905692565667) (lf 7822284278442500816950) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 126452293828710) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 7969759128750899150860) (lf 62129856929895) (lf 62129856929895)) (lf 837769590141796363)) (node (node (lf 130303739125901) (lf 1053944574500208698) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 1130522263792844822) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 6789194535126662774806) (lf 2007277) (lf 2007277)) (lf 8412490002516081475612))) (node (node (node (lf 81000834017446539126980612) (lf 864785694911365164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653868811560468630) (lf 117656200593480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 972854491231649800) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440955) (lf 8191327243009885143088) (lf 3440955) (lf 3440955))) (node (node (lf 120407060603027) (lf 7822338320538517733428) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 8486484176279750525014) (lf 14161633475) (lf 14161633475)) (node (lf 15369789605) (lf 999900278654697480) (lf 15369789605) (lf 15369789605)) (lf 3162479)) (node (node (lf 15436406946) (lf 1116992771199664182) (lf 15436406946) (lf 15436406946)) (node (lf 44535388872717) (lf 138001997414408) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 747687700647411732) (lf 811091) (lf 811091)) (lf 128649974579211)) (node (node (lf 7449468971) (lf 8265123232001670463546) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 1130500274499485732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 925761) (lf 7674755344256643710998) (lf 925761) (lf 925761)) (lf 819740902544556060))) (node (node (node (lf 5436219409) (lf 963864885774172204) (lf 5436219409) (lf 5436219409)) (node (lf 105565532897460) (lf 128651317035080) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832804045) (lf 747680004065902600) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 7305793463174249873470) (lf 3342663) (lf 3342663))) (node (node (lf 14832345229) (lf 963869284760207412) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289221) (lf 1053959969005453398) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1071965570347876360) (lf 16040911015) (lf 16040911015)) (lf 3187075)) (node (node (lf 1333096279248781320) (lf 8412679167994082541622) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 8707800064226900869260) (lf 1130512367516958732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 855785088431357972) (lf 1859763) (lf 1859763)) (lf 1053958868151468043)) (node (node (lf 1466419) (lf 102263038017594) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1130534359494672422) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162383) (lf 7674638258362913259556) (lf 3162383) (lf 3162383)) (lf 954848890426392604)))) (node (node (node (node (lf 1597603) (lf 85770363600924) (lf 1597603) (lf 1597603)) (node (lf 1387139475112755220) (lf 1008911878103760960) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426882121) (lf 1130525564609478712) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211559) (lf 7453313359374526644262) (lf 3211559) (lf 3211559))) (node (node (lf 118209782145171) (lf 7896026217641687826484) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705591) (lf 1117004865827897420) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321437) (lf 972867685371379720) (lf 15101321437) (lf 15101321437)) (lf 3490133)) (node (node (lf 11476983971) (lf 837769591081353270) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1026943868799320160) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234498250) (lf 1071933684510261260) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1053936877918584843)) (node (node (lf 26941055131661) (lf 100064014762038) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632368042000) (lf 134706147213332) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577650871) (lf 6493992586751244533782) (lf 16577650871) (lf 16577650871)) (lf 126452293746699))) (node (node (node (lf 581639) (lf 8412535047308448284716) (lf 581639) (lf 581639)) (node (lf 105015777091735) (lf 112157702848584) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454570708) (lf 1130534361910591562) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309873) (lf 7231952435987167510576) (lf 3309873) (lf 3309873))) (node (node (lf 1261056277933637652) (lf 8486367063997741006900) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953526449) (lf 1026937270790029396) (lf 12953526449) (lf 12953526449)) (node (lf 15504007363) (lf 882802288551657480) (lf 15504007363) (lf 15504007363)) (lf 3506533)) (node (node (lf 125905692565637) (lf 8412580088802280210486) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328519691929477130) (lf 136347898544240) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 13503584177088541573166) (lf 7674674273965792755724) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 1008906378532012043)) (node (node (lf 130303739076749) (lf 8633995063081749282874) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1130494776270176282) (lf 14430134419) (lf 14430134419)) (node (lf 8523735135) (lf 7010591492808599076886) (lf 8523735135) (lf 8523735135)) (lf 810733699665920028))) (node (node (node (lf 112711552966797) (lf 94566456295468) (lf 112711552966797) (lf 112711552966797)) (node (lf 66524279136309) (lf 119855223881800) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 93461307097096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277119) (lf 7674728341350577111096) (lf 3277119) (lf 3277119))) (node (node (lf 119857237680274) (lf 8043735278220454035508) (lf 119857237680274) (lf 119857237680274)) (node (lf 46734143692867) (lf 8412724221582542372950) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074083391570215076) (lf 936853181466918920) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342703)) (node (node (lf 3288653861) (lf 8486421108292781178934) (lf 3288653861) (lf 3288653861)) (node (lf 1495237412451287052) (lf 138003608223752) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 972867685371379732) (lf 2056437) (lf 2056437)) (lf 963882476215304203)) (node (node (lf 1450033) (lf 981886981804605498) (lf 1450033) (lf 1450033)) (node (lf 1098999269854716100) (lf 1130517866685792292) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3252619) (lf 8781623039076013375510) (lf 3252619) (lf 3252619)) (lf 918820090991411228))) (node (node (node (lf 1812127763) (lf 8634085127377715462188) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 7896161338824648720460) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 855766396733407240) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244363) (lf 7969930293024530235454) (lf 3244363) (lf 3244363))) (node (node (lf 6375596059) (lf 8412724202890844700724) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 8412724223781565628506) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 999917870841004040) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 774704900767711243)) (node (node (lf 58827831894059) (lf 963870384271835190) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712331) (lf 1130534357749841932) (lf 1712331) (lf 1712331)) (node (lf 2007269) (lf 999900278654697492) (lf 2007269) (lf 2007269)) (lf 1008923970718318603)) (node (node (lf 12282405043) (lf 1026926274868215872) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 1130512369530224682) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 8781478931584518651940) (lf 3293455) (lf 3293455)) (lf 8265105201110486532124))))) (node (node (node (node (node (lf 548869) (lf 8265123215508996046876) (lf 548869) (lf 548869)) (node (lf 12282388643) (lf 918839885556187200) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 1130504673351368752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3408153) (lf 7969930278730879074340) (lf 3408153) (lf 3408153))) (node (node (lf 14161240211) (lf 1026915281496997932) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 8486466156383682871372) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451359) (lf 999881586956746760) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457357) (lf 8781623064364780814404) (lf 3457357) (lf 3457357))) (node (node (lf 1573020) (lf 1026919678603984948) (lf 1573020) (lf 1573020)) (node (lf 47833655337027) (lf 1026940570264436826) (lf 47833655337027) (lf 47833655337027)) (node (lf 2031844) (lf 747674506507747340) (lf 2031844) (lf 2031844)) (lf 918820090991050763)) (node (node (lf 102815948431523) (lf 8634085132875273601078) (lf 102815948431523) (lf 102815948431523)) (node (lf 1827019) (lf 137999849668628) (lf 1827019) (lf 1827019)) (node (lf 8121147447) (lf 972885277557686292) (lf 8121147447) (lf 8121147447)) (lf 1053962166686400523))) (node (node (node (lf 1409392645) (lf 810742495758942252) (lf 1409392645) (lf 1409392645)) (node (lf 134152768102564) (lf 1035933475868033088) (lf 134152768102564) (lf 134152768102564)) (node (lf 6510288981) (lf 1130525565012131902) (lf 6510288981) (lf 6510288981)) (node (lf 3522857) (lf 7969849215037097885734) (lf 3522857) (lf 3522857))) (node (node (lf 117659959222418) (lf 819754096684089396) (lf 117659959222418) (lf 117659959222418)) (node (lf 96114251527134608588390430) (lf 8486466160781729382484) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305041) (lf 882796790993436680) (lf 15101305041) (lf 15101305041)) (lf 3391835)) (node (node (lf 8338730055520019054755) (lf 8264979114614571089974) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 1117015860944175200) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 7231799293808627335180) (lf 15906726093) (lf 15906726093)) (lf 918833285130780683)) (node (node (lf 1351104630041640972) (lf 8043645209526441345082) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15034097868) (lf 1130496975025029142) (lf 15034097868) (lf 15034097868)) (node (lf 16711884985) (lf 7231871356900223533078) (lf 16711884985) (lf 16711884985)) (lf 8456634379))) (node (node (node (lf 221195) (lf 837764096207568940) (lf 221195) (lf 221195)) (node (lf 105015642742935) (lf 1053958868151468104) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007636) (lf 738667307118723080) (lf 136354476007636) (lf 136354476007636)) (node (lf 3506485) (lf 8781505959779352690736) (lf 3506485) (lf 3506485))) (node (node (lf 50031738724379) (lf 918833285130944564) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1053958868554301524) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542276) (lf 1071953475719790600) (lf 195719848542276) (lf 195719848542276)) (lf 3506535)) (node (node (lf 1026919682161262724) (lf 918834384642572342) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129207314784459) (lf 137999715434504) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211025) (lf 828744798566531092) (lf 7584211025) (lf 7584211025)) (lf 963872580610506763)) (node (node (lf 1062946280693858444) (lf 954865383100809274) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522516036) (lf 1130512368456482842) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1040497) (lf 8191183113528157863958) (lf 1040497) (lf 1040497)) (lf 810733702350274588))) (node (node (node (lf 918828892453707908) (lf 8412670155297269645356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639541) (lf 123153758814280) (lf 8120639541) (lf 8120639541)) (node (lf 15101305051) (lf 108856348934152) (lf 15101305051) (lf 15101305051)) (node (lf 3178821) (lf 7674737348549831868472) (lf 3178821) (lf 3178821))) (node (node (lf 1279038238836817932) (lf 9150539922645040398388) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 1008923972731666518) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 936856480001851400) (lf 61029808136231) (lf 61029808136231)) (lf 3473779)) (node (node (lf 3825524745) (lf 8043735279319965663286) (lf 3825524745) (lf 3825524745)) (node (lf 130306155323589) (lf 1130488178260787212) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 936839987327189012) (lf 2023651) (lf 2023651)) (lf 112157702848523)) (node (node (lf 7583834161) (lf 8634112156672061128762) (lf 7583834161) (lf 7583834161)) (node (lf 52232641470535) (lf 1103483074916057126) (lf 52232641470535) (lf 52232641470535)) (node (lf 3547567) (lf 6494001601647080685604) (lf 3547567) (lf 3547567)) (lf 7822338307344378200092)))) (node (node (node (node (lf 548899) (lf 1026906485403975708) (lf 548899) (lf 548899)) (node (lf 6863008549520194945170) (lf 8412679173491640680512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 1130517867491098672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 7305703377987562766374) (lf 3195163) (lf 3195163))) (node (node (lf 3556941829) (lf 1053936879261270060) (lf 3556941829) (lf 3556941829)) (node (lf 1126004372998078618) (lf 8634085144969901506636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321435) (lf 765702099425329160) (lf 15101321435) (lf 15101321435)) (node (lf 3211601) (lf 8781623065464292442182) (lf 3211601) (lf 3211601))) (node (node (lf 1335331) (lf 1035926878798266420) (lf 1335331) (lf 1335331)) (node (lf 12027736550504451858438) (lf 1053962167089184858) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1630363545429098570) (lf 855760899175251980) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1008892084880637963)) (node (node (lf 102266125508770) (lf 1026920778115612726) (lf 102266125508770) (lf 102266125508770)) (node (lf 1958111) (lf 134702925594644) (lf 1958111) (lf 1958111)) (node (lf 7986798647) (lf 972888576092618772) (lf 7986798647) (lf 7986798647)) (lf 1117015860944044043))) (node (node (node (lf 11074117765) (lf 810742498443296812) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855654) (lf 1116998268758130752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 1130534361507938372) (lf 6510288969) (lf 6510288969)) (node (lf 3375405) (lf 7969885243834116915238) (lf 3375405) (lf 3375405))) (node (node (lf 3825393673) (lf 837768494254080052) (lf 3825393673) (lf 3825393673)) (node (lf 12886466746) (lf 8265123246295321624660) (lf 12886466746) (lf 12886466746)) (node (lf 7181475939) (lf 972868784883023880) (lf 7181475939) (lf 7181475939)) (lf 3277151)) (node (node (lf 6778363941) (lf 837769593765707830) (lf 6778363941) (lf 6778363941)) (node (lf 12101460473106039078920) (lf 125352782200932) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906480301) (lf 7010501415318493364236) (lf 15906480301) (lf 15906480301)) (lf 1026919677798285323)) (node (node (lf 130304007577771) (lf 8633941019886220738618) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 1130512368188047382) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 6494019608349008805910) (lf 2056379) (lf 2056379)) (lf 774704902646890524))) (node (node (node (lf 42334217805837) (lf 8486367059599694495788) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 1008923970718318664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 882782497342062600) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424567) (lf 7969885249331675054128) (lf 3424567) (lf 3424567))) (node (node (lf 85232590957989897477251082) (lf 1035926877187407924) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 1117009264277127252) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 909828284765110280) (lf 195719848296484) (lf 195719848296484)) (lf 3457387)) (node (node (lf 88859811120685952352403462) (lf 1026920777310076982) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 138001057775624) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 972859988789870612) (lf 974947) (lf 974947)) (lf 112155286896651)) (node (node (lf 7449485359) (lf 8634040099078023069754) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 1130525562596212762) (lf 119311307530437) (lf 119311307530437)) (node (lf 991329) (lf 7674728322658879438870) (lf 991329) (lf 991329)) (lf 7822239228152575868956))) (node (node (node (lf 5435957261) (lf 8412679162496524402732) (lf 5435957261) (lf 5435957261)) (node (lf 136901614297269) (lf 126451354222664) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305045) (lf 122052099080200) (lf 15101305045) (lf 15101305045)) (node (lf 3211591) (lf 7969930289725995352120) (lf 3211591) (lf 3211591))) (node (node (lf 156132597465100) (lf 8412679166894570913844) (lf 156132597465100) (lf 156132597465100)) (node (lf 125907840311491) (lf 1026938371241181270) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007367) (lf 936857579513495560) (lf 15504007367) (lf 15504007367)) (lf 3408249)) (node (node (lf 3825606665) (lf 954863185017077814) (lf 3825606665) (lf 3825606665)) (node (lf 130305886822541) (lf 1130500272888872972) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 828759092217905172) (lf 2056403) (lf 2056403)) (lf 981901273039798283)) (node (node (lf 1450156) (lf 9150639005135377612858) (lf 1450156) (lf 1450156)) (node (lf 103367511432038939215151126) (lf 1130514568285077542) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 7969759141945038684196) (lf 3260685) (lf 3260685)) (lf 8043735265026314502172)))) (node (node (node (node (lf 1597573) (lf 1053928082228723740) (lf 1597573) (lf 1597573)) (node (lf 1387139475112869908) (lf 981890279399964736) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426882133) (lf 1130512370469748792) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440925) (lf 7010591501604692099110) (lf 3440925) (lf 3440925))) (node (node (lf 5838725143) (lf 819754093060210740) (lf 5838725143) (lf 5838725143)) (node (lf 35738356244535) (lf 1026932873683042380) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 891802890870751240) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 11476967587) (lf 1116991671688364084) (lf 11476967587) (lf 11476967587)) (node (lf 126458200121538) (lf 1117012562812010586) (lf 126458200121538) (lf 126458200121538)) (node (lf 13355938164155175485482) (lf 936825693675880460) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 963864884028997643)) (node (node (lf 128655344099490) (lf 1053942375879884854) (lf 128655344099490) (lf 128655344099490)) (node (lf 62127843418185) (lf 138002668584980) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130743) (lf 6789095455934860443670) (lf 16712130743) (lf 16712130743)) (lf 1117018059967332363))) (node (node (node (lf 73735) (lf 7084369473998944649260) (lf 73735) (lf 73735)) (node (lf 101717107957927) (lf 963882476215304264) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043093) (lf 1130534361642156102) (lf 136903762043093) (lf 136903762043093)) (node (lf 3506477) (lf 7969822195638356869162) (lf 3506477) (lf 3506477))) (node (node (lf 5972860937) (lf 7896071253637961613364) (lf 5972860937) (lf 5972860937)) (node (lf 106115691389105) (lf 1008922872280514644) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 972870983906312200) (lf 15369789635) (lf 15369789635)) (lf 3391845)) (node (node (lf 125906229436579) (lf 7896071254737473241142) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979607107) (lf 1117021358502314090) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574827) (lf 7969786150348663422988) (lf 69826572574827) (lf 69826572574827)) (lf 100060390408203)) (node (node (lf 97318390243469) (lf 102262098165818) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1130525562327777302) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 7305703369191469744150) (lf 2007261) (lf 2007261)) (lf 774704905331245084))) (node (node (node (lf 81000834017453136398098442) (lf 954857684640268332) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1515577) (lf 1008926169741606984) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 82464848642056) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473723) (lf 7231979461982978293816) (lf 3473723) (lf 3473723))) (node (node (lf 120409073885339) (lf 918833287546896436) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 8634058128869695373398) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 1071957873766367240) (lf 15906676933) (lf 15906676933)) (lf 3244399)) (node (node (lf 126456052375714) (lf 100064014434358) (lf 126456052375714) (lf 126456052375714)) (node (lf 1495239061920104516) (lf 138002265882632) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811059) (lf 792723697592205332) (lf 811059) (lf 811059)) (lf 7516782603)) (node (node (lf 4228243495) (lf 8486484160886587736122) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269854716114) (lf 1130504672546062372) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 794689) (lf 7969903249436533407766) (lf 794689) (lf 794689)) (lf 8633913981795782049820))) (node (node (node (lf 1204243) (lf 963864886713696300) (lf 1204243) (lf 1204243)) (node (lf 136351858475188) (lf 136347495825480) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832803997) (lf 765694402843820040) (lf 14832803997) (lf 14832803997)) (node (lf 3408201) (lf 7969876249829001691198) (lf 3408201) (lf 3408201))) (node (node (lf 120956816408716) (lf 8265123228703135580212) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907840311429) (lf 1117010363386036310) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 936859778536783880) (lf 16577781959) (lf 16577781959)) (lf 3219847)) (node (node (lf 1333096279248764936) (lf 8486466144289054965814) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 8707854109071898132620) (lf 1130514566540247052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 891813885987192852) (lf 1728691) (lf 1728691)) (lf 116555749425163)) (node (node (lf 3691421747) (lf 1116994970625966138) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 1130500274902138922) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 7969786163542802956324) (lf 3211535) (lf 3211535)) (lf 9150539909450900865052)))) (node (node (node (node (lf 106663500726404) (lf 1116978477951549468) (lf 106663500726404) (lf 106663500726404)) (node (lf 101716973740197) (lf 1026926275673751616) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401673) (lf 1130534360702631992) (lf 5973401673) (lf 5973401673)) (node (lf 3227943) (lf 7674674288259443916838) (lf 3227943) (lf 3227943))) (node (node (lf 12215050386) (lf 8043600170231632674868) (lf 12215050386) (lf 12215050386)) (node (lf 69823216705583) (lf 112158642667596) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179345) (lf 1071946878649925640) (lf 123710025179345) (lf 123710025179345)) (lf 3539285)) (node (node (lf 12013854883) (lf 7527109351664846848054) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 1035951067114553440) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234498218) (lf 6051207673089068548108) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 94565516541963)) (node (node (lf 24741897609229) (lf 1116992771602710582) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226405969936) (lf 138004682096660) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2039929) (lf 6789140491931134230550) (lf 2039929) (lf 2039929)) (lf 128650377510923))) (node (node (node (lf 139273) (lf 819749697698054188) (lf 139273) (lf 139273)) (node (lf 101717107859607) (lf 112158642372680) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687700) (lf 1130525566220091472) (lf 123159866687700) (lf 123159866687700)) (node (lf 3375413) (lf 7305739412282139934768) (lf 3375413) (lf 3375413))) (node (node (lf 10330573028832359645192) (lf 8633941016587685855284) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 106115624272048) (lf 1026937271729553492) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 891809487940616200) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 125906229436549) (lf 8486367065097252634678) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328519691862294538) (lf 137998104625160) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13503584177088541540398) (lf 738672804676943892) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 1053942375476805643)) (node (node (lf 792728653582860428) (lf 918836586081779770) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 1130496975293464602) (lf 14698569923) (lf 14698569923)) (node (lf 8523735103) (lf 7231952421693516349462) (lf 8523735103) (lf 8523735103)) (lf 7896017197248293535772))) (node (node (node (lf 94568470126724) (lf 8265060173910305767468) (lf 94568470126724) (lf 94568470126724)) (node (lf 466999) (lf 1035951066443415624) (lf 466999) (lf 466999)) (node (lf 9224371956933029675162) (lf 96760244633608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309887) (lf 7969876246530466807864) (lf 3309887) (lf 3309887))) (node (node (lf 119859250954395) (lf 8265096207105371308084) (lf 119859250954395) (lf 119859250954395)) (node (lf 46734412161093) (lf 8486511197877514797142) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 972881979022753800) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 3825524773) (lf 918834387058524214) (lf 3825524773) (lf 3825524773)) (node (lf 114912724082885) (lf 138004682096648) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 792724797103849492) (lf 2007267) (lf 2007267)) (lf 981896874993221643)) (node (node (lf 4362477613) (lf 8634085135074296856634) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 1130525563267301412) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 6789149501329412243482) (lf 3293443) (lf 3293443)) (lf 954848888547246108))) (node (node (node (lf 10403111059) (lf 1008900882047959084) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 954875278705459276) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701915) (lf 882787994900283400) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293515) (lf 8781623061066245931070) (lf 3293515) (lf 3293515))) (node (node (lf 4228112407) (lf 8634085131775761973300) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 8486511200076538052698) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16711999717) (lf 1071975465952673800) (lf 16711999717) (lf 16711999717)) (lf 810733698323546123)) (node (node (lf 90067113590792198824411146) (lf 8265123229802647207990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712327) (lf 137998775795732) (lf 1712327) (lf 1712327)) (node (lf 2007253) (lf 972881979022753812) (lf 2007253) (lf 2007253)) (lf 1026938369496236043)) (node (node (lf 12550840499) (lf 105560633049152) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 1130514568553513002) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326223) (lf 7969849213937586257956) (lf 3326223) (lf 3326223)) (lf 8412679153700431380508))))) (node (node (node (node (node (lf 548875) (lf 981870489130188828) (lf 548875) (lf 548875)) (node (lf 12282388627) (lf 7896161332227578953792) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 1130507971886301232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490073) (lf 6494019617145101828134) (lf 3490073) (lf 3490073))) (node (node (lf 945853788618670227) (lf 1035922479812231212) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015911211163) (lf 8634040108973627719756) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357932669026334) (lf 828746997589819400) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3490125) (lf 7969930297422576746566) (lf 3490125) (lf 3490125))) (node (node (lf 1835164) (lf 9150611980239078457396) (lf 1835164) (lf 1835164)) (node (lf 56630687899719) (lf 8634112174264247173210) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 765688905285664780) (lf 1925227) (lf 1925227)) (lf 954848888546885643)) (node (node (lf 129204227498147) (lf 1008906379606097974) (lf 129204227498147) (lf 129204227498147)) (node (lf 1958091) (lf 138000118136852) (lf 1958091) (lf 1958091)) (node (lf 8523800679) (lf 936857579513495572) (lf 8523800679) (lf 8523800679)) (lf 1026943867054456843))) (node (node (node (lf 2483134469) (lf 7822230229749414133804) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 1053947873438023744) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 1130534361105285182) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 7305793449980110340134) (lf 3195179) (lf 3195179))) (node (node (lf 1543675913) (lf 837768491569725492) (lf 1543675913) (lf 1543675913)) (node (lf 96114251522628260181950494) (lf 963886876006727764) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272273) (lf 891803990382395400) (lf 15101272273) (lf 15101272273)) (lf 3440987)) (node (node (lf 1351717) (lf 8412553067204515938358) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 123153758945376) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 7453160222693544607756) (lf 15906726061) (lf 15906726061)) (lf 954862082686615563)) (node (node (lf 1351106279510409228) (lf 8265006138411358617658) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728595) (lf 1130500273559961622) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 7305658333195195957270) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 136347898544139))) (node (node (node (lf 352267) (lf 837764097147093036) (lf 352267) (lf 352267)) (node (lf 135802505322647) (lf 116555749425224) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 765688905285599240) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 7305793455477668479024) (lf 3522869) (lf 3522869))) (node (node (lf 50031738740763) (lf 954862082686779444) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 1053958869493825620) (lf 13356277955) (lf 13356277955)) (node (lf 195719848542244) (lf 855785088431357960) (lf 195719848542244) (lf 195719848542244)) (lf 3359083)) (node (node (lf 1026919682631049348) (lf 954863182198407222) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 129207314768067) (lf 137999849668616) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584210993) (lf 855766396733407252) (lf 7584210993) (lf 7584210993)) (lf 981886979388424203)) (node (node (lf 3288719403) (lf 954865384040333370) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 1130514567479771162) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1040481) (lf 8781478923887937257494) (lf 1040481) (lf 1040481)) (lf 9150395794262824747036))) (node (node (node (lf 9961448981879765155846) (lf 954857686519414828) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 532537) (lf 125351842578504) (lf 532537) (lf 532537)) (node (lf 14832853205) (lf 111055640625160) (lf 14832853205) (lf 14832853205)) (node (lf 3195205) (lf 7969885253729721565240) (lf 3195205) (lf 3195205))) (node (node (lf 156132597514260) (lf 954862085505450036) (lf 156132597514260) (lf 156132597514260)) (node (lf 97926090784102505085681668) (lf 8486529212276024311894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219142) (lf 972885277557686280) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506547)) (node (node (lf 3825606693) (lf 8412670160794827784246) (lf 3825606693) (lf 3825606693)) (node (lf 114912724033677) (lf 1130493675819008012) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 972868784883023892) (lf 2023635) (lf 2023635)) (lf 1117004865827602443)) (node (node (lf 7583703057) (lf 1035930176393625658) (lf 7583703057) (lf 7583703057)) (node (lf 65427317907527) (lf 1130504672680280102) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178765) (lf 6789149506826970382372) (lf 3178765) (lf 3178765)) (lf 8265060165114212745244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8634112140179386712092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 963875880890449984) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1130525564072607792) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 7453277330577507614758) (lf 3277083) (lf 3277083))) (node (node (lf 5704687637) (lf 1116987273641852972) (lf 5704687637) (lf 5704687637)) (node (lf 1126004372998013082) (lf 1008918474234003532) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321431) (lf 792723697592205320) (lf 15101321431) (lf 15101321431)) (node (lf 3244369) (lf 7969930299621600002122) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 1053941276368257076) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 1053962168028708954) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1630363545429098538) (lf 882782497342128140) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85769423388683)) (node (node (lf 128654404575394) (lf 1026920779055136822) (lf 128654404575394) (lf 128654404575394)) (node (lf 1071978771065159878) (lf 138001460477972) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7986667575) (lf 972891874627551252) (lf 7986667575) (lf 7986667575)) (lf 123153758814219))) (node (node (node (lf 13221601413) (lf 9150395803058917769260) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855638) (lf 105561572900928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967257) (lf 1130514570432561222) (lf 8120967257) (lf 8120967257)) (node (lf 3391789) (lf 7969930279830390702118) (lf 3391789) (lf 3391789))) (node (node (lf 5972877321) (lf 837768495193604148) (lf 5972877321) (lf 5972877321)) (node (lf 12886466742) (lf 981901275455766612) (lf 12886466742) (lf 12886466742)) (node (lf 7181492323) (lf 1071947978161569800) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 6778429477) (lf 864791188845625398) (lf 6778429477) (lf 6778429477)) (node (lf 1663051) (lf 1117018060370149476) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 7969732107153134878732) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 98963563118603)) (node (node (lf 95119232770189) (lf 864793390553235514) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 1130514567211335702) (lf 14430150867) (lf 14430150867)) (node (lf 2056429) (lf 6789167513528898502678) (lf 2056429) (lf 2056429)) (lf 7822194192156302082076))) (node (node (node (lf 80999653353768227677749252) (lf 8633941012189639344172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076626847213796245654) (lf 117655261069384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 909804095508938760) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522871) (lf 8191246178216592326704) (lf 3522871) (lf 3522871))) (node (node (lf 85232590957989897410068490) (lf 98963563282484) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 8265123247394833252438) (lf 14161600707) (lf 14161600707)) (node (lf 15906676963) (lf 936849882931986440) (lf 15906676963) (lf 15906676963)) (lf 3506539)) (node (node (lf 127005875298467) (lf 1035927976699035702) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 138001460477960) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 1071939182068416532) (lf 974931) (lf 974931)) (lf 116553870278667)) (node (node (lf 3154468903) (lf 963872582355566650) (lf 3154468903) (lf 3154468903)) (node (lf 121510330785989) (lf 1130534358689366042) (lf 121510330785989) (lf 121510330785989)) (node (lf 991297) (lf 7969876227838769135638) (lf 991297) (lf 991297)) (lf 7896026204447548293148))) (node (node (node (lf 3288473609) (lf 8486466138791496826924) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 126452293746760) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 130849265844232) (lf 15101305037) (lf 15101305037)) (node (lf 3227975) (lf 8191291218610912624696) (lf 3227975) (lf 3227975))) (node (node (lf 10537361549) (lf 8486466143189543338036) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182403) (lf 1035945569556414550) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 972886377069330440) (lf 15504007335) (lf 15504007335)) (lf 3449251)) (node (node (lf 1333096279248781348) (lf 8043744286519220420662) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 8707854109071898132676) (lf 1130504670935449612) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 936845484885409812) (lf 2056371) (lf 2056371)) (lf 1008922871206674443)) (node (node (lf 1573041) (lf 1053944575842664506) (lf 1573041) (lf 1573041)) (node (lf 122610110882003) (lf 1130517866820010022) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293453) (lf 6789194542823244169252) (lf 3293453) (lf 3293453)) (lf 8412670146501176623132)))) (node (node (node (node (lf 1335443) (lf 1053928083168247836) (lf 1335443) (lf 1335443)) (node (lf 11363446580124630417428) (lf 981890280339488832) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5973401685) (lf 1130514569493037112) (lf 5973401685) (lf 5973401685)) (node (lf 3490077) (lf 7231952430489609371686) (lf 3490077) (lf 3490077))) (node (node (lf 5838921751) (lf 7527091336166825705524) (lf 5838921751) (lf 5838921751)) (node (lf 69823350956091) (lf 1035940071998275660) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 909817289648668680) (lf 53332690018385) (lf 53332690018385)) (lf 3424597)) (node (node (lf 12013838499) (lf 98964503134260) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1026943867859796064) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900137643) (lf 972854491231715340) (lf 130307900137643) (lf 130307900137643)) (lf 1008900880973791243)) (node (node (lf 1417261) (lf 1053942376819408950) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 134705073340436) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 6125057705276382412822) (lf 16577781975) (lf 16577781975)) (lf 125352782102539))) (node (node (node (lf 188423) (lf 7822239236948668891180) (lf 188423) (lf 188423)) (node (lf 101717107957911) (lf 1035940071326974024) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930391) (lf 1130517869235929162) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522861) (lf 8781478934883053535274) (lf 3522861) (lf 3522861))) (node (node (lf 5973155861) (lf 8265006135112823734324) (lf 5973155861) (lf 5973155861)) (node (lf 12953575609) (lf 9150593983432754987092) (lf 12953575609) (lf 12953575609)) (node (lf 15369789603) (lf 828759092217905160) (lf 15369789603) (lf 15369789603)) (lf 3424613)) (node (node (lf 99517413499013) (lf 8043645207327418089526) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175256454401242972170) (lf 128651317084266) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 69826572574823) (lf 7231952416195958210572) (lf 69826572574823) (lf 69826572574823)) (lf 954863182198259723)) (node (node (lf 130304007577765) (lf 102263037689914) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 1130534358420930582) (lf 14698602707) (lf 14698602707)) (node (lf 1941725) (lf 7969786155846221561878) (lf 1941725) (lf 1941725)) (lf 6715425576528734748700))) (node (node (node (lf 95118293049477) (lf 963864884029227052) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825655861) (lf 1053962166686400584) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 90162369560584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506491) (lf 7305793459875714990136) (lf 3506491) (lf 3506491))) (node (node (lf 120409073868947) (lf 9150503893848021368884) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 981902374027870294) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 882809985133166600) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 15436529831) (lf 7822338321638029361206) (lf 15436529831) (lf 15436529831)) (node (lf 12248998395249496195084) (lf 138002668584968) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 679987) (lf 828752495148040212) (lf 679987) (lf 679987)) (lf 136347495497739)) (node (node (lf 7449468967) (lf 8634058113476532584506) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109380) (lf 1130512369127571492) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3187075) (lf 8191264178321450680342) (lf 3187075) (lf 3187075)) (lf 837755300114546716))) (node (node (node (lf 1543675923) (lf 8265123224305089069100) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 8456634440) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 792716001010696200) (lf 14832738461) (lf 14832738461)) (node (lf 3162443) (lf 7674737351848366751806) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 981883682330198068) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 117656200806486) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 972888576092618760) (lf 16577781927) (lf 16577781927)) (lf 3416479)) (node (node (lf 1400875) (lf 8634040096878999814198) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1130517865075179532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 936849882931986452) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116556688949259)) (node (node (lf 3959857203) (lf 954868679756546112) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 1130504672948715562) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 7010591500505180471332) (lf 3244303) (lf 3244303)) (lf 954848891365916700)))) (node (node (node (node (lf 1089541) (lf 6715425585324827770924) (lf 1089541) (lf 1089541)) (node (lf 1098979476296319140) (lf 1026926276613275712) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901719) (lf 1130512370872401982) (lf 8120901719) (lf 8120901719)) (node (lf 3309863) (lf 7969822193439333613606) (lf 3309863) (lf 3309863))) (node (node (lf 14362534034) (lf 8264961099116549947444) (lf 14362534034) (lf 14362534034)) (node (lf 69823216705567) (lf 1117004866230616140) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321433) (lf 765703198936973320) (lf 15101321433) (lf 15101321433)) (lf 3424599)) (node (node (lf 15235080355) (lf 7822257256844736544822) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1035951068054077536) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224435015574619766954) (lf 6124994649384040972300) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1116987273641295883)) (node (node (lf 26941055082509) (lf 864793387868880954) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078755344) (lf 1130488178931875862) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1693419988264353848) (lf 8191093041535610290198) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 1117021358502264843))) (node (node (node (lf 4899086345) (lf 819749698637578284) (lf 4899086345) (lf 4899086345)) (node (lf 135802102669479) (lf 963886874261880904) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454570708) (lf 1130534362313244752) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391797) (lf 7453313364872084783152) (lf 3391797) (lf 3391797))) (node (node (lf 1261056277933621256) (lf 864790092018352180) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1597507) (lf 8634112170965712289876) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 909823886718533640) (lf 15772442787) (lf 15772442787)) (lf 3359079)) (node (node (lf 810742502000967812) (lf 8633941017687197483062) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14698520779) (lf 16844488712) (lf 14698520779) (lf 14698520779)) (node (lf 13503584176538450182190) (lf 747680004065902612) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 100063074762763)) (node (node (lf 1062946280693907620) (lf 918836587021303866) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 1130500273828397082) (lf 14698569875) (lf 14698569875)) (node (lf 8523604031) (lf 7305739397988488773654) (lf 8523604031) (lf 8523604031)) (lf 8043591149838238384156))) (node (node (node (lf 112160656171140) (lf 918828889500385324) (lf 112160656171140) (lf 112160656171140)) (node (lf 8120639543) (lf 1053965465221333064) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029609626) (lf 101158828015624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326271) (lf 8191237175415384080440) (lf 3326271) (lf 3326271))) (node (node (lf 119859250946194) (lf 8412670159695316156468) (lf 119859250946194) (lf 119859250946194)) (node (lf 55530505183301) (lf 8634085150467459645526) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365639) (lf 1071961172301299720) (lf 61029808365639) (lf 61029808365639)) (lf 3359091)) (node (node (lf 2617548809) (lf 9150503894947532996662) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082829) (lf 134699569807372) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 828753594659684372) (lf 2007251) (lf 2007251)) (lf 1008918473160097803)) (node (node (lf 3288702993) (lf 1008908578629353530) (lf 3288702993) (lf 3288702993)) (node (lf 52232775721031) (lf 1130534359360454692) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 7231952423892539605018) (lf 3318163) (lf 3318163)) (lf 85769423749148))) (node (node (node (lf 12013723795) (lf 1008900882987483180) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 954875279644983372) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701911) (lf 891795194289242120) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342667) (lf 7674737355146901635140) (lf 3342667) (lf 3342667))) (node (node (lf 6375596055) (lf 1008905280094470196) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 8634085152666482901082) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16644882660) (lf 675616911396077580) (lf 16644882660) (lf 16644882660)) (lf 819740897712504843)) (node (node (lf 90068884478223274941366282) (lf 8634058111277509328950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827025) (lf 137999044263956) (lf 1827025) (lf 1827025)) (node (lf 2007221) (lf 1071961172301299732) (lf 2007221) (lf 2007221)) (lf 117656200593419)) (node (node (lf 12148170915) (lf 105561572573248) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 1130517867088445482) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227927) (lf 8781505953182282924068) (lf 3227927) (lf 3227927)) (lf 8486466129995403804700))))))
set_option maxRecDepth 524288 in
private def p27873 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ac06e8229028e16a42d68eaf0b62156c2b689ed07aa3d5c2d585a90b5a275c7578435087227342498f7093db16b42d489c3028e08a45be8f031efe3e1c2ad856f011e22ac110827113da10ac0818445176508a62d685a90b563abc7818f7f1f0e08a406e81030b8e2772114cf030b5216b4495822b04523dfc7c38bc117760aec7cb8f8a9e073c0c7c94f279e3a156c2b78ef71e5a088400b80111e4e04fa7cbc4f302ad3e5627c81568d4b1bdc352490f8b8a243a7becf7d16713e4e7c68b8f014e2d3a7c8c0af01562cfa7c7c5fb00cd3e365e1814717552ea65d4814717811a5637b86949f0707dc10a428383ee0a0a7bfc2b30b5216b47c18f7f1d5d3e1e2d485ad1f0d3e2e5e78bbf0b5216b475785c1179a0dfc5e4854913d53e2621983d49f0f3e0c4d64f85979e17045e64f838b523e0c14a829b14553e0e2d48997052e24fa7c0c5d3166d3dfe14c892a9efb172c59b4f7b83ee084a7bcca2b0b9e2ce27bbcbbd0a162f1a7bac1db1ef207a47ba81db1ef207a478b8f769ef33c5c7b98f751eef2f9c0b18b4c9eeb05840b68b469d533aa45a14f738b5213cc2a14f3f838e07245f045d7806e30045fd85d701fe3cfa7b8c48317693dbe2d485429ec307dc7b04f6d97fa0e0c5fd4f6b821e13940a64f6980de01ac59e4f6782b6058c5a24f6596aa0e0c5a94f638a162fb27a1c03700ce3d0c04c4f6184263b7c14146518df219427afc5ad0ade158c78b824f05613d765f684e5185d3d6e37a85e89eb30fe42544f578b8627b2789c5591e261aca2ddc5bb161d3d56016805c8c37186c7a9c6f50c4d3d4606389e69e9f17cc37985e69e9b14d44094f458b5a16a44f4853513c920462d685ab1612279c06288109e8319cc2f0c0670bc217f22edc5db1e7717dc0334f3780ce0c2c2fb8eb38dd619ba602c03900762faa5b7c10d03292d8e16283e9061d18ee00b81948c73302c1c18c088bbf0e0c61941e99d663c9c78885ad1e2e07a45fb82b1048a3cdc5d245d780ea01ec77b8bbc83d3301460e8eb31e2e3c9c78885ad055a0ac4113824503d22dbc5b180a916c107a67a68f3b01ee01ec0f4816d03360acc02380f7006e18ec1be85de83d300dc035819b0566074c02380670be617dc2eb85db0c7217fc0f480990a9230641bf837d18360fa460a4f3b8ade156c79d8bc11dee004400b8221027e3ce45ea4f3b9e9e15bc2ad8ef70022005c110813f1e723d02602cf170b5a0ac41228c049d673cec0898f3d1d653d0e2ff86eb0bed3ace79d81131e6a30742d682ad05620acc11382451e5a3d140cb8f4902a63d0c7a88c05039a13e47a6803700f618ec037816d00ce30542f985f70bae176c31c85ff03d202642a483e918320dfc60d463b806e16ac2d4856d0ac62d4c5a485df06f60dfc7598b55081a2d6c28583e915a9177e0e68f4716ae019c2a485fb03d2177c31d4f5197823d3c5df4f439e863d3407b8bc11e9f05b45a14f4d975205b45a04f4b81ee03ec5da4f49808a011c5de4f4780e601bc5ab4f45822600b42b7855b044204fa7a1cbbf01ee2e9a602cba7180a02a45c44f4181522e0a79fc3e901313cf611c81508c1f1b5c3074f3b8b5a0ac411c8f3917a62f540b68b449e733ce45a5816b18093ce60b4816716993cde0548b869e6b16b42d48f3382360652798c12f15b53cbe11c82aa9e5b03bc78c4f2b9e3a3c9a794c6f50c193c9e2d785ad0b520704792c1c51e4704540ca4c1d9e2e30745ce80b316b90d7e1a5838306c20d7c61a8c2d187e0b0418b8f23070a3102335c6f30cd53c8e01d80fb00ce17cc2fb85d70bb61a2c337839b08f60c22790c60d1e3f1bd42fa4f1d8b5a3c6e15c82ac9e3316b42d580dc9e2f16b415b82ac9e2b15bc2ad82209e271be436f4f118b5a16a40c84f0f8bbe187a364c6f70d913c3611d809c828f16b42d58f068283050400981469e1716b411d8f09856e0aaa783c07d01bd3c1661a838318753c0e2d682b09e03044c0a84eff8226054a77ec37d18693bee00a801b027d3be677a88930b8a223a77bc5ad0b56037a77ac5c30b962242779c56d0ac60c541c484068c9f0e2425445e58bca193a76fcedf0ca13bc62be84350b4d3bbe08e811f0aed3bb606280e69dd71bb431fc6f70c7d3b9e2bf8ee69dd3162c18383ea9dcf07ec1104ee58b2a15e413785a69dc707944404ee18af20ebc21a83d48c931be43244edf8df218f276ec3ab078d3b6e04b822e8dc71b8c2ac46978c2a181e37786968bc7178c3034ed9808210746414ed78d261a8e37c86a29dab022410a4ed38b5a0a341478209031d3b4610a8ecf8c2a190637786409d9b163c20c809707d93b2e2928469068a0dba764c4131d8f0ea41e24ec58022006417d4117822e04541484ec385223b0608a818e9d7f11b408342918b5a0a42300c6d70c013af627684f50aed3aee0fe821e8233045c08c8576880b0e0c2024eb9870a2d6a444ceb90a5a149426584ad11113ae629688809d6f11bc1ba4eb58aca15c42034eb386fe3aa2758c5ad13e93abe2d485ad13dd3ab615d81ee8817102c2b384049d5712942dc4ea996aa112c5ad449b820e126c2dc4ea7827a04d400e4ea58a5a3a8e2b6855f1d4311dc2dc4e9f8236063235ac6f70d693a7623785b89d370ccc2294e99810a036a74bc3b3076a007274ac11b02b13a4e23d83ad0899) (q (ReplayFast.packedGroup 6 0x1a2c1ce4fd782c630327eacbeb1fa7058c6044fd19816058c5f64fcf87023f447e7844b01f601142d6838b070e30bc6108fd5186e0ac47de8071044e01ec1f48f43038e3f4a7e8c381070e3f3c0e88fe3089603ec7e88045006a3ef461b807b00e2019c2f985f50bee1bcc37a86eb0d161834313866f019230dc038838b185e0c7c7b88fd702f93f8e1c08fd11f9e07441c38fe29fcb01c401a831f074211ec1864fe3808a112c61b807101f600d403385f70dd619bc2fa86f50c4e18342f986f30d160e2c617831f1ee205f47eb80c900ea002c1848fdb87ba027a7b8c035021a0034087830b1ee22fb27ebc0e10b6216bc0cb8fd700ba018c017836e9faf30dc2d885af0b5a0dd45ba804d137e11f41cd4fd19fae3f445da8fdb184a3c5c0568c1a9fa30e1c7e8844b1fae3ef46108f171fc302b460b4fd78b5a3f5c7ed8c251e160ac47efc24517e2059460d4fdd9e3a303a7edc5a90b5a0a046008fd99e6a06545f8811502be2f727ebc44b1fa20e1c7eac5ad18423c2c1588c17048a05945f64fd39e3a302a7e8c2811f9f112c1c38fcd8b5216b45fe8fcb9e6a06545f681151f93057c5ec4fc78ada158c181840d0b562fe45d28c0118060fa42e08ad89f8b0dec61e4fc386f630fa7d4cc3b187217047d44f99984a308c2258f989f8330045ff844b06f62ff27dfcc250b7630822fec5fd00cd3e8614085a90b5a3e827decbb508962eba7dacf791f693eee60f8c250706112c6104fb99eda112c6004fb78a6a27627dacbf903a6309a3eacf490b5616b47da89db019e01ec3ea4fb59e5e0a045d28c010b820fa42444fb39d5a09327d8c19703d93ebe1a5839a9f5b055c0f5822705660a827d5c01302a53ea62b684790ac60c0c20685ab0b5a276c4e8844b1f4f0fa45d74fa58ab63e8e7bb8bce867b142c19e4f7983a23de27d0c50b0b7a27ba19ac1d10502002c00680cf066a060a5c3c0a7170d3e7e2e48b0e9f3b0fa47a14f9b8be6019a7ccc37b18413e4e7bf81cb17f13e2e7c581d703b22fa27c5cbf303aa309a2efc5df18713e2628589d68b77142c2dd4f559eaa019a5eacbf716fe2f524d2c10f0502065c0be49838b5616b44c182950532276a49bc5ab0b5a24dc50b829b13493e1e1ee849509253e166018b7f17bd3dfe0e881c7180d3de60ec8c029ee313740a94f61854a3d5e15981ee930716ac2d68983052e248a7aac5f91e7b1b5c32d4f1f801e019c78f85d88c571abc3154f239e3a2fe25e9c5a90b5a2f4c7918bf49e5f3cbc5e74b7f822a2dfa79cc3f5013d3cbe1408c0297132e9c0538b889e4303e40228f208cd31bac3344f2b8cc219ca793c5a90b5a06ac0c84f218542032432ec65d0d5e1842781cf4f00cd06be01681af022a04fa757c28100ce3c840644bcb97ea0a046034b8b8b5a3cba5bfc5a90b5a06a40c94a2982263cf24bfc5c3165922f60538b8a911b0a040be484f88f62c6a311c04702f9156e2ad82290422051c2b785630b5e3cb4795824d04a63cd475681c08ab708440a3884f117a188c10882290ab615bc2d4888d170604fc5bf822112fe09b45144b83802e3bda5bfc5c30c4522362d585ad0022037a311c2290ab615bc2d48623122608844bf826d1ef1188e1088ef7002e3cb42d485ad13de213c0a382290ade158c1078b7f111a2ecc3118f270499188e0fb856f0ac616bc12a8f6104260a4c32182530dba052479a86230382076c0b74b7f9dee004400b8147032e04fc45ecba1014e2e0a427c2110ab615bc2d48127109e3bdc796801704462ecc489812b1119213e2e181270422051c114855b0ade16a477b8f2d002e088c5bf88bd02562ecc446888b0b9209bc4274bb38b5e16a42d68911832a070a45ec2290b52244c488826f0b9222f25bfc56f0ac6093478e8f3894531724514421184222dfa5cfc2bb049527b634889dd8cc217c22f7c62b0d5e17ba4e1c5c5145522ae0da8f548423270c5a182111772277411485b1014e2e7c11e8bbb02c62efc08280f5036a07c22f0c5e10d21084611488ab04222f045a1815f177608f40538b9e9157156c2b781270446277411485a90b5a22ac48988bd13860a5c13c8bc304762e7c05585a5179527765a182291386029c5cf823d057627365dd8163177d270e5e080b3168525fe2ad856f04d608822eec6af0bb91f565da85c1176d1cf6321829d8dba188a114c29d1e0608a45bf81471dee2df400b822b0fa908a61148f0305361cf40a38ef7002e16a44bf8b41008229ca4bfc0a7045605445a3473d84523c0c14d85a914e601045a1429d853a3c0c7bf8f870e7a2dfc0a38ef716fa005c0568b8b05762e240b187d582a22e1239ecf03053a16a44cb8f7f1f0e029c05980b517520aec39e8b9f17962efc0b1809d01462eec00b83f502aa13cc7c2473d828e3bdc5d3801702c605445d1429d9e0608a42d48997053e0a742d5897f0e7a3dfc7c385ad16862cfc0a38ef71e5a2d0406e8075167a040c4c280a908fa2d345ad82bb09262d2c1ee806b1e8508a611489ed173e3c0c7bf8f870b62156c2d585a90b5a15b45bf89cd179a1f544ee849307ea0f545e5842513851f562d685a90faa270c5d980a28fab16a42d681030fa927364f68b7f0b5616a42d689d71d5e3c0c7bf8f87090611f44e689dd1766040c4e187d581161f525d9c5b10ab615b47c449ed8b5a) (ReplayFast.packedGroup 6 0xa9a372c1d30b5616a415f800d0692060c1a586e50a6a0e72613cc4103a630cc01a8bf1021e13940a6830d044e08ac1ee80a317692de61518fd918010d7e1c18c33063e3f1201fcfcf0546310461c835f00de01a46078b791e3a30947938c010a160a0401f49b38a6e27aa01fc5a90b5a00fc4d9481389ca27921afcfcf054630e41af8c2510262dd67f08bf090270a8c2edcf1d0bb50d7e7e782a318820d7c79a8fa118010d7e7e782a31882011407c803503b2019c2fa86f50c4e2fc41af8c010a160a04087818286bf0a8c5f88fcf1882011407c803503b2019c1af85db82c6303a1afc5f50dea17642f986f30bce0a8c02280350b5216b47938191032a2de40cb810d00420cc67d4804f0662030e061800e85473f3c5ba835f10260a8c2ed80711fc23e622edc35f1f9e2dd440982a317ee074c07d8045006a019c2f985f70bf61bcc37586af0d1619bc36c8c2703d2301c7dd8f990a77176c2a484e30a75309e7e7835f16ea0a8c6138bf689c700d42d585a9063e3ebc29984e29f5f0c7c01a85ab0b523eba613c37b008a03ec0e98c271e173c746114c2787062f7c01a80670be61bcc34585f70dd619bc2d585a9063e1514271c3a1073a11ec1a58309057e0d22151c0fb008a0a0401e81d1006a019c2f985f70bf21bcc37586d70d1619bc32d84e31e1617041518fb906f616b46138c0c9f7316a42d689ef0b560e0c01a89f30a661524604831f1f5f3f7c18682bf08f63d667d783489e17074401a80670bf21b5c32d85f70dd619bc2f986f30d160e0c2d68c3518223f0c2ed82a3184f07944f944e3806a019c2fc86d70cb6309c2e084e2984f0dec01a80670bf21b5c32d85f70dd619bc2f986f30d160e0c61a8c3f0bb6138a60bcf0b17c5204e5ba8813182e01bc0388f991e3a3ee260bc35f1f9e204c5fb81d316ea0e0c07d8045006a019c2fb86eb0c3a309c7ea8f5906f6305a7acc04501f62fdc0e9803500ce17dc375866f0be61bcc3458f5909ca15147f24f5997c62fa4785cf1702da2f9a613cfcf008a03ec1af881317ee074c01a80670bee1bac30e866f0be61bcc3458b7507060dec7ac8fbd008a03ec0e9803500ce309c7854fbd8706176c5ef4f59982e30c2613cc2717bd3c2e78e8be8984f17ec35786d903a613947ac4c1783a600d42d68bef1846043c27282b1044e05325efcf1d183d204e7e785630b522dd41c1856b09f60d7c07d80450b5a0a0440985c11f95204e40980711f85204e5f981d10ac60e0c2b584fb006a019c2f985f70bf21bcc37586d70d1619bc32d8383186a204c7e185db806a0c7c2ed48138b5a27a40a582a68bb716ac2d4848308fa0c241cd82bf06960d221afcfcf06be176c79a8fe117f120465f48163180d176e2ed8fcf06be2fdc5ba8bdf10223e2c0e681d71e3a2f8a408c5ab0b5216b40ca801b06920d2c1bd81150322065c2b183830ad613ec07d8045006a019c2f986f30bce1a2c7d48c1706c2016c409847d101e20441cf8bef09ca30c2407c5a90a6a14dc7a280c5101d2fde60e8c268bb70d7c5ba83831f9e03ec022803518062f845fc81d717be176c2ff85ad0562089c2eb8165174a3c2c5fb4fb986f63032409c5b10b5e16a42d6837900b63fb42d488129eaf2fcc224c16318210d7e5ba8fcf17be0d7c79a8fb906f6112422584df9e6a2ffc02280fb006a3de403385f90dae196c60185c10b5a137c3728fbd17e91b9679a8f7909c73d5c15144df9e6a2ffc02280fb006a3de403385fb0d5e1b642fc86d70cb6300c2e085a904fe3d6426e84df09c6156437286dd0d9a3fbc5fa85490a262cda7f7c1571f83089c7b04f598a8a14f25efc06f00d201c47e0837b181a3c9c5bb435f9f9e0a4c7c585630b5216ac5ba83830ad613ec07d8045006a16b403385f30de6179c1af85c117be06440ca801b022a0d247ac8fed818a3f2e4f789e90a6627ca7d4c02100a53d661a58197006a019c2f986f30bce158c2b584fb0b52015460b805b1027206c40b85331025305e5b4815f16cd2f7e2e08fcf008a03ec1498f8b006a019c2fd86af0db23ee45f084e50a7a15147e0435f808a16ac2d485ad180606440ca8197003604541a48bdf06960d7c011805316f52dd67e7844b18763f2c5fe81d301f6011401a8f5900ce01bc0348c0b16ea07bc15d8c1703da06d40b58bd89eb33f3c2258fcb17fa3d642d68fa918420ab47ca8fe117d93ea62fc86d70cb60df46178c3b03a603ec2b1856d0502170415382a31f52089c15980a30212129c2014fe19e3a07a27dec54913e53d662258c3700e23f3c61d80fb008a00d42d6838f06063f2c5fe81d300ce17e436b865b1eb23eec15882ad1f2a2fb412282391fc23ef27cac16502c6305c15a8c0a9eb3112c61d81d301f60a042e082a7044e3e5414080fb03a61704153822705460acc22585b117da08ac7de80a31eb204227e5c44b0b5216b47e54fcf870e0e047e74feb981e058c5f84fdd806a0b147ee4fdf806a3f7618f830a9f9f3f3c61c8c3d0b5a0e2c6198fed184a0ac47ec8c011fba3d2c7858fde9fbb0c7c7e78c39058a00d42d48feb00e2011401a866f0dd617dc03381c71fb93fb67e7838b18660c7c1628071008a00d42d480f91fb230040e880670bee1bac3378feb86163fa626e85429fb316a42d68fd896db01bc0348b6c9fcf2fd40b18be09fc7))) (q (q (ReplayFast.packedGroup 6 0x3c9c0178bfb134a01825cfc0f9008a0cd45b4cbfb02be2dfc5eb49dd867a0d3c5f08f2716d10afe2e08b0a83070c7c181803f008a00d42d5856b0ac616a40c18c2517d203ec15f8bf71f1613ec272806716162c1c2f985f70a6a1bcc375868b0cde0e8423f830c857f00fc02280350b520e1c61082c5057e19ce7f48fdc857f19b433786f50dd619e42fb833700ce0d3c0e78b711e4e2fe20c1c31f06060e44022803501f2060c7c5838f00ce17cc379868b057e0f7433985ab0b52027c4ee8019092a3d62339c04501f200d403385f90dae1ab42fa86f50c1a00fc06087d51fb22dfc1f48ba102be2e8a15fc5f70dd619bc2fa86f50c1a17cc379868b01f20c7c01f8045006a16ac2d48309057e002c1a480cb069603841cd8495020d060e07c8045006a16a42d6867307ba060c03381d103aa2fc45f083e9032a2e8c00b809e93bb15bc2b180a3173e0422339c38701f20c7c02280350b5216b4791806703a207547e68be1058a3c9c0c8830916d2065c339834f13ba3ea2791c0350bea17dc37a86eb0c1a19bc061830883070e1c2d485f50bee1bd4375860d0cde030c7f48fde818703e401f804500160b1406782811f9900fe01f8183018601bc0388f0b1e3a3d82785c37f18452f7e12282b093770dfc78540c3830600fc1c4838d0186307c4dd8c0903d227ae0b18bea9377060c01f838917be030e0c1803f071a0dfc0618c23137630340f489bf82c62fba4ddc183007e0dfc78580c3830600fc1c68bf7070a011401a85a90b5a0c7c06181d3137e26ec0f48c21180e142c2a489eb166e031c03385f30de61a2c61dc5c7074126ee01f838d137e060c5fb80c303a60e141c48045006a15ac2b185a90b5a13ec7e8850b13ce019c06389b3937626cc4f749e78bee1bac33785f30de61a2c18f80350b560b147ee830909ca0f745f184930a923d0a4dfc183007e0e1461d89e7030600fc1c68bf70186074c02285a90b5a142c4f789bf09ba3f7433681ed0dea065c313818093cf00fc1c2818313ce30ee78e8c2093cf01140c1803f071a2fdc06181d3006a031c03385f70dd619bc2f986f30d160c7c2d582c506120f7424984950a8a0e824dfc9b313c9030e01f838d0306030c4df8f3503d22fe24dfc03f071a030c0c18bf7070a0e242b5856309f63f9c19880c7137613946158be2937716b44f34331866217a60e681d717c5030e0c180c31e6a3c8a061c183007e0e345fb838507120dfc2b5856309f6030c4dc85e91f0e060c78e8b708bd316c42d7804b069e0dd42f449b98b5a30ea2f4c5a90b5a26ec4df85391371030e0c1803f008a031c0628f850bd2030c7c3cf271e45030e0c1803f071a2fdc1c28b6b01862da27c2c183007e0e345fb838517fa2fb4061c1d7018517a601082c5069e01442f585e90dd61bd4337868d16cd3dc61bf83891861060e01f838503053d861bf8c0c9ebb2ddc7938bfe8307060c038806900de00fc1bf8c27186e30345bb8f271f422ffa0c1c03f070a060a224c3250735060e224803f03063d747d08389185d3d760c18f45007d176e07c80450bb53d161c4838d1869060e22481d1008a03e401a80670bea1bd431381831f4217dc375866f050200fc2d6837f186e0c7c7b8817d032e07b460585490b7a27ca7a1c495074130ee7ae89e79e8a279a0c1c03f030630ec22481d1008a03e401a80670bee1bac33785f50dea189c30685f30de61a2c140803f066a309c7ee8b6709ba0d2c199834f1f5606040cb838d00c22dea0c1c03f030630ee1c68c3a830711240e8804501f200d403385f70dd619bc2fa86f50c4e18342f986f30d160a0401f8335184e2d9c1998183021e0e345f94c2786fe0e3461f4b67806a16ac18f83091f0e0e6a224c03f070a11240ec80f9007e011401a80670be617dc2fc86f30dd61b5c345866f0cb62d9c79a8bfd17ba2f6679a80350b560b141bf8bd917fe2fd42a4831f07423e1c1844bd9858a3cd40ec80350b560dfc5ff831f1fba0c2426e83dd092612540ab83a1044e14dc7b04b678892076407c803f16f2030c5b3803f17b20e245f54bd987123f4a5b3c1d901f20cc67e88045006a019c16283310bb317d437a85d9008a00d42d485ad032a043408a8bd10046003c03c8b84866300d403385f70dd619bc2728fdd06fe3f5a061c045006a019c01f85a90b5a2dfc7938191032a065c08680c3071230bc2fa86f50bb217cc37985e7008a00d45eb8b7300460cc2061c045006a019c2fa86f50bb217cc37985e716ce008c0af8bed16d20b140614b678bea1bd42ec85f30de6179c022803517b22d9c16280210187030c0274b7983b2011407c803500ce17dc375866f17fa2f845bc8bdd87122fea5bcc4e51fba0dfc5ff4449807e0e346018f3517e611245bacc031e6a2fcc0af8f848dcb072c0ea8be28bb701ec151c22b1e8500fe7e782a3007e2de41af8c250bb62dd21afc6e5008a03e4140835e8dcb01c47e2435f9882074c1af8383186600d403385f70dd619bc30e8c270dca303c5ee8fc5185716a42d6854913e614e44f54bdd806a019c2fb86eb0cde17d437a8627061605a400682c117ba05f4615811309b200c40cb81428dcb0e0c1af8c411866074c01a80670be61bcc2fb86eb0cde187461385f90dae196c2fa86f50c4e1a2c1bd8c3d0dca3f7c26e815302ae043411381830a72) (ReplayFast.packedGroup 6 0x26e25eac3030ac615ac27d85ab0b5a2f8c5e58c1109ca27525e8c183007e20440b18be917ae2fca408cc0717ae30422f4cf8b0bd23072198c1830b5216b41c881c91fce065400d8303008a00d403385f30de61a2c4ee8811071e0cc40b18bf290230c7c2d585a906920d2c1ce85491ead07260c1838d039203ec7f541c9830607240bb88111e7e073c5f148118b5a2044156838709be3e545f644df808a00d403385f70dd619bc26f41c98b5a060c02285a91fce065408a8bd517b207240b48bd097b3060c4ee4bd5870e00d403385f70dd619bc4ee8f6f09ba058c7ee8bec93bb2f8c4ddc15f17a520461c381831022060c02280350b521b9406143359efe030e0338fe90185060e19a818301f23c744dd8b7083073c744ee833503063cd401f8b9f9ee22dd45cf8bd517b22f5c5bc4bd998460df460f4bd78b5616b414085c113b52f565ba8efd187d2e7e5ff837d17f52dd61c0838b1861277678e833503063cd4022803516ea2e847da806713ba17d437a8679066a2e840c18f35007e01145cf835f06fe0e14613833d186d2e861c6838118792dd619a81831e6a00fc022803517423ed403385f50dea19e45ba8bf91757308c5fb837b067a30825bac045006a019c01f85ab0b5a2d9c2fc86d70d5a00fc2d58b750b82121c2e88b12974316ac2d6838118462d9c5ff4b798b5616a42d68c33180231041c182811f1230e21afc03f008a3104600835f067a30e219acf1d06692dbe1c58bad015a305219ec2c50679274e184800b058a02645d746738b5616b44ed89d308fe272226fc5a90ce50cd626f833501f22dc41c48c1e866b137c0c18f3516de00fc2d585a9066a2fe460f8bf707060e247df433583063cd45b78fb5008a00d403385f90dae1ab426f803f0b5616a42d683351e862de414089d713b6142c29c89d509f230cc1c28c2e96f32f7460044df96de060c01f8045006a0c7c26f80f901ee2dc45fb8bab070a30841628bd50cf61bac3378b7889bf060c79a8b6f1f6a00fc022803500ce137c2fa86f50cf22e846128bf7070a30841628bd49743060c79a8b6f1f6a011401a80670bf21b5c32d85f70dd619bc2fa86f50c4e183426f803f173e0a04067800b00123f7c0be84dd032e3eb25cfcf3518020e142fc86d70cb617dc375866f0be61bcc3458f3516ea2f645fe44df863e2dbc0c1803f008a00d403385f70dd619bc26f8bf7173e2de65bc8c1301662e3a5cfc479060616ac2b185a90ada10345d583e915aa0c3429c8ad889bf011401a80670bea1bd43068391060611e41c7803f0b5616b426f828113b6033c2e080791739137e2fc86d70d5a0cbc1c88183007e2dd424483e509bd2de611e815102ae005c26e80a507ba0c325b9cc1f17f62d9c6194b7181f203ec6124b6f9ee6060a061c5f70dd619bc2fa86f50c1a3f747ef80c31841060e78e818293bb3c2c6124183830627746118be9007e16ac2b585630b520df41c08c1f09f62da45fb49dd8306277401f85ab0ad6158c2d4837f07120e346138f7117de13ec5b4c4e5160e2c2c29a8b0893bb060c01f85ab0b5a27747c58b6f16d20df461e8bef187e17044ed828117fe2dfc0af8bda96df03e4022803500ce17e436b86ad007e16ac2b58563060613ec5b78bf117e617042448b0b060e296a5b7c0f9008a00d403385f70dd6187401f85ab0b5216b45b884e513aa2c2c140829b0b8230045b7814c96e300fc2d585ad18822dd45b3c2810b7e276a4eec0f90306011401a856f0ac60e1c1c0838b186e30f45f78c31058a075403385f70dd619bc2dd8b63061e2ec41ee8ead0496028a2ddc5a91fd1060e2dd8be9030600fc0228389071a0e1460f8bf7184213941628fdd17aa19b44d2c6f50cf116ee07c8183007e011401a8389071a0e147c580670be617d42fb86f30dea1bac34586790cde16ec5f58bed17e60b144ee8b668b77011407c803500ce17d437a86790c4e17cc37985e7070a0e2401f85a90b5a16ec18f8f45185e269419d83370a1600145b945bb808a03e401a80670bea1bd433c86270c1a158c1c6856b071213ec1c2803f0b7630bc4d28b9f066d16ee02280f9006a019c2fb86eb0cde17d437a860d007e16ac2d685bb0502033c4ea8075001601ec27283091fb62eda2ddc04501f200d403385f70dd619bc5ba8b7909ca2dfc7ee8fc88307060c01f8045006a16ac2d48ba1184a307c07d8383071630847c58bf700ce17cc2fa86f30dea179c33c8bd5000a2dc42dd8bf896e316a42d68f2703222dc40cb834f00a52f5619e833717f20d3c7938b709743060c01a803f1742011407c8f8b00ce2da42fc86d70d5a2f545eb43358bea1bd4313860d01f201147828b75066a30b25ebc0f917e23d0c5f94bd5870617e436b86ad0bea1bd433c80f9007e2f546168bd71e871704791c499090d2f5e01f804517ad30b62fa86f50cf2183407c803f008a3c145ba833705020d2c1a6834f019a30b45bd80e1185300bc02f4bd79fb230e419e8c00891317042444bd58bea1bd430680f9007e011400580cf019605940af828101c22f5415d810496d300fc2d585ad18662fac61a85c113b60a045b44ba181f201142d485ad070e0e2c6178beb03aa019c2f985f50de61bd42f3860d0c4e19e44d28337000a0cd45b9cbfb1e4e06445b9819700a526960ea804506960d341a78c2916e6)) (q (ReplayFast.packedGroup 6 0x1bcc2f3868b073a0e6c24a867302f2015424485331e5a2dea244c5ab161611fc56943e5976a029c5cc42a39ef20c7c038803d0ab600d41f283e7008e019c2f985f70de61bac345866f0736138c23d8bb705462fca1f3cc0309ca2f821f2c3030ac615ac27d8f7900e200d41f3804707c90f9e6018be1174a17041158992857f01c401e855b006a2f3c0ec82bf1e6a3d247bb8385019e2f3403385c10be617dc2fc86f30dd61b5c345866f0d5a138c79142bf807a2f3c181855b0b5615ac2b184fb177613942448f77070a2f341f382be891300f4243cb7f02be2ee21f3c03d179e2eec27283030ac615ac27d81d900e20e4401a80cf071e2f342e0879b07cb019c2f985f70de61bac345866f1f5d05ee0bd803d06773e340538b8e82f70e040bd827f807a01a40388b771e5a2f220bdc03d071a033c1c5838702f607441c0833b04fe2f240a3835f9762029c5ca433b807a0cc65e28147054b2eb40538b9084ff00f40618bc7028e07265d780a7172505ee1c0817b1e6a00f45de814703072e1c5d2417b839200f41c3838d071605ec07b8fcd019e07540c141c980d201c47ae4183809200f401a80670bee1bac33780c317922e842dd814716c62ec207bc03d0b5616a42d68bc501ee2fea0bdc03d0b5616a42d68bbb17c203de31d80de819f03f40808bb5028e2f32061c5a91fd200fe01a80491e823f7201ec03d007d01ee4c18936807f060c0bd803f00f607a4198407b807e05ec06185ad0562033c0e385e90702089c0228bef048a2ec45ba8ba100f603dc7ce40cf82f6030c1c08bff1e6a26fa01fc0c3007e072479a8b9f04fe137c061833b008a00d40bd818303923cd47c980670bea1bd433c803f175609fc26f80c30676011401a817b0306072479a8f9300ce17d437a86790c1a00fc14080cf00f20a942d685ab007e0a044ed837f06be17045ce42a58b5a16ac4ed85a913ae3edc61f427f8186072479a803f173e072479a80c317fe2fe426f8c030676011401a817b03063e4c03385f90dae1ab432d85f50dea19e43068149007e03042d585a90b5a0dfc1bd87d506be2ff404984890b820f9c1f289db161e121c13f85090ab21b842ea86f7054a192c0b6823089bf030c19d8045006a05ec0c181c91e6a3e4c03385f50dea183426f85d90702308a2ecc0c3007e011414080cf00f20e045ca44df9e6a0e045ff43359ec62fca0e4c1c9018617a45f5837d17dd0726061833b008a00d419a8f8b00ce17d437a860d02f60c0c26f81c90ac615ac27d803f008a16ac2d485ad13ae276c06789d500f214e45ce44df807e030c19a84df0676011401a8f8b00ce17a45f0837b0bb20b145f645e982c605ea26fc5630ad60c0c27d85ab0b522fbc5b48c3e867703e47858b70866b0e040bd80c3137d05ee0618183007e303419a817b067607a45f18c110b5615ac2b185a90606139427d8b0702be2f4c285837b18150cd60618183181a0cd419dc37d18110cd60c18c0701f2011401a817b1822076403385f50dea19e40618c0d007e0cd479a8bf510220dfc1af4335981a0dfc2ff417b8306030c1c08c0c8187060c4dc817b03d2030c198c16d02c63c5c5f340c38186060c4dc817b03d230747ea85e9008a00d45f1833100ce03ec1c48c0e866317d437a8679137616a42d58383181600fc022850b06762c341ca8a5682f70cc44dc80c3007e05ec79a8fb509be03e419a44df8b5616a45fb8c1f17f215241c184de866b011401a80670bf21b5c35685f50dea189c3068f351372030c01f80c113920e245bc8f43066927262d585ad186a2fec2a4828113b105ee198817b007e030c4dc89c90712058c5f989d317e10cd66018f2f0669274e2d585490b822c4a4e4c56b0ac630d427d86028663060c4dc803f0662060c79a8be302ee26ea4dcc0c30b5a272415889b9047209145b749c9818600fc2d585ad13923cd41c6838b16e5272606189b993720e2c4f549b983060e2c60446038a9218722ffc3030ac615ac27d85ab180e2f8c6088c0f0baf17042728b0a83930a040bdc16317d1030e0c1803f0b5616a40e48f35018607a4198817b01f22dc45fb8bf9070a152426fcc210a162c320bdc03f0306072479a80c303d20cc47da831f008a00d42d580670be617d42fb86f30dea1bac345860d0c4e19bc0bd833505022fdc2a48c3b16250cd601f80450b5616b406789d9001207840be43318b5616a42d68bcb1822275c7db89da82f716ac2d48bf917ea300c2a48b13161a170429c8c011fba0e145fe40c3839216b41c680c316e22f7c7a540c3870e0e340e48f35063e0c0c0c1803f006a16ac2b185a90b5a15b406182b1044e08e4122840d0662137c0e3833515aa05ec4e444df863e011401a80670bee1bac33785ff13a6137c60d80ad1769137e26f8fa6866b303c1f48ba686630c0c6008bfd174a0b142eb83e90c063cac18440c3870e060c02280350b520cd41c381c91e6a060c02280350b522fe45fa81cb018507261818183007e16ac2b585630b52072427d833101f203ec5fb861d0a922f8c60789dd09ca0e14583850b1fa118762d585a916262c3429c8b088663060c0e485e9008a00d42d68067066217dc375861d13720ac460e82271ed6305a4dcc183039217a41988177008a00d403383030ac615ac27d803f17a22f540b18bf117d22fcc1c2828113ce) (ReplayFast.packedGroup 6 0x16a428f445f8b56117a230c5ab08c1116e2d5845a89b715ec26d43db8afa0f6a1ebc57d07ad0f4e2be83d287b315f41ec45218b52148228dc5a90a3508862bf8220844b15fc112421f8afe087a2d3c5790b4d0a3e2d6828e851716b414544638b56118a2fac0231ec917ce2bf8eba8bd3008c5ad45df80462d622eec02316ad17660118b528baf008c5a845bb80462d322adc023168d14ee0118b448a13008c5a044e380462cfa26fc0231679122629285b8890f190c1f3c6dd0c650f9629681be86eb120c7aa82a686bf02d46ea4331894616e2151c16102ca32fa114cf1d00a9084610885ab0b5208a419885a9018a0a8a198c5a90b5a26ca151c817101e2052114cb0f0c3a14dc58341c98cc219fa0a3c5e70de6182a03dcf9f1425003e00785dd0c3d015603d805500462d545a780491e320384796814700462d2c5a08f69167a2cfc0e5803701fa00940e48f03009d0726011819703363c445a4407b80f60a8c02a407b80aa16ac2d680df002e01ec2d485ad032901ee02a81470ade158c1298023169e3cb40608229028e01ec0118b41167e02a45a6407b857601ec01185b10b5e2d1c5aa8b41169208ac199850b03922d741c0837483930cc4498405580aa3cd41af8f7303910d7e067835f07ca008c5aa8fa116b90f9602a8f3500790d7e7b9805584fe0154067433186620a5c4b0433b871213ea0bec02316b9030e2d785a90b5a3c940c840558186015419a85ad0b52065408a80231ece2d1a02ac02316aa05f401e837f004601545ad433580462d2a033c5f900cd05f606186e501f201140118b4716ae2d245a5803900e60a0408780670bea1bd4306862702fa065c0cd8199167a2d140168b3f00ba01e407080c8866316ac2d485ad1256248c199891c8187030c13fc0231685030e06180cf80462d3a061c0450b5a030c2d48191032e3c9c5bf80f9019e0df40118b5500462d1c01c827e819f011407c80ce857f172c58940cf980a16b406185a90322065c7938b7f019e0dfc15f40cf819e158c2b584fb004616ac5a38b5d16a63aa42eb8b5a819f008c5a1838b00462d3c02280cf070216a406185ad0322065c7938b7f180a0afe0118b5504ff008c5a38b57168a2cf40ea8027069e01b40c1cf0300a5033e0c18bc3071a033a0c1c38d16e1030e01e80c3030607267d182108307008c2d5856b0ac616a42d68b47169e2d545ae82810a16275c754838909f6204c5a940c380462d0c1c6802301ee030c5ad40f780462d52061c03d00ab112c01185ab0b5a2d9c5a7403d9692008e02a80230b5a0ac411c803d015a22f201ec0230b5a0ac41228239007a2df40598ba880ab01540a38f5f004501560c18f1d004700f419d8023007a030c02a8f3504fe0e1c07b8385019d03de2d485ab07060cbc01e80350ac616b42b680f71e0a18e45e28f6d00de051c06f804700320d241bd83850696019c61885df081a17cc2a489d30b821bcc57b868b08f60e7a07bc5a90b5600d42d681c901ee037c15f801906920dec1a58b8909120cc4033804700863cb45b543318be61bcc345835f063e0a962a4839c81ef00f401a80f6839300f401a814701ef2efc7a4806f00ce17cc2fb85fb0de61bac357868b0cde1b6401e8bcf177e01bc1bd838517922f3429d89d280ab030c1c1803d0662008c0618387070615bc2b1856d0306051c129805506f60e145d88bef187e30f4206822b0b820fa44bd40c381860a9479a80f7028e072406182a51e6a03dc0a3803d0ab63cd419a42a58046060c0a38b8902c60a9219ac335170e142c1f24335866a2eda15fcf2d16d90a965d180a71709060e01e89cc8187008c1c58183028e0a9401185ad0b56060c06f8017018613cc0a9427f9efe3e4c5fa40c38046060c0a3838106be072401186e5007a0e34067838104fe030a0c1c03d071a033c1c0827f07162efc5e38bc9178a072c0614023807a008c19d417b893e102207bc03d1f49008e01180f702f63cd40c182a3828e16ac2d680df002e15bc2b182a2830700f42ad8bc9179e0dec7bb40f7807a008c15f817b0b5616a42d680f707ce051c06f8017032a060c1c1837b18610f9e5e4837d17890afe01e855b0b5616a42d6837f184e0e145e48c3701be142c00b819517fd03de2b1817b0ad60c0c27d8023007a15b407b837b187e2f245f78c3d09ca051c2e08bb1081a0fa457840f782f616ac2d485ad01ee051c06f8017032a060a07bc03d0ab62f3c5dd84871eed008e0bd803d0b5616b415f80f7019e137c79a8f790046051c06f801702a60f9c1c884f9071d137e01e82bf01ee033c0bd8f8b09bd03de01e855b1e8a0e241c280f70a1630ba26fc5ab0b5216b4011814701be005c0ca818307cf0e0c1524183807a156c0c184890a160722011c071007a156c01a85a90b5a2f145e783831eee2f1c5bf8f27032201245dc8b65032e019c011834f1e9e014a15fc56f0ac605ec15f814700aa16ac2d680df002e0a8e7d9815080ab16b42d485ab01be005c0ca8147007a156c02a8385054603f45db8baf066b142c5d242a39ef200f42ad82a307ce0cd42728489976e0f960538b9c854701c401f81c880ab051c2b7856304a60c0c2b584fb0b5a16a42d580df002e06547bc807500323c64070831f00e20e4401e855b006a15b4067838f081a0d241a583e505463f1c02380670be6)))) (q (q (q (ReplayFast.packedGroup 6 0x5c265fc5710aca102265cc5050a0612c426d4c758c7e086a620c473168130fe18d8e5a968b0ebc2398b44987b14b402d837898770f3421d4c39825e3dea61bc131099930ce6658c31863e0c9472b4c2f9b7e029c6ba4c2d984e368a4dfc9bf00a1309e0538d5e984b14ac2dc4bad814e2eb2611c08f079530861f18d96983f37a40b48e0c98371b341094c1782b6057c6614c1582c602d46aa4c1398ee02ac62e4c118b2a169a607ccd31b8a029c6bd4c0d8c7e0852605c46b0b71237e0478f830c8a19bc5d446e582c6057c6f746a182720892308c4e5197917be0478b5a828f237c0ca40c980da03ec071844b0dca051c064445585820c6418440c980f2038c065400988aa037a001ceef02a10006140819b0006032400080090bdd000e308860f0c5617b43508003009d17be0e385ee981303bc02e4c07839e0532601c469067e2582600c09f04a5237e101828c8fdf237c044808f0fdd237e3e0808b11bd2ffe6ac8d5b07c634f25fec5ad0b712fee1d78bf98b3615da5fbc2e107961a6434e86390c8e132c2aa821697eb0b845f9c4ad09892e962a7855117492fc62d4854318392fbe09782170c86191431c866f098e154c1e34bed8b36100a5f5c2010445143629984af0a192fa6296805b03812f8e017806497c3382470d850b1c452d4e25684c716a61af25efcdb31c1608ac71c4bdd8a16384a5edc08b17512f660208cc897af04b42664bd583da0af25e9cbd31a520d346924bd3869e0d446e64bd1858a3c7a5e6c43717252f2e33783c49793131c5e1c6390c852efe0fa8ed4977307d410a4b8588da2e125dbc53d0c1a3e3a5dac42b0b3d2ec60968b9c975f109476e4bad975a02bc1158d66975b31840578d7c9757163c76d4ba98752105c1e34ba7875610940478ba5878e2e8e10a8ba18c8e1a725cfc6610ca92e7625684c6973315fc2dc4b958d6e08ba5c9c5930b4d2e4608d8152971f00bc03041218242048c2bb4b89822a0632518c5cb0b8629da516cb87146217142e48a2c94632cec2e98a30970f172c2e185cf145d2e162198b4096ff12b426546eb80621baa5bec34f069a343a1afc35f16fa029c05a8ddb0a1636c25becb7d015e35042858d4e96fb35ac2858d9296f702ac63a4b7998ee31740558cc296ef00841a7805096eb112c19b45ef833617ba5b9c329064a373a5b8c5e7009d17be02785ef0c452dbe018801c96db16642bb4b6b89b614a42958064814b01f40524b698b2a09b42d34b67837201825b2c2a904060a2a5aec4ab098d2d6e1d48411078d2d6623685b896af11b41e94b55876e1172180c43916a10be617c801506012d4e32382128f3715cc26d47998f3617143cc4b5188ce0ec41ea4b4f8d2a1ad4262855307892d361d883d8969704e41114b4983fa088a5a3c0d501e92d1617883d896870ebc1eb4b41875e0f5259fc2f109b52cf676f8f82961b14d42884b098966146a583c469068a116a228c47d08a12b560228049139a0eac3538607078d2b4e305868c942712dc25a801c93d70ec422d49e7812203aa4eec6370349276e0c4851c93af07dc14249d58092010c4ea49d38092011c4e949d5872e0d624e9c4ad0a2527361d58452827f004409f49c988d21182153c281054d26fe7ad866c937326e465c81d9198926ee25c851a937307340e58cde936726cc72683271c8d26ce18d83211c95260e03e809c92c312441db845a926f01f406c49318a5a0dda495c4551d31248e1db84650916116a48ec141028607fc11048bd80da00a41a980528dcf148c37340dd81b20374042845a911b3aac08548178572042240ac4c10aed204e239857d0b710d7e40980a706bd204e6a480af1b19204623a85b885a30b441678576901f011c0e88eae8fab0b2c17d444d8d4e11320f5c2b903d51be60fd821e8def149428f46f5850203e406446f3857207ba377c2c106111bae16582fe8dd3091c12185768dcf12cc28f46e586a60142371c47307a91b8600d81448dbf08740a246dd8b4a141236dc01b05f91b6608c81428daf15e42dc409987d20262369c6791fc51b362fd863c8d8f0b0418546c38ce617fa35fc2c705fd0b3607985b885970b3416585768d7300b40dd836d00c11ade324863c8d6306ec2dc46af89ae16e2356c251013d18a62d2850284a3166c1254249849215a412842a18c523cf415041838086060a350c047111911260388448867b012419e45db83aa176a34fc03b1ed51a6e23a8ebe8d23010c7d440c9808a0322029c04300a505fe023817e81970114065430b80760c2a027c043009d0ce60248338861300ec184430f80760c3a186c03b0619033602280cc829b00e40a64099806e026219bc049066d014602180508303011c0c046878dde1b8a342c6ef0d3d1936377864c8cff1bbc35b462f8dee18ba33cc6f31f3519de37986d28cc71bcc33b46598cc61962323c6630c8d18de33186368c4b198c31246198cc61862304c6630c1119ce35886a08cdf1ac434d46678d621a1a30bc6b10c2d198636e86cc8cb71b74361463b8dba1a1231cc6dd0d7117ee37c85fa8c671be436346278df21afa30fc6610db5187633086908c1b1abc36c460b8dea199a2acc6e90ab117fe37385588bf71b7c2ac45f988ea3b822fbc5931de1088e2bf82228a3b16a428e428d8b5a0a321eac57d07a911762d5845c8a3f) (ReplayFast.packedGroup 6 0x80c154828c9eaf00b402f4f55845a1adc5dc4f4f978608627a5c66f07953d262c884fa9e8b3a5c1ea437986f60de27a1c47f15a13d0623982f307b13cfe365867f17e53cf679e85d10b962ada79ecab50b9a2b22797cacd0b8a170c5644acd9596172c5664f279e4e3cb62e285c715693c9e56585d115713c2e75d8edf9da2171476bc5c316493b4675d8b29964e172c5944ebb8b8e17442e68b3a8ec33abc3b04eb98b8a2c8a757c5c70ba22cda709ce1311ff23fc2e289029c27171c2e889169adf00540a24c3d88de1b5a5fdc59708052f3e33786ba978f01f406d4bc58dda18fc34a8215177b155c1e34abf958a14dc55f4bbb8a6a14e45364b9b8a6a14e458e4b97812e3b625c6c5350a722b025b1c5350a72242a59ac01d04162c861dd857696130eac4e68ed707891b4e03986d294d7275c76f8f7a941329ac50585c5141129ae2e485d31595289e2998ac29433239c2e288e289cf0c1c2734515895e14e428a4765852e273a2eaca190ba617543b24a19944e171c2e28a18944f28bc2e88a1a93bb045426d49c385c23b22407c80f0b923e02444ca6b14e1203e4e18a268f43191c10a425b84b62ee23cfc2f50f3b04ec26d47959032024456447939efa17142e18b348f172e5c5c685c117351e1e3c385c50ba6230a3c3c9170b9222fa3bac5c30b96245a3b7c4230b8a172c48c47679636171458b4765964e172450c4761964617145904423922e170c48a44118842108c2088a508ebf04540a241cb8b86240a000c1cb00011d5e07c880e8eab14a444442a783a20a9a01fc071007d1d4e0138d6e8dcb0594372474d8afa2fea34fc1d30d3d1d2e01d8b628d1311ac344454588ce151239fc11d1e151c860188eba8e3f11dc61e469180d21a4238ec0231d7118b60228049178e0e0c5e28047177a3cd45dd8387179e15ac2b1862c8e3707f414547198a462c22318c4ef1c25152e28b836303660d6e368806083470d6c0d185230f261cbc31880430092011c293871d026206942a586348e1f0b241ec46d18026063a367c78b0b8e1e92344c0d508bd1a0606a845d0aea0a42333c045008e275a1adc1a30f3a1cbc0d1835a8c5b139427d879886b718c4316834b0a5e012402386670f460d6c34086330a2612bc341c4fd0f310d6e33387a3008a0124021835b06b21a0c344878b0f4a17243a48ee502061cfc38780e983ea096407480891da11a261c987548d071a0c3ba82dd0ea91a0e21c875507261e2a333c5c30f4918b602480430a561e4c4e986cf0a97199c1ad82df0ea9068e397854b034617143d0454b8a46149c397854b0d1218dc2e286d08a971cbc38981a30c6227542a581030e5e18c4291804300920d6c31685270696018c34187ef05ca0224383462d8092010c318835b05b2068c4ea854b0b6e18b41ed47138b8a174c3a546d18086011c390879702620692341c0490086011c68385171a2518b60d186310092010c21c862d0a461b442938719072a0b7c1ac86830cfe1c4a38cc5cb0ead1c4e26681310e3d1b462e587948c5b172c3cf454b8c6216dc0248043008e1e2429385230e2e1e1c09881a50c5a18d4351866706b60b64172876f07b2011402483a70762114c3c0454581aa3aba0d1c63103460124023854513a62c34390852b0f2d151631881a30d9619fc2e287210a561e5c288c4ad0ebd068e0248043008e151428886d10d9e18dc333854b0345151602180470a8a151c0d145458092010c31a86670a8a0d62318c049008e18c4291852b0a521d8c3b287130e322c343b447198086011c36886370e9918c63188043008e1d8429685250e321e4c3c8871b0e9b07840d1471b8092011c3168633161a1e5a318c043008e18c438d87650a4a1e7438e89d302622774368471b8a5a1d92318c6310e36149c3b346318c62010c0238131034a18b431989d30e9a14943a9471b8e26149438d471f8b961c7a792c20304953c8e0478ba88c6318c479185270a4a1c4a791c6310e361d9e29687670ec51c6e38d876793a612b4365867f0ebf04bc2634631808a0124021804702620694318862d0cfe1a8c31984c7099a274c2a982e108a6172c2e8875f0a4a1e7c3b9878506021e223afc75d0eb21d7c18087669e3b10e42d3472f9e3a1cba2a5c54b06b13c7e2e8872e9e3b17143984f17802e00440a24f118022006417f8c4105f93c2e11a81549e0b044c0aa4efd8aea093a778c2b7055d3b6e0fe828c980f043c6034ed585ca2dfa75fc46d07a902de05b8c5494df29ac537853314e529ae29b853514d5002604280089d7706a426c811502853abe1d8845c830701b40c14ea9897a00726bdc2c3069a0cda60fc11b031d1f0660f81631af51ece3e087a9025e1eca3e0c12b025a1f02709c5650aba15ac2b88ad39dde054a305c02f00b9115663580ad1a990b9e1918353005201b41608ad308aa19b4759860b0d1e0b9c212839a95a70c8c1a9802900da105c20c82e715a60e6a706c417083237a620f8ab69bb7056c6384dd588e60f626e8c15b198137361d583c49b2f115c06d4d938ace15d41294d8d814e37426bdc15f1be131fe0558c7e819311d45a0402b805603226bac57107b135be0cf80529ab3058c6b7439f8bc20e7a6a7c131043633d65e184cc98a333d41a88c509a9315ec6a0c5291d4134a62cb84fb0ae21022692c643053a)) (q (ReplayFast.packedGroup 6 0x862365c68714c917fe52a8876889b17547bc85ef0bfe400455688ff0ec23c9c80384ad07561b2c2e28a8f15c2261c199844c8d9712b4572887f13162a442c7813103ea3c4c76a43ed812e0fb22ffc5ef0baa3de43b08f27095a1b2c80383ab2002384c55c869d0cde191c2ff85c510fa27744c345ff95ca262c2c781f50bfd1b2e3b085ef0baa03548058ff50ace15c42ba829102ee307c19f868907120e3427d8b270a1e1b2c3038ab99c263c9c55c8f230d87171457045ef8bde406c2ea85ef1fe63de47d186c29d5f04c480946c38ba2171c7098eaf15ee266c58984ad0b1e11ec1d681f50d853e8e55683b1201517be2ea8f790bde3fcc7d185d10b8e384c565899b1f6a2c4a7f0c2e505c228ea7d1cc03155917be2ea8f79200217ba7bec1f504b23d9a2f7c5d10b8e384c7578af71596266c0fa84ad0b1e0ea42fd86930bdd1136241844c87db0fb42274f5b84da0882556c57903e611ac2978bfc94ab23d44be8a55155a04c412c808f1ef93b5e1018fa31e491a1e17084291eb51136343844c9737005c76b4ab995722b947918902964f2e6c7f08b26a03715e40f9847517fa405c297500383ea0964801501990e627744bc468783ea163c343501583ea023c80a501788ee3b8280ac42517dd3b3605280a1002e082c7d046c38d863b32809c12f106129fe1708a7ea023029c6db450f895a143a807c131034a4036243821aa017035419f89c8a01304c45a94fd584ba22527e6c63f0c093ebe257858d0a6613a60a584e887db3ebc1f64fcb80360f027dac1f504b22e9a1aac33306a9277612c81311ee1259e2108bca8f43259c04b8aa286b70b946e682d3979e13320f9cfd51dbe0b4c793900103e603540608fd51f6a384c3b090071f9a0eac04786a70c0e3f2a0f9c2d31f6a3f542ea8ff51e4e0d6c80383ab1c26023c13187a10b6e27740f982150c8a19bc7e5c3c7079210a47e585c514c11e867ea85d51ef23fd470982d31f6a3c9c1ad90070756098c04790091f4215d40f9856904161e8410a86450cde02741e3840f1fb3101c1c484088f4315a40f98a4d087a0f1c2d3869d04aa1e827e6d0071fb23f342e28a8ea013004c7e75007960617145804ff583fa09c47fa500583ea023c16e8ba2a007023c10a4fd585a63c9c7da835b0ba2171c54e8b131d5e3f5453b50019fe61752769c42d083228fa526c429082e29321adc10906b63c2c248846b01aa0b4c1c28ed308c20adc2b3843d0b4d3ffe2168a48919310a44644ffd810202827fdc399008233e27fccfaf1d253fde1dc85769feb3b0c10f4ff383fa09c41104ff18d46113a7c3c1f51f0d3fbe2e288689f0f04ac7c34397872e0e4c5234fed9f9e3fae01780f49fd30eb423d8ecc9fcf307c7f2c23905151436199850c9fc70abc1464f67811e3d9a7f0c533163d3f665488fcd160527764ee82909faf0b74764435b81aa11ac1ad845e975f1a9c303808f175d3f467e884da9fab0eac199842105ba0e4c1e283551fa718ec34c4fd18b6e3f3e03080f49f9b0eac74d49dd93ba063c17dc01300360bea5b6c57b09622db27e5ca9105ba29927e4c2ed09b53f161c1840294c710942148a629d230e3427d4e0d983e37a6748828a882337a4208842f1c1a2aa26f4cde91f923f126f4cde915413f2620a84271499370e6e18cd1014e35e27e2ca6308262b8a7dcc09f04910b4e7e282ef05ee0b4c0fe8223026a3ee27e3c4af0a66143a7e2c47505a607f41ec82231f870ecc7dfc3b51d4d0b4e1698e129f7b3ef447c847b11e53ef623f847d11d13eee748828c9f733a4400e8ed781a23e82768c41f08622932748c20904160072747c383013a10321bbc37906ed375e12c89848a8b09cc2d342d388ea0b4c1d8854501aa1c3e1c2846085a70b4c3878ed105a61c3c2e285c71dad1c3e2fc849285a70b4c7da87610baa1c3c7688f79074a375c2e88b13153a29dc2fc833307262bdc23d8e909baf17e45488b0313162b94199825914ca10745938a9114ca0e941ca8e6b0b4a3a3a387c57b0b5a11d42dc8fb50b8a171c2e18b01164a2a3c19984d51ef2261c23a870f15c2120c04b80a31bad0a3e0bb828e98030aa41018c009f6f04ac109470f875e10d41e942d388ea3ed41a482d30e1d3ed62bd85291f091a062ca820305160a3460f80d118010d6e2358681067e0d6a7b6cb6505523db26cfc1411b3d3ece16483489f5f1a143534fad81823d6212dc08904b53e7e2d68f9e9e8711f47a14fa98b3212f42bb4fa7890611f45714fa5808202fa7d1cc1f05153e762b885671f393e860c782909f3f080c3a64f9d829e13ea7cdc48315b53e662cb85769edf3dbc5bf4f959792086a7c9c03107b127764ee818e9f1b0abc1454bcb85c22fd45e586ba9f17173458d4f89811e0f1a4eec4b713b93e1e12b82129f0b16b47504f8180620bfa5a7c2e5169d3dfe1728f5b9eb61a641e2428f81820a3a7bec42917ed2e8e5d183ca9e973d2c35d4f7984062d94154859504de307c1254f778b2a09bc1254f7385ca13125aec6430c722d727b8c1f504253dbe5e1821a9edb307c7924f6b8436086412a85570b4e103c1e38bcf098d3da62568bc89ecf2e8c7914f658d3a182405f4f638af22ff27b0c0971ebb1a7430480ba9eb718e45f9468188d61a020e5c5cd03950d6e1ad8b4696332cbc2e38b189eb3) (ReplayFast.packedGroup 6 0x26607f8098a07712cc28e46758d2a19d25adcf8317422d6a76ac5730aca093a706c1f70bf5276e29389da967f016c76a479f8a5a1e7a3a9c529167d01ae0358752986b11ac7064c15986a30741c1805486e7057c60a437186e616dc1b8444f818a113a81cc12702ee06f281bc0911f0540d610082209ddb3bb47678f82a0670eac04583c70d2e3bb26e1c4551b8540c628e8e9f09f540be1c1837d06dd40b604d8fd8a057026c1274ff59f6a3fd2000c06b0001258623589609fdf0bdc7f75029869201527fbc01d01a23eea16bc3b905ad3dd62cd8ff68ec309a43b04e33827a406a0d0c179034137b67ba83349a6b16b442d4d3385de0ecc1ec4b218b2e2c82697cd2f1c6634d40ce8df49a5f34bc0cc819f1a6534be697819b1bd920ce14c82971065409e19a8f7500a938360698e0c97f30edc5fc5025822a064a811c1fd044140867ac82b71db609d222ac455016602a4641501f8082339a80ec17914d504fe00b813e8cbf0b2400e44b5869212d416484da8c3f187c32f4dc98a1605fa47ec09f049d1bd66688e4102c6387a32ec1d1050223f2153c0790dea19741534b399672224a356c6ad049135f66e48d7ca0373fc411050198b32402e7da85769da30a5c48d49a1858e3fc2372c9a119221b946f3442f885e3b420b7c12b02dd40260958f7aa003093c7ffc0810aed2ce659c817913e93fd62cd8b209fe307fc100801c9fdf0bbc5f54fb5840a3ed27bcc3f30aed26867bc89a09f6b081c00e4fa3885610bc520454f8a9e0f12531ca631ffe2ada5f5cbeb044607fc00e4f7982d2056c6514f6f8b360eec10385769ed711d47a24f4f938e3dec4734921852e0a644904dc99b92029c66e4ed3884a3b4a4d0ce0b0dca32da3b0c2630ec124ce4d0829b12653cfe2ca8ede9e4311c436b4f138a4e16a42dc4edf840e092a76ac47712613aa64cd829513e52aa655485d496d30e4c5b44e0d877e11726cfc5c313e52da616e8ab988423a0a554c57b13ed281e0c484b30a4e27e628f83870a3927de29385a910b711c42dc468190b610a4340485b95561074525485790b610a442b485b940e10744fb4857882e27e2340c41714a5048e0f981030245078e42d85c510b1048e42b8123081e078c3408a2c90af203c262812303c6215c2568ed50b362824516878702622e7435e8647011e3daa42bc40f16d228b242acaa90852105c52848519592105c57a441590a2109c20a885690a3218c20d885483c728b40f184c5898a17242e28850898b22442e9885283c707cc75481231dbe2ae4407840f03e611c40f185750412082c7a083d305d600720f1c4ad081e07cc23885ad0dae367c1c683891d7e0f6c15785670ae20ecc16c82f30516169c706817704aa13ec26285ef0d7a18dc3238787026240240d081f503c6406420e89509dbf3aa476a8ab903e53b5676a812283c7078c29a853314493aa60fe8ea904453b565048429082e3b365278ebb8b8a294a554caa9083a2922754c2af1d821c6a747ccf50425048e0f981030245375e04e8408973716042c18af68a8b16042c2899a873f16742824123824628b219fc549073d048e6eb8b9b024615a410185448247375c19f81230d0307cc23885ad0dae14bc74786810b2a169c11c8ea9071a0f542b8850107123d22754cd9f03e53a3e5c281f2824707cc19f84710b5a1b5c6eb852f1b3e0e341c482af0516307c0c781231e9214026ebc33f03e610e45164d9f88e2367a6e6c2c706292e6e0f98103067e2e6c0fe8f5b14592e6e0fe8223173607cc2be84710b5a16e42978dcd1d7e0f6c1d982f3003a04547c64dcd83fa08840f9843904ed367e1ed83650951306e1d583a915ad300e0fa900897ef1bb42cf4bcf8b9e172c4284b7f811e2e92489c0411935243e4878912964f023c5fb4b238b8a234257fca770b9227f2273c53309cd2b964478131122929e653c85c514e92ab65568b14957309cc5e649dd9fde219a19fc1f3067e2774559c10314592ab62e28b109523040c0f9468d934a1a3219fc1f302060cfa547cf7d11a10fb624183ad07d90cfe407833f14120eac5478a910b922f2c4fe4a91979629da547c5d30b8a2f2c4ff433f83e6040c19f86898d122a362e485d316251a2650b848d8b8a285219fc1f3067e12343444a5585be2f5a4eec1f308e216b429786d6930b11d41ea425f84ca097c45048ff82623d3c5bf48fd80f23c82460c3851d1d21fe2cb8577097712ec754487b81aa0a323b3c01b02851d8613388c083e707cc76f81f31d751b0e5e78dcc8bff198c2f345ef9e7e143a1f6c58f07d911362f7876683e711340f98767089a07cc2f7c5c70ba22cb2226c44d08ea3b842ea844d1fe617bc7bc81f31f463b3424985ff10f62b7c47e898515fe2c8c09880970906367a2ffc44d1f4617547bc8ff30bde12b470990070ec204c436183ad0bfe262c43bc5c5130d17fe0fa82590bfe306a361c6c315c91d8643f85c510f917fe2c4858f15c911362f785d51ef23fcc2268aad0bfe21ec5598a8d11fa26146eb8aff02620eac17281f5011e084c365cba1079117fe2ea8ff3089a2ab42f78f790bfe3c9c70983ab011e1b2c2e28a8f10fa261c172813104b23dba226c44d0ec11b367f8863c889b17542268ff30bde3de42568c030bfe3c9c70983ab011e1b2c2e2887d130e04c42c481f50d9a))) (q (q (ReplayFast.packedGroup 6 0x8d411f81cd09ba13bc6868cff0aee03f479d8eb306160c3c3a5832106360f7468c8d171a1e27a42d28c3a801b0604003c00b1886031c688800d09ba13cc68d81cd0a9205a40b68d031a16001c5148f01047a14f46868cff0b8203f468c803f04f500364f1800b9a12002c0068d1501323414063c4f90235026604c8d07021e073c62181651a16003468a8d231a12002c01a838907060e2c68c8d131a36031c08e80ff19fd031e0238f8f0c563ec46e440999886057c6818b7b1a110036684837d0017344420081ef001a07b42db83f118861fc42798d1b001634541bf837b1a32344c0638245029e026415c8d071a1a074c28585c10a7e187c18140c7a0a63c040e1400b9886031c68c800b0132341a200c1ed188610040db8d0302d63ab4685440196c22d7c2dc43f183de0fc4006cd051886059400643f189ba3bfc5c881ed038614ac28043a19d663f6c184433d862e1b1a122c0ff0202091208dc38b02363472186c4b309b50c0e7e08150853f1264682427b870a344a0d4c519032906061be8d14829b0a340ca411d820226a411d8d0c823705345b08b5f0802346408e811f07e2345c08d8d1b1a0e074c0238d230706344c290850b1886125c01a832914be248c5378a7314ae0e8424285e0829b006c18a410d83b23cea04ccead03da342c0d4816b1a05003615d8d0a8017002c08086f31a19002e18f8d230076074c02380670bfa1804795800d021a13946828157044e2dbc67f83e900160262086c04703a6003401d8d231f1e3c3c2fe8f2b063e316c1868cff07ba2dbc68289ed0145003601d8d231f1e3c3c2fe8f2b063e2d8426e8fdf18b60c340068cff07ba027c05182070102089c33b8b6d029a340c78b8d05047a3b9a063c1ed032e07bc298863106062d845af83851b06344c7ee866d0ce23d4c4d2860d021a13dc7778d0703a6142c19e803f0a7e060413d829f018e3434680800904813bbe0cb83851a263f743368f53021a06a4829811b035a340c83489110552343433b81d919fe03f401f410d9722054c683810d1b93074c6e44d8389ba310c6c18d051dfe055c0f781ed1a061fc429584ff04de05ac6854d8389ca0e3468d4d2380e2310a377c3170ddd01be0378c429a3b13e40a94c5b87d20c325bdc1a903d92dbe77f81570cee340a531c2c306711b4e2a486d2848b33fc1228d0c943f01fc7ff49e9863e0c8468a849d1a2d1b562e18fa68cef05ac0af8d0b047a3412240c2cb16dd001e24c8d0500e619dc34586d51d660c7c1d0800709ba3bfa003c31f1fbe3f7418680071a2612041c28d188933058c6214007800e07342a48073007617f430e84990741278e6218eff02d2340a24cc2c51a260e1424c8d189353027403e8d0101f23bc46864283967a0a0a0bdc17b0819269e4d38ce7063e3a0a4d3c317063633e249eca63127710c47d14929901a2af44f190331609249e49e89e9052a264a423c98f143e0a544f14841908224ec14d89a890830a6414b892687ef24f414c829712510fc61fb83f10aed20ce419883510820a6c4294833906620fc14a884688030ff42008eee927324e414d89a6904f2dec62d4199904e06740cc8d22904f34740cd8d9a8f5f004c02f81bc8f53209c3d7808f0f51209e044808b104d2df65be8d829b1742146c583511a2942161a9834d1a2527b6113869e873b27b41ce47f197223bfc0e1400b80160c223e1c7f1011e1f0a768c08f01161f22492c29705322492505c2991da1271e4b689c7052a282a804c9d112f60a545084f99875e3e62750c3ab01160f1a64fc52d1d412e562c780971729121e80484870341312639e8f7a988f311c64f8c450332312264fc19b033a323a646cc9f0a1632ba623cc47191a067c65850839a4a085a840c01b003208326bac47305e235d43a949c980320ef406c89c88f3b14ac17b879ca0ff017c0e1507d896e04cc3a94289851215da83dc5cd0b96261a83cc57b0af2141247dc5c3122d20ae47d812d10551b8601886e105fd21e6097812b10f140f62aa8212956f03547ac4aab83122d92335c5c515551996335866486cf0d9c61449bf80da40f41a789be8feb20240488ab68f8f1fd404787c6a0ef0c4c20550758b32094a142c1f702f20a12839c52709721472838c4731eb513a62c684e882df1cf40b746278c4e18f2408c57d102141be097825703ea2d4a120c4fb000609042bb4e0199320c8470046db80261b6a836c3251c9541ae23982f107a53fd67fa801ca0d30e341c289baa0cf052c0fc822ca0cb15ec166836d0a562e3a831c57d0b56119c2dc484388ca11c406d4821908604bc41049ab88ea0f6249eca2513560a6c49e48a188e60f6a3b2ca0f0eca2bda41dc12b025a241a40fc81f114204ac41d481f825e04b440f50619b6e31dc1908db49dd7170c2e5881a81bb0a1c06e441b8836160c132859f1dd63eda82fc44701b54176090818ca0b73c6413f50598282315a82bc01100320bf282ac5271e41414e08d8150a0a301f404f504f8542050281dc523207530360478c0ca09b02445dc504b81160f2a824c5750ad2101a7adc5a90a4a1b5a37cc1fb1eb5188e1dd8408854309ac773427d84d61be2088c27d02220a843114fc5870a3f12823cfbb00fa0072822ce9d020d410e29681f0854b01cc152504188020ff4090503f9dde055281ec2c50611) (ReplayFast.packedGroup 6 0x232e095812d1195313e69d8c4f069e0d3469b4c4f9cb20d4c69c474b8e9631441a68353189d34ee69d8e6b06a2396a7dec0df01e93ec623a8b5107aa0f6c1da83b301be3fac17e4fa9978612aa7d3c0971b9d1b0636486c09f4b41441264fa38a5a2e627cdcbd1134a048a5fbc23b01452d3e5a78bf69f1314b436b48478756023c4238f889f3312e48184f9588ee3d6a0d0cb9d03421af2520c39714813b2e00b8fca97c70bdc1ec4b5f80ca2f8c016830c81ff2d7c76540dd88d20d1407f80dd08bd3a7e2688576943f287c04f4c4d8972149c2908e9f1e911d2e3a58c4c89cf12bc2734f8f827207127c5c52908de2e62795cf2b04453de6111857513553dde111857507a937466558dd1193135766ae8c5d02be35527bac08b1a7d069e02681a69ee7155429f4f538b4e159c62d4b4d88ce2d3279dd0111ae1376e6ed8c729a8702d40578d429b43057c6d04f37988e34bc057804a9e5715d41ec4f0f8a56204277ec05b08a93bc62958f209b6f0fa46db487b83fa21ea777c9ab1da715d41104ec982c2323a75bc5910b4d3ad623684a8980305a46564937926e01f460080a49d5f00c448e451fa0ba147a44fc1f903ee227a6f7cdef0b4a37d2747c47507b51ade35b82309c9f170c7c5482b90f220aa405c8050ff6120c4054e3f8a1638fa475cfbd11d623d231bc4a908ca11b41e041a18c6e06825b7cb6f0122211a332c5c314e90cf61a98029062e0b0419e866505d1374e44881dd145d36ee2cd8409197e15b42c1c57517a516062c185809ae711b41ed4d479d2e0f62693c29b135d2a761608a9c97a73dd47fa4b2f87c60f847274b2b965e17145954a9d80763cda4dec5cb1379276e2e189038b962a721dfc3bf077a00720cfcbd3033e349c1a98dd2899310dc25441cf86d630a2089c113070e276a0bfc10f039e05fa056c527097e061c28e40a9815a331c0548c60815b029c0568d728167351c6dd80b318f512ae255812f099123ae481848311d52c6e7cd8b1a9a37346c75a4e87825a404a740c3b7080d39fe2e287d09b9720742e288189b932bd46e1c5c515f11cf639e81749b5b062481d4d9985ca3d2c7b9432b88263b2433a832a9a9b098461c48dd84c63532464cd99119223726ccc42d084a231a6c1c5d116a935360448f831a973f346a2c42d1f49348e50589b69a430c9c18c8c649a3b31840578d468fef3b443fb808911cd021e04d80869a370e2465f4b61818a40dc7678b609a3304bc3cd46bf8062136435f4d17875e2d5a472ca8d142d1f1e3e3808b011223924f1c57313c512060fb84809a2b08dc2044d1384ce098c45c4b5584ce098c45f47d7938a1f5c04888ac9247248c2458b549a23415c1ec41d583aa07447044b55876e2d54687c93708092e8611982aa93db191c4f6484797420862420c841108d16062c2858112f5340e4d28d02939315f47cc434386862722091c4c30245000607c800098b711b462d46018b521802686c5a920a927ae23389ea9a17081c80042a781f20a9a5fcc20f1d5d28fe2d58bf890ab28fc42a4d09840a3ea2683c2c7059e0f62676c02f05920d8417e4ce18a323b025dbc5671df9269e08085c1176d08fe11f89a706420c7418c8ce4847f08fc6708327064633b2670ce7f0652338211fc23f1d0130ce6198e649a0b11b421c84a89a0707cc2968f849a0316348334cff87ce069a671c92b081104960a7812498b710e41ea4c438872027c0408ebe98770b8480f4c25812e105c6a64bd18a5a2ff25bdc57d16b108fe11f8e8696df02441e54b618122039a5afc2f905fe00bc75b4b539626031440d46ad8d5a0272550c12b025a241251fc431083e10ac51f4a4d9da62934520841d1541066623983d28097012c0cc8d2094bf42041684a298296025c11840bb812e02ea4f6c1f7043127a65ae821a93c72b4c12749a989aa1402227c483089d26962928f84861b148c1864935876e2c1a470c1310d6a18fc81e84c68fe73f8452382df14f91f662ce8f0a8f87022404787d88f3707dc747474b99ca0d3c671419f97a6372a025c04b033236640cf8dac8dbf099c12e892e8d8f1f0c045808911c119de29a850e8ce30a5414d89fe8c6300b407a461f80922f42309c1791f8d18361be840a8c03149c36b45fd8b4a408a05dc08904b202ec7e68bb88bdb098c47c45e185a20c5229fc12f1f2914f62db8fef0f36088a24cc9211269121600b801102850b5616a8348890304bc5a944558a5a0712200cc1f20e90fc61f8808b011e1f121f8c7f30112238a1a0c3410fda022446d43418116023c3df430f9032022448a430b8616352c6e080b319010c2e1858c69015a35da185c0a9014e333a181cdc301620c0c6a280b518f10c0e05780ab18bd0a7e2b38575049909ee2bd8c24848b33ec67e85c119b908fe4d3832519dd07262bc85951dca3ddc12686311ef241420c0c3af20d5047629584da823707d47b341138a4e062428f40ff868a1bda05cc5250a5a07ca05bc5ad102102c622a80b1017202da063c1010cf102661b08fb2800b01b41a7844b0196184c30781c90bda0cdc002805080df150c1c3851e807f0d0429289ba8017044c24040078016001c14f400d8062136436f8480800f002c0378c43006a2d845af80071a2a0dec6898049001a3444162816902da0e046818d0b1a363bfc5148f01047a)) (q (ReplayFast.packedGroup 6 0xc0a564c16d02d605946f244e789ce071c12a822494f717144a84a759fea088437cc1fd0561139e0e3825509ce0af481186f9056129be1508f0089cf071c27382550b22169c21e84a31e2a2e640db81ec949317142e88a6485470a8c662850b1961139e0e38501027207b412a9023057a139c1584989887a128c6f685b892d3381c5ee8e0e92b732d467e850b19ed25665378bba92a7323465449298062089241bc46d09ae0f642b68b9890130adc02a47e18bba175c18b85d88f97171454f47ab85de0bdc26c8bea8f4330cc6188c3f199d0bae1758f408d1714a4409466b874a08fa309d0b314c118262e8898a89cf09c413e81fb0b2a3bfc12741c7838e103c8588854838f1f840e3892f0fc2071c22084e70c1209ac0518dc3172e17144ce460989ce1f840e384410a0a3f0c3509023032638d42e28b3889cf1f840e3844110322bd4564808b17b61a74304861304d6139a309cac91032022c6bc44e79332025c05e41c789ce254c75d827120460a844a984e70c2609c4150903512a6139c33584fd0b221a1c1d485bb012e31e40e3899f0b8a28f47bf8a68838f00d413885a7054212542bf82210aea080425184a7093e3f2c06c86d71b8237146d78d950a5e01c407d804706960e6c3458679038e0ac40f6800317bd1a1e2e28a4a8cd7139c4a98271054240d42a18a6f1b8e184c04b8eba8c2717144aa44e784e2408c13889530c26139c2c884fd0b4e19ac2e28aed0d82200a335c3a9044215d410084a3093e036422e86870b8a24a2273c9530c2609c415090350a8614047e186a102aa408c0c985bb1f16139c41b895889cf19ac04b84e70f961eac7a68e368cd7256c7a68dc68c2709c415090350c2613f42dd87a1133e08840fe866a8f430be485487a114f62f62335d0350cd62704551886303c2348a335d0a9012e17144b646138a02202435090230cd6025c30948098a8620245138dc692b72f6c0458f5c92b31f3c33a8958906f010441b8ca302961ffa41bc041065a328c0a58a8489cf2f6c34c865b09ce19d44ad46c181162942309c969123e20dc27386c10c25254e15089530fbe25445278989148d254e1508a4912a62004045804114ea29445754a7584e23f0c350902310e6064c4e78179196529461708f4b17e9254e1508271206a29444a987d094a30a847b28a49954e09c481a896b12a7025c85448098a862e346e347e1a16a09ac1388809149a29443f08a4912a626265ed808b1ec120261388a75149a3cf4571827104d61744404898917b6022c8554ae38ba22b8a53aca4d14ea206457a8ac91ecb01040458f6517b542d6785843d21592eee5dd8a769313025c4c44f4d8a663d32618cc31062e3322859c5c714ed09061c6824093870b8416989c2a16309c4856432d872a0cb2857c4d70a013ae62e88eb8a15b169c2b482209113222453950ab8d3a182405ec041017942a60208c788ceb0e54020832d85ba022c196867507950cae16e83070655429e5098fb50e9941f66ba82f108e614a41bb802d1a8e41f402e50a588862d42851c0910435428626d857107ad427e2a983c89f9304e42968223213e15cc7e4509f8272088c5f585730f3d4276257853909d1302e2d58c0a9e5734cc79582f717d5426e6668cd50a1632ca84cc52919713d067a0822093ff27f42e289fea12f38cc7574f71825e3dc24e4c4b1139142560ee887290930784424509383de3bf2719ceef05de38ca848c1631c713abe1128eaf1ddd421e097812d104521761cc885c9fdf15a48424f9b8116023c3dd4199874e0662167c2cf07a53d062ba8f409c9f11dc7cd4b199c9e2c627bbcfef1ef12efe12c8bbe968f11ac5a34b3588ea3dda0e4c26f03911b4e2d68b348c3f00ec30f426584ca14fa0e8c1cd0da5001607d80048223074408844e78b16139a719ce33044940d681a80a094f70b8416f8957012e29ea742ce831c961524742405980b200ca7f8c0190622421a7a0cf411fe122a614d88a89f8704d48404f799ef23f0c4d541b5836a0182847c0a1076a3afa846c42b12d5422e57b83ad16253d0e20f842b154d2c6e0fa892c924f3d0c58d43f787ee249a844c42b1579421e1dc8dd6a10b15d41008dd6a10307fc1114ba381222e8a7dfc4751a663ddc7df83d4a0cf14b4409505d8b92287254ac2dd152941562e789aea06f0bbc81b504f81820a1281ec59d1e5d38de0bc8e369f1f14ac7c7503789620bdc80050338b3a1d82808d01100a940b62cd902ca06311942dc4ad3803600540a1429f853e2b4a58dcb1b15f53fd6827827c849f3fd4127440184060aa47ac8b65178e100280fc57d0aee16c41ea50138afa16ac1d88576a02308a46f650018afa3a5c80c4fffa0a23b6a7fac1fb047608827f5c4751f9b15c41ea4fa584063e9414641bf837e3f340e04a538862294a6ddc09b1b751b363668f8292ff172c4bf4fe1a0a2094a7efcd0b11f921fe1dc887e948329045194fdb80ae0bf27d8c3ab0d963e0a68bc4331a2d3e8e2458e809a4704b40d04a798b8e2982505cfb100b631424cfc46f1f4524be5188a788ce3282c4978a0b0ce2267a505cd23052a282c4aa4fcd805a05127e5c12103253f1e5e382529f83415c6a34d119d32344406d4d3b80623a5a05dc419017534e67c183ad0d9b03143664d378d6618cc2874c5188ea2d441ea83b51f79) (ReplayFast.packedGroup 6 0x1046254a27883e2bda50dc4ed197d271e269874c8c37186c0bf49a38f82329c0ad8cbc934334dc5ce42ed85da426240ac119102918c63188fce931700045c34513895a1a9c354867f0cc22e7481c8512836b00b40da49698a4613fa373c32f0dcd254e1d583a90ff117362e585cd13bd24f62e5896a834307840d049398296025c7ba46978d2e2f6a499c0a70146373a496cc01051924a62e59054924b16145a746a18a4a1a8214ac295124a24e248fca9514d1214614b829912591d2e4c18fe285d73b047c6419f85d61d2c053819e89773d0c42840b3923e02cc25d492188723d4a48fce7319ae0c8473a40b3864e0c6466c40a9815202ca43fc87f171a2afa14ac9e114360a544c5449989324022460c38d0815126624c829b1242268a43fcacb144e2b1a427c5c520b9204e4e38933052e0a6448f46f7831a1bda112c22515851c3e2e985c914ed1be62d484888dbb16ac8184135826a3372350c5a9102512ee66e831b1cf10b5e4278b048547063428e424f8e1e1172112c5c71561064e168840880030a840008f150002093c35082a3032614142fc824f0afe327c17c8001026e006c00c80150a0212ec1888a75070e0b5a09bc225026e406a222c39912b90cf658b82e115690a8e15081070002064c5e6833d0546093e000824e86ef2f34281416582ca25a45f0816d12a50cf60008224854704e4282417b867a0a8a09ec13d02f60c9c1948e4882f733041918cba827b1be466140018002040c09e817b000209c40c98377088a2d1436e4377819224f42ef413d82f616ac2b185a90ada09ac0c9813d101105ee0bd80011a9224a20bdc0010afe24a40bd837709aa216a1bbc17b125213640bd8929000209c413581931eee3b1422282230ad2421404e8389209105ee0008103125209c40c9857f02f6087443f417b925200047bc8271088a2682000c2bb000104f64608019069104d673d83251ce90006000817b125204f409c84d909ae04d42d8805d06ed00060bd8f57056e24a409c81350b5a16a478c827f066a138c06784df204a038c000803c826b05ec4948135027a064c10e82710afe140c258859690ff04f409a84d30a06165e590887f00390bae6c58b7d1b0105ee175827104d6064c2818597044615d4100809d062605ea5f5cc5702b631624d0c26b0326140c2cb82230626421229ec01905fd0bae13882eb088a24a429e8f2a925309c428242eb844607fc138826b05d624f40a88b3885d7088c2ba827107aa14f4282424187a616dc26d4193832630cc5f5827104820bac081843c85d70bac77742418326040c0c98beb04e230cc21e84751dde0894719902304420f3482b85a10ade30245cc86b91f7a27ac23a8271044215bc5cc8eef125226842b98e33044a15fc7578501036e090415e4c33a1622faa5b9cdd916e6320a618c7ab05f21b6c59a8d3b07a92fae0c9883782063c2a3d5c47508ee0be20c9cbeb032609c43d581350a091eae840819397d6064c3d58836982f148429747ab84e21eac282483797d609c40c98505106e32e42db8f2a906f2fac13881930a0a04f441b8e9708860f5a604c9290592406a600d05104912fae5f5822497eb0e0c1c5871897d7064c5f584d90a0a2fd42804bf7a0a63e5c81d4bf59d6e10e408349899312328a5f5c193020e11b45f54a7b80620bf24aaca7b12a925667c48504911325644444beb9da60f625efcce718a60d4c67c4bd9994e0c64652433d867a32ac1938e28867b0ca41918ca483272f6442a8441067a064c28285030a460c345ef822516920aec111856917d63e642798b3897d73f246148f8e97b30cf4138822494eb05447a449899c320c7c70e451d80de147219ec989032616a42bf8a75098604e409e84d909ae2f6413582711e02140c220885509ba2f745ef902103da30243b38a6f19ce33e4677833d18a52f7e1c184f10e312f765fb8ffe97b3408c4c44a7593123fcc2824989832626242828503026a04e40c68541207526265ec8271057a262477282b093132f6413882bd0afe29d426b898894eb2f6413882bd032610f4251860114e92f660c982bb17ba1414280859117b2169a5eec13903d92f6621e84a30c0207b259ccb39182e326c0b18df4967338446008dea95c7326c702831f1c0529be53781631e7529be6b380a71b551d9e75581068df341b472842a3995a38ac1928e2e838f13640e3419d9bce34c40ce8e0882cb05940b08163213505960b28e311c7e390a0b2c16505451bd637a86f902c2059466146f9995a05b470844f5967232b2125c2b117a9064e0c98793216211041388225088209c412582a1049f088437c8bd48497092c2208271087a15fc15e84a3036e3c542dc424b888209c4811844104e21a8428082b114de092a0e3c76705fd064e27a8b49038e167442a824f073e11042ef8ae31f1613d428184b11f862f640c9859d10aa110415d80631a5e3bd25ecc11d0a5630a44884bbb9d8e21ca27ac24f04d6071c1cf859d0a0612c47e1844110aa177c2bf821d09b2135c09c8ae31732028c23282b71d562eec76d8e990aee13d411f892e9777167442a8441032628c411f838309e20d7c4ad49b39366058c59cce2b063638b2571c7d9038d093e0e3859d08820c0c7739034849707ec2cc824b03f6166412744e785a200720e3c4e7038e095422082a1206a))))) (q (q (q (ReplayFast.packedGroup 6 0x27d42e289f0963723442e288ce963323542e288d8960f384c55fc08f1e4d0936103902a81bb0d142348b0708be159c2b8857520a2037412641c984060aa40e48f58957311d4783809f076a3fb44d54ab59e7e3ee2127d051049d2a5621c8ee494ff16542bc8a558ae215d47ef42438706090a529c42918451b8e7b582f307b50f5e37182fd07ad104e1d48413179528fe1cc8ab8944f203453f4a13824241fa02cc2f300b1278e5b1890e906316a4418493d8fee17141f840878776021a2b0c56f0ac2327a20dc0570835248e12a8ee6915f0aa47d2489185523c92430c1cb170d00fe2a0803e81ff0d1429280fe8fa30e3428d41cb8b3a3c2c08181ca8d43006c6b745458a8a3fda105c983013a082c14641cb84d2072a315c4691245072e0e58b8682ff18ac0bf4545831637a20e5c0010d4215140e5906f20f5072e0e585458a8a1f44239857d0d42141c2e188910a5a2d645e886dd10c23c642ce87c9115e23e40628275178122463ba86a10b86172c4cd8c0311211f4635087750fa241bc49e86f10b9642323e8c7750d4241bc2e587d08d4316743c986a1134f1674797842b14e91a8635085458986151249dc61701d5249623f87f88a8b2e1c00089db04d2170c2ce87751e1616142a28141081a2182434c1f7163521862e5859d133641bc3c945458b0a049c2ce8544907f0b941e44831897240622c2c59d145a15461348264897b095c7b841fb83f63fba092c4bd0249084678c82108a3f16a428f454f83b2269a2a6cc4d13750cfe070834084cb1f64081854d0b860cfc41f859d0b961e4c40d84ad011209922a2cf2f041e0b9426686bd0c8e249219fc7d90a9e170c2a6833f081a151454a89db0b3a04bc3cd82e51e5d15162e5833f155610342a7859d0a89153e061859d1632170c061833f0a4e16a42a68b7b0b09153600087748a8b151455a440d8afa16a42938b58867f1674785833f04fa20fc2e1854f10622fe477a88e10dda172c2a686bd0c8e084c2a8859f170a10322a6c4cd098e0b642a68d17144e167a418c33f04fa1dd22a7c9db10622fe42ce854f10c21af432382130aa22ad22a7c86905ca153c26649258fee086a430cbd705ca40f2418c8e7106223641728bd70a9f1aec337842b05ca153c5a74585957a42242c2483f818625fa19fc33f0fb11b46097882c867f000419f85c30da23bd45c28581081a167c37688e111b21ad44708a5511a11b462e180c30b3a09d408186d0867f030c2e1833f107e218437686b517ae2afc172890290c32d1449d483f907e2184434842b124924ee2cf85cb0a89203617282df14951b464848885101a02240958d56867f172c59641cd839a0cfa213c4271e5d12d62e583f0848728fc1db8242883f080c7f0828c881b107c529424384861032061c0c3170d10be3e089a3192910060a78252879f15c42b589e28483166c49640c38802103c0618103127611d421740c384821b442ce852b197230a45d280c3079e12d24e4c3af205a24de17b82ef214d1ed66e68fb3071d1b460f68241896a090423a8401081e040c217cb41085d090625a8401081e090429587b50389090625a8401081e2e94061859d126e10bc36883af0a0612c45c682408da3166c2d68203176a27243684937880212d45c28a4e896b2df420043cf879e140a20dc47500223ef2200c59d1e16040c49b8ba501862b1c2588401023a30a45de83cf8a56070c258811d0b3215ec3ce82ef14263ed44889013096a08a409083cf0b7110062ce8f0b177a030c56384b1174a15ec2008191024a262c2bd84b10802106c68b84330bbe40da5dec98b04d229d25dac5ad04060aa476b8bb50aca1d325dac20305522d9460f892c926f300449b4b8d85ee0bbc2cc84b11f6a404c7d99027206e06440924937958e12c449b852b038a30a408e4a138b5a061480049378b3a3c2c2bd80c3174a2b1c2588401126e262c5098191171a345c20dc59d0b86172c3b78ef5125e2bdc4f981f708352e3606184b1024a16bc81b4a1388da15ec2dc86dd096a409a49bc98b0b3a09a43ba8f2f0b0b023c2c24125840a0492200c59904060aa45b28f590802307c51f893720e91b4610182a916ca3d645c68fc701ae42947cf86d114252e963ec8bb516fa2e945dac5230b5215ec5ac4ba584d2148c2d4857b10b6262c53ac59d0b961dbc79783f10b0923ee13a85ba85470bec15140c38fb230cc06148f591ee174447a40c384d2030a378c0910b0b2e945e2859e8187030c4c585cb0b0a25ac45187d101221514846859f0dda18fc34a8bbc8b0b030c81e898b0b9623ec2e58a750b0a413432386f1176929d62e1881a8d970244365904c8f6b30a4850425b99fe190a061c7d908da15ec12d852b04f61b742b685a90ad612d45f1811d20fe30a411480c284b709a42e5898b0b3a018c2a2827504b6191c37887b50b3d096e12d8a7502563e1c10d80890fa129d63e288d5119e013453a47b5970a1ed2646c52b03892ef65dc8215177a25aa527c5cb0f6b10c420f8a4e83af1264338830707ed060e0eb818284b720b43da825b1079314e2cd8577081208ec02a4c3f9f8e0a32619c103170d30262b982229803167441b4b8d97223f925bec5c3168b10c42158a4a958f16742814abf8b962b2a55ac5c31e5e10ac2e58acb169e276a558c00114592a562e589f294eb) (q (ReplayFast.packedGroup 6 0x2442175c33b023a00040f88fbf000209dc4d484d91e42088c526873f1671047600082770b4a0cec0008277023a148c7908108823b0cec000827706ee04746a483a509ae3c8208ec21d0a86000413b857f071e222408e800105d60aac3388e7d1afe02d466f4377800204740f8833b1ef22d2460482230556136c10085b701420ddc226837d01660fdc4098499060e10a46778d8d1b1111360f8844d047e0dda226c389095204221c7c23f0b4617821bbc543055622243388e451bfe05a466f436b9a5e20ca19dc00102090cc62948e9c823b2d2c09c857302390cb64d18df08623079484a430398ba02ac830419f833e25143ed8a33146e24e451a42db8296025c69f42a38606027c008801901020f5c17f41eb9a0e0c520d0c1a107260e5443e41a190ba217a0b6c56714a9059e1c6833a81bb3bac6e540b187e21fdc29b86c6810f0774771400f9246003a037c1850249003e0588255169e2f343b0810302da037412a8b4f01622f34037800f0af614ac2588b8503d6059c16a8cb90276021c1dc83110342123c5f641a184aa2f3406e806f0a5615ec0d0833083d714ac2bd846f0b7206861b084e2816305b45a781eb0ec2040c0b681eb001e2d3c0d088550882037403785df0af612c42cc8a1f0161059e3b084d90aa2059a0d0c76101ba01bc2bd852b04aa06842cc846d081a2d6416d856d20fa0a8c83f84d907b10a8e2b78f35032a005c47e41eb81ba13f41b585c5054505b65a7825506ee140c0078501169e05b46868ef10a86040c0f588bb16aa113c46183070a6e30520b6c255169e090c2ca85a70a02003c295857b065a0b540b6432d8a5615ec12a82430b2a169c19682fb02db054c55a816d06610cb6121846f1f120cb40b687f115690dae131890485c714ac17140879f6a00745e98f19010d0d8625a87c6865b0d841b58f8902da015217bc47d12490b8e186891085b714ac09d82f719710b5629584b70266136a15ec5710f3a3a5a151c263121101be134806e849b16ac2348f888423166c126400f84d2003a0f5c2631169003e0078bbc810f081c043400f801e059e10885c502d5003e0078103001e3b9415184fd152a09542bd84a3057a07ac357893d02cd0af60b68bd485470a8c06e806f001e040c00780dd152a05043f781c904aa2f5478d816685470374689418188660602121c5951e39043e3e58a9a81ff1714484400f84d2003c07f85d1021d08461318918821f003c0b5406f84c6241a007c8b7001e13f4196400f8422050426c84d709a604fc77d81c90af209541138eff0486041c60580df05461bcc5c4851d00de003c1a4816504c6243a007c4771a8240bc5f885d7007a30142ad827f0c5a1764271887f11121a7c17182db021e01e400742a384aa2f52121ceff0282135c09f8ee50af210d455a809f1ebe1a6c2dc421183da041c7728211065a10f412a85950af20af41518c0b12c2124426782428547072415185791dca095415e8ded1a820e942a1843d0b2a131c16a83cf1ede136c06f85b701ea0184009844c85ab0fd41fc86e905aa0e3a263c2fb089b054c0ae42a38a463e5418684b30545084608385010422131c2d5844d1699131e12a81c91dca150c28084350b2a15e424984c7079e1d4c1d287b509b616bc56480df08ea26ac7e78fab14fd131e6ba8ab8842316a4226830c82db138c5f887f707e214d4108416782ce05b2226cee509a216542bc82f7079a0bbc805432d889a037606e832d093b0a8451644138b7a143a1a1cecf01d90cb606e82630edd068610188af16ca0aa42cc8b91125905ae131891481ff098c48040dd84aa3b9c5de8ba504aa16542d3816b08ca16ac21c840f179a03743008f8902061554131890f01fe1ef420987ba81ff12b404586c11b32231206ec255174a16542d381c902d610e45e681030aaa130c06e87b304c61ef44e187ba81bb155412a826301ba1b4446789c311e10376045840f098603fc06e890f14a20cb441281a1114d03fe5918675163103761a180dd093a03fa227c26711610cb6097812d104905ae12a8ee7174a09542ca85a70872103c5e685ed02d62d540e48103065a0fc41e386930d46098c47b88f1122e22b422787c482d72ed45d28255179a17b4196810302d50cb61d583a904c623a20b5c4c704aa16542d3840f0b8a05ac13188d082d7171412a8bcd0d862f2c097816b0f92243c196860108de2c622f6cba504aa16542d384390aab239c47144c784aa3b9c26381031779131e261814104aa16542d38439098e208c5aa81f10f7204b40f08d550aaa022c459455584c21f0a263c2550b2a169c21c840f179a07242f686d107e2238c60d83c70d3218e426684c705c2155452c8847119d238e13188e28bdb239c2e285ed1da23a1c76e86c30d3a26dc4f688d091cf171413188e6977b2d545dac5c511852e9612a8ee7169d22ce13388b2839316b40e44b8d8002175245dc267117522d613388b49187098c13388c29177098c45d4b7d825e243a368c12d0da1208e1338263104522de6c1826704c622da3dcc26704c61ee2458c26311611b0e17089c3099a1b0c56c4b6389de3b52564c5950af2005c0a98d0a83d707ac5ea429f8b2a15e414f824882db35540b68c5682cf059c0b58c5c82bb05745648ec9191505760b3815d02d632825a7c2631c251ba61f986e8968b) (ReplayFast.packedGroup 6 0x299c53b8579045a254414d89b50b5a08c4147819903e6393c2978f2083330a3c538811b14ce29dc1168951053227f400088cf0462216409881f50b121f7c12c90b314c20a4c5238439011212b4098821911fe18f416c81990bf50a4e0488f6904310a3e53b82a304b23d6c2378a7884b31f7c118885914ee08b44a8829913fa0004467829b136a0a4c08d8a671476013412c808901d20a3c80742a394ee08b44a8829913fa171c0818a60846308c453b822d12a20a6c4da8293051615cc0898a77045a254414c89fd0002233c08d8a6720de29c2118c11b14ce29dc1168951053227f400088cf097a190c330829b136a05dc0c4841314e108b60f383331369046e08d82a3119d046e53b8129023629e2094c00f04b2254208dc22d136a08c45238129179a3b3408d89510667072457f423182522482116c12914ee07dc30981e7179a2544766825905362eac3258c0d1242291a094c12904de2bfa094c2311d9a08b442c84fd14da0a8c467895104aa29dc20086430c7a196c324909d025229c450389b4845b0a8c467825512a208c476684010c7a1924321865b053a13f45368a770b1207d40a5812b066608b41498485086e29e2242ca6d12a2052c53b909d02e229c45fb8bac88032efc80187df0bf2291a118c4fd14da29dc4a885890546233c12a809704622164199c1f502961adc7c3423192a2025c27e8a6d14ee162415188cf03ea0954199814b04610cce29584fd14da29dc4a885890546233c0fa82550af2192c2f2863f181a2efc52387df08ea180453884af0b8e156453083ad0dba2962151c00115fd079e53b800f125e1c3c2e389fd14c200041378a95179a233c52388df1d9905be0f0814b02de3e1a094c29b1a0103fe0ee80fe8247078407fc12b090d021e043851c812b2b8c7008329063a3252005c00b020901ee2ba8567080101de18e8c7f18c9002e23a800b07b6007e21c8108801707bc1e6807709fa0ecc00f8e9705fa002c1d18108801713f408480770ae215b42b38d050b4e002c139814f1d2101de1be83891a0a042200fc3af09fa0f340188b3505460bcc00f82d908ea0ec42b88567074e12145058113037a3ecc07a8177050e030482885a704e6364c2798077121e01ec07f85ef0a6a23e419988d880f7235447b8333120901de03d809500ee213c5964077824601044dc8076812b213c57640778082107476c8cc3193631ac67b8cef00ee02540f381290c3d01ee0de817700f6124451d8a89008204bc25a4491898a280c51c8491150d13162f785350ba6281203dc4c500f62fcc3598633151a285433b8a16898b203c199c3330a263a6a151c25505451216242844e896b107464d4485890a13141b984b4898b131428eca1d03c2212a262d087098a0784507850f883a244a25acc8f1be20c846fa449183ca010420e8cc2890b17242e98af7165a10743688dd31bdd0f7e09d813300390ea60af8e4c871f28f44a2829b1361074e02381d315390dce84388b90256212a0aec15d0dc90dae018802f122106460f9819086773334669844b190d07fe0ff892715d90cc67d48d4c865b0e0c1be8dcd06dd0c462bd833086073ebc3138bb8852b0a543468d7a801b415c36d800c85af2e4428e4295869a112208ccecb023109de2dc86b109ae2b4c24281410db2425c1e0421d8d6218c20ffc92705ad059e729815f965e36e41ef8db481a303440af816702b6268c1f18c7282cf32541f18c7082bf1f040b481631841047605a8373015e34fa068c32d07c6366c6d08c768167000413b85a5000202cc2d682ab0ade15ac2b68277023a164480f80cf0bbe19c421488128167000413b811d09fa000413b833b023a02cc005c4750b2215fc2d285b9166a26147e68e8f16a208741d983b500620bf4005836506da3ef468181671a0902ce0008277023a16442bf815f043a1bac00082770b4a04740af821d067602cc5ee800102120004790847101a21244157837d000207fc38d81b106fe010414a8cc3190633ec67783e9096d0a560208857083a0c4418140d19e42164400082af01a104d653381238b8a29a2068c0010afe21ec38d8edb0362034456983c10aee12e4297844d024625344fd829914d102ce0008295149a02cc05184b48167000415580b3108230ec40940b3826a0df40594295814611c400082ab096a12441be838e83ff06dc0f8415f8676088c10080a10aea2d240008277023a16442bf85a502be1eac61885b90ac21be4821836d1f960dac3388ba10899057e00082770b4a04741118201014207fc2b98b490a1e0e0c27c84f10aa229340af853d06fa2e840bd8b73026a08ac14a88410932204c1d4896705c228fc4ca453d8a7a26ea2a8c001067609dc2d2850f06fa11c4327453d8a4e0634290415f8ce22e846fe8cdd02a2057c712450f800209dc2d28223040202845a484b517420e3e059884110260e3c1708ce712663612267c0a11ffa004400c83d6898f35ac65a80a71b6112de1888849141d0dae155838f06d6113225ac2ab0ce21132248c64f047d11f6000844f8e1e27fa08ec001023a16b41558055065e033c0eb85f4871f0aac1c7841d093111366be838f9a3a02d40558c7a86ef29a44068a3c823b047428042eb802214f208ec00104ee169419d8001023a2aa4175411d8676047417581390a562d2c5a481ff20ca))) (q (q (ReplayFast.packedGroup 6 0x387c07c8441088611b424f8e21000a03ec70d83871c4604041238e1500ce17040a687e3009e145c05b41019dbe0ae407a810481f3027c00c80110146168455a8d0b102e134462182fe81af00f46af8d3120a23774071809f00ea0e241c18e21000a386a01ecd5f007a0fe4066ce1f016a328a01ecd31007a357c01289831bba038c01583dd00da0e4470c803b019a386c4c489be819b357c01289831bba038c04e80750032004400b80cd1c2a03e43ab8e091f76013a066c2b9055d00f669880291c2e00ac06680e11abe00941ee806d00860e446518035016a387c1fc83f307ea38644c48e21137e386c16480d70de6385401e810103aa00c433c819d16e1035e0708d311abe00942cd8be517ce048406b811505720a1c15641159c2a3c94080804e81af03846988d5f004a377407a80fb08e2205c70a8f25009d03366af8211044e2f945f38107020a2f345c282b30572035c15087c71c2a1ab406c82051bba038c32e8e090e42051c0c685850a4e4112015cca3030600a470b839117ca2f9c0e18da300562624063c2c703a60fe418a80a302da3af2015c15d018e00a470b802b1c360b2401884d9123a0bf409b875f17d100ae06380e11a6200a470b8ca30042382c036834f16ee00ac2f585491d66388c26c838b0a02386426e8fdc818f00a470b8ca31c160e4406385491c460e2c4c4817f185a2f9c08381050002357c11684331886028c04f85050a06005c81b40c7994601ae0208092805701b41ce8050805300a41928ca2805334c40148ca3006a0d4c37981ed032e22f42f8861d089212540838197117a179c70a8be517ce01ac0ea81d9035a388c2dc838d070e03c46af8e211c3600ac6ee406b9c2a01b40218679018e03f407c8e211b4637741c2807d130641444b086ad0406037a014cca31a62382c03586691946382c698802900d70d4c2f5867b0d1e1a4403582a5032e066c6f38e231c120454670818f1c36141c531402999460d4c0148eb302ba357c5f28be7016a029c70f8da3019a38640e983f9013e00640408ebd0629033616086ef05d20f74261809f01463b9c78b40679c120754033404f808606340d481971c46013c0ec8f0280cf0a04022837505020114066860f00cd074e03f83f9013d07466d181c3984e328a0bfce1f02fe328a0d5c4d90a01060e70f817f816a357a0bec00f0396097a07bc5a51c99033e17d82d48133015c0e2403d9f6a0942013c5a90b5a00f401381330329009e2d685a9007a3ccc147856f0ad6158c2b6834b0a56065c120905b0a76156c01c8099038a137c114802706ba0e1c38e85dd02fa03ec0c140998b5a16a4799855b0356056c19a403d8ad61e7c2d585a9051e14ac01e81c316d60f9404c8228807b16c429584d9007a0de4498403d89b20a3c1a581971156033c1bd837f00aa175c82d803d01ee17a41c081e905862dd460e855b0cfa142c0bf40cf8a5616c426c836f052616c426c852b06de0e0c197828f115614c40e881e90bae416c01e8335019e1f842ee85f51e8e0a0407c81d283a316c426c852b06de0e0c197828f11560d2c29885630ad613ec6028f190c5a16b482d83350bba17d42ad81d10a92180c2728f5085270e1c0be41d39856074a0e8c7e103a21772147c28f09b22cfc1bd871e851f11dc02d852b0af616e45d98b8301e909fe0448343177d096e0f08f870256096a132c4cb0cde427a12cc1770dce114a120c57b09b616bc2bb42318806102c1dd809c845f38bc728816319f108b611687bb0116231a116cf9b01121f7210cc4d905f103460688b388317107477440db888e124a01fc03f0392036c2bd84fe81b7036c2d485b9007e07244b440d78552080c1208890807f0aa47ac803f01ae12e42cc82030b52062c5e38e9904a615dc2d984f31375062e0818218807f036c5b28aab055207242d4800f0a2e0e1c5cc85b90af60e140a0803f04ca20dc0c541e783ce20ec097882e831715ec0a0857d0459035e25c859904062aac7ac82a9039216a455b901301ae062c1a283871b2e11645b68577054205042c2822d8f8e2e043c58e8703cd062e2cc822d04062d940c583bf05422adc2af84b92026036c55585a90b721be4291814100c60be4019422d8b32080c25c80db0b52116c2bb85b320d1036e06d84650431036e06d85b70b5216d442d821983923c2a06dcf5901b600442da8e99003220c40f9c1c90a05079e41d888282c3006c0a8801503e6006400d816104520e0c32f837b0fc105860f385bb0ab6058419a41e783e600542d485ad0032006c0f38543056213c402a865f07021f820f3c21903e616b40f3856b0ac6005400c801b065e0e0c32f85f509f6175c18c86290bbd086600d815083e7006c0a885a90b5a006400d855b05620654067803d1dee09fc140809d123608ac28441e79e1201520ccc59d05da030a094c1290002003c1318fd48253003c36f409394ee199453b8a7903e61f7c38789fd0002233c0f3895103ea06640948bbf0c7a19245d58ecd012611b477040938e1e27f400088cf0236299c0f38951033204a40fa81f30fbe2efc31e864917563b3410c859320de29c453b8589045e024c7d18a590af2291c1d586cb0fe611bc2928b6117fa26d210cc70f13fa000446781e712a207d421c8437148e3b340948f6683e7040c57f41e783ce07244da41998236) (ReplayFast.packedGroup 6 0x13742c9850105a609ec772857905d2101c295809d00fe15dc26980f303890ba626e85930a020b4c1478103074a3b942fc80cf02aa15e41c4838d1fb2375c03f8ec50aee08fc269895511122ce4151814b016a32ba169c56d01ad0b160f184dd0bf22774028850104aa10a404785df1a92040c1d281a103510b0e2bc8c9f1d4a3f1402a4257811e2614553411b80a23b9415b816081af01442b18fc5101101a602882710585019e028827100d1014685680d700a23b9403385c51149019e1628eb71dca019a06bd0ad00a20b1475b8ee51146019e0ab803c80a3014403382631af1019e033811b058a169c2b38eb717263b9406b8b5702ae095c4bc841712d5035e06b89790832261a12bc14b04ae001208dc30900ce0b140288eb717263b94169898d12f2046c6e682e886130b641628051095604bc35e864705db098c10d40678b8a019a174c307083a3622033c2c51dca3adc06b8b931dca25ec1748955083a0b145c98ee512f62554183820f1d6e019a174cee5131e0b141078051025e032c4f440678196399c1c58bf500ce39c216ac4f517b20c9c1908e2682b30c5400d815885a73b9475b80d7058b0b4c75b82c505a90b4e2d3856718b63adc1748ac105d20b4c75b8b931dca2bbc7be899085d30b4c75b8b931dca171457889931efa2b0a169d0ad05a5069e0f081a685a73adc17442c995e21714577422585ca0b4c41f405180a2169c2b482211d6e0b2436382250b4e15a411082c2844b0b2402885a70ad2088475b86c70206023c11242e9921a171448542c98b4e159c0288eb718b60b2416acb1f0ba22cca164c5a70ace014475b8c5b058b17142e38b1c80d301a447940519d6e3b940ab803d00a1035e0a5825702ae0012028c2c51dca0b5402880d7012239fa06bc2c9058a3b9406b42d585920b140818f2d011e0142164c5a70ace3b9462d82c50b8e21da028cee50b4e15a41108051058b169c2b482211dca22942b3899b058a1f4c048896d18b61822162c5a70ad2088477288a50ace2614047896c8587040c70942c1990633ec1f48cee85732bb44e5829714190ac6095886c854b11ec4034233846609d214ccb791a8629ba08ecb390546047414c80ab1bb50a8e6ae8beb02d2058c6a94299823a304a149c1691bf1099e12e82671281088e0cb852e83f707ec111400d988200345a1428983ea3d52143c0ef020909de29686d70ad614ec2808261056201541c183871e023d22130c00f04de16ea12fc4291e4d09463f782df05c21f9404488d2849f33e46ec80a70351091e2a684fb0a5e3ccc120c1511e021eba11bc56d18b508a6238827a80530044014416f84ae05ba07fc26101fd087623a86e2840b15941024211807e3db20a3c07f028d05f60be903283270ee40c942058aba0f3a0e3c031038d07a604480e683b310dc247860d099105862d485ab02c240a20eac26f0bed074e495828883a317440ca4109894e04220e1c429157506e60f0812b0e7a3eda0d6c12f099a2f0c10b403d829600f20d4cd770b4a363a0cec5a5196d066e79382e114a506564f085c513bd063e16f812f19ea12f20c1cff91fd105fe3a980c2829b11bc5e84147846e028209bcba918460b74766412185b20d5208ac203187d0436013827a8203390c6fd816919a903ee8488cc681f300b45a440e39d0e22140958908819b01340d380eb0c2e18d2015c02b04ba0332015c00f0055035e2e2896a819b003c134899c8197003c13188a4818f0e4c2224079801e099c4a140758f8e001a038c08b01122262034c5c511e100ae2e2802a80cf266c4c98533132d01462e288a2809f33540b18e42807b0974002403b825a20a2015c25d133100a600b8dba804b0a1c0ca40218bfe0cda002cca30306001470e84a7020e001470e84a7004a34c4651802100d22f9c07083a506fa0dec1c0834b08ee386470d8051058a179c33183390a0e2f840c8828f12b100960028e1d00520da401280f317ca2f9c2dc4029805200141d28e1c8053357c0028e1d094e0332012c0051c3a328c08384a70305001665180050052041c2518182800b00ac24a8029004a3864002839119462624038803b00c601746af834b002200bc053839b1c2e368c34782c1074100ee5f38be5000a1ac42dc81b902b900ae0838029804a386401d800507222f945f380e101de03cc6af8ddd00f2328c4c48071014e02d46d18e1f0052013c0158e17058200f471080671c2a01d418483dd014605b455a83d9087d01d6022866d1d663ca408680cb1c46112c1c38e1a80cf03cc01e85b9102e019c1fd83f302ba00b426b86b10db1019e051809f048e004461a827702b9013e07d8e21007b3ce41fa8081049e124a015cbe517ce00ac2dc4029800a03cc5f28be70b7200a470b802b805e1ae41b68b6702b900a600280ef1bba357c65180b51c3e127c71084950052386c225829480532f9c00280f317ca16e465180711abe03bc6ee807901c2009470c803b06c6152c10e8e0902ba1d5c3798e14804b357c65180251c2e029c05a8da31c3e0fe48288ddd17ca028c5f3816d064a0e0c7668e1b07123884231844b14b611fc14a402597ca2f9c6af80a7016a368c0638e1e800b074401580291c2e34c4036839117ca2f9c01e80a3013e41446af8227002e01d403f8ddd004a038c06b8e190076328c4c480b51d9a)) (q (ReplayFast.packedGroup 6 0x11bc088825f1192252c4a38ba7129103261c18c6718c6001c1a8837d06e231a41918944817f164c0288ee50af20e2427180bf013a101c1d786bf05760a8a05fc3bb080e01fc74f8f10815f018405f80511dca31646b380af1a7e0aec04e82a309b23c4205fc06100663b9405f855b0b2601441388ee50af231646b380af1a7e0aec118809d0546126c26b8f16817f0e0c1be83891ac231646b38d651ac635a405784971a7e0a544c1844b1aa101a680f84d107ad01867668061006601441388ee5008201a404c814b1dca055c65680ab014631ca04cc89b01121f3a034cecd00c23b94034804118d610b44b8814b02ae3162034c06100a209c477280691136052c7668041056e31646308e950e7e23cc14588a880d33b3402080610066014412a8ee500d21f3c0a581f5210604bc09587fd0f6214ac03bcc6b09c610a45bd87ea80d33b34020806100a20954772806918d610a44b1858d02960adc1448c591d2a1cfc340828b05362702034cecd0082018402882551dca01a403b8099107101de236805104aa3b943008977017e086c3218639173a01da05fc46d1dca04bc03bc973046e09ea034cee500a211b4766804100c209540a581f5177e0adc8418643024e04bc14e865b02e6076c03480770ada16bc2b5816100aa0f4c0e2875319d901de300827b15d23ebc575406983ea3b34020814b210604ac23681a1046e21cc36b83030a4621c2030cecd0066014413882551dca1ffc4778975177e022402086450bc601846a28add08da3b34028827111de00cc3ff8ee512ea01a4542818f15ce09540208061011215e40f583d507b631ac2718ffd085a01dc26a8add1d5631a2034c05104aa09c40198ee512ea3b34020806111de1ffc5df86430c720224239805104e223bc45084e305b20bc47c48ae7186e21ba030c8ef0ffe2efc32285e301123b345528429017d00ee09782e5042e190c322863904c900ce028803b00d2018415b8ee500a2164c7f880331f2a035c27e827105860aec08180c9002e00441dd821d05fe03c45fd837f047e2922078c4f109f213b40ef40c98b2613f47f8809d019203c4009831320ee0e340a88d2881e3050417f831320ee0dfc1c68191070a08fc09a812f044a0d7c75c403389fa17e417c805104e23b942bc82b70576040c0b083a5006602740698f1709da13bc59c823f054604d404780b5025e290464c40339436164c7ec803309e22302019c0f1076e15d40288ee5056e040c1d282bb0066164c27e85f905f2035c106828b03be13e411f8135025e3c04226838f044a0d7c12b8a4506b6295a12bc0af016a34f2112cc9d19321524647420d9dca414c2c981df862613ea08dc141023900ce2c98ee509721504019852720e6146c829811a806715e477280510b5212e406982b7057613f42fc82f904e2050401940f187060e1420540d3813a01fc59040338a8212e42c9857900663f642ba828d023a13e420583850a9900ce2d480f101de00cc0ef83b7168e3a0406984090aee083422b90410a41077e7ec83b9077615147de411b89720e0c28c84fa81af040c27e805104e2035c2bc90170126010412f85df03be327c0a088810256326a06bc09309fa014412a85f9044a0e9427e85f9012610b406b8abb14fa0e5c08d40d7812610b417c8b6901ae2a4a112cb171e4e097c06bc12f164d0186030803b00d2014412a8ee501ae17e4112809313222b0454b842920090896030803b0bf2035c03481030ba2014412a8a8b14ba0e947938395011e097c0d4420b844a155c0d640d78a02035c2b68d4883bf177c64f81410da2326a0b7c05104e2384a08dc4fd06960b7c2fc83a505f23a0a067c1f5037100ee766805104e23b940678f950206046c2968529028201040b7842d1936068401d88ec834304bc158416f9c2625c456f906f15b5046e2bc8d0300a211dc138825518163a8c36b85df092629342f4906b07a623ac0ff82d9085a04bc3cd8194819f040c03080cf09fa01441d28ecd04e2095477280a301e701040798ae11c262b6c54082df072a33e464080ab12e207d40d640f3885a33e41cc83931511033e1d28ecd15de2a1456e8041072a077a030c4dd00c23b34280804101e6018476684dd1dca15e4147852b0236204442d8a4d019e0e940aa8cf9195a052c063897081e7040c079856d00a213742808d4900c23b347728069008209541d2816f10d606840efc42d19f105be095816f029634947c3416f92f217444b840f380c23b34772805100d2010412a898501e6026412b808f02de258a079c9851d9a13742bc883910c6052c214808f0bbe359c2d1903e813304ac10d8643053a05c40ba814b03c225e2030c06909ba140404c82c501e6018406bc0d71a91018602885791dca13742c982d3207e14042fc8271056e0aec0ef809d04160044762813f00c20c341518b391f960c2605a8c4683bf164c7ec40f380d202641628ee509ba014428085f90ada15c41dd83b71a9203cc18482b70576040c54880df03be0554782801305f63f420efc44d053207840ef80930082097c6448cad0bb6320a184c3bb05d33b9404e40f389ba14045fa85230ae2164c7728231070a1f4204cc0510576137402885930a020b4c1478ee50bf2033c1388579013203cc2598a070aee08345fa807f0c45026629583b907760f7c04c801c81e7) (ReplayFast.packedGroup 6 0x1762006c02d001a01ac00183dd00a209c47728a4d00c2035c03b80c91ab601a4363822d060e052c70181591bd5032609587a91ae205a4635407789fa01dc3d9881f017621e203bcd5b1bea1ea40f083f080c3014413881410a520aec00183dd00a209c477d814109fa0c547728f05149a177c09f80a10af2071c03b402d8a5a032403085b1001a01ac0288ee5005a13f426c8f05057603c2079cffd028e15da078c00307ba014452682711dca15e405180d300ee0df4078817b02c604f203bca4d01a61d9c11f402d80d60034030852d0192000c1ee805104e21a847c085b1049a15e42d18119028a00b403b8ee51e2e028452680f10576070482989b301a503c66358c83012e01a2069c22d14de31aa030c52d019216c4126800d00d615e424d800307ba3b9406984fd149a055c030805081a7000c1ee805104e2034c1ee87ef025e2934489822c81a7034c09781ff149a3642069c003019e356a064c24d001a01ac00183dd00a209c47728f890926009c06484e30a7604bc3f740c987ba3c5c050805b8bd2177c1f08508801b01ac02882710af211dc681800d0192093402d82bb1f7a3c5c77e40c980a209c4035800d04aa000c2bc8d03157e05041ee80c9149a356a067c4171e4d0326095812f10f220845ad8864801b000c1ee8a4d00190276095881f172e078a03bc38306fa0dc2035c1070af2340c4c28e8f18a20db4751406783ea163c514404b9efa3c9a019c1bb059900c604b881e801b177c6a440038066019c001800c8047024c0f08824801b05bc5c2805104e224f40288271001a01040b78b8518d610a450c400d80a209c458d400380ce012c0198023000601ac2c883af081213e401884fd00a215e4271800d015d01ae01884fd026a010463581c30852171455e40039dca014413885910062138c27e8579057602741dd8f1700060a8a018c59109fa3b940288ff104e215e43f78c4116863b841d782fd20ae16c46eb8031019d008e0258067006601dc02882710b2213f47728ff1004601ac06480d31e2e02747c0822d01e20dfc83b40f1862608fa069c05104e204bc12a8ee500d207d40dc87a9045a326c15d80f101a6324a078c2f905fe00bc22a40d386460c6464c837d192901de019804b00ce0144097802304e213f462b81411e2e01dc29680f100a2008c035812f04aa31d4310817509e2151c637407780460144772859109fa01ac0648ff1025e315c7c08c6318d601dc1898d20819304bc12a83af1fe231045a18b8507ae0b6482b83a5006213346eb8c990d7a13c43128c9d0a9205d2035c023025e3b9402885911fe213f42bc809300d60ebc0648c4116862e141eb802f20ae0e940188c451bae326c64c8383192e0224216834f0fcd03260978b410b62003462b406b80a209c41f8806b0fe60be4631406b80a209c41f880c909c601aa064c05104aa024c13883f1025e31d43028ee50af20b844b58d4520de0cf4562846f1e264162035c051012609c41f8805104aa353c09785790436190c32286390cde1d5474e819a804701ac0118ee500a2164427e8579008203241d78c411686003482b8dd7019f13e427680d3015d0326028827104aa3b942bc822d01323dcc343812f04aa085c32186390a22008c5f784250b8a2994539846f091102660978077099a06b435d855703ea19bc1e4894680ef17141bb40679d9a01040338111009613f4019805104e209547728077028204bc62b80890132200406787b080ef019c088812f009613f403b80c91dca00cc03381110af201dc7898ecd00a209c412a80f3095a41bc04c853e81e725dc0c78a86819315e45e8827680ef012c76684fd0066014413882551dca032403b83f102422a9a064c4cf01e501de028804b0b6e019c76684fd006609c412a8ee502e603243f5808f00ed05ce0448c6b0b8a1a02088c06700963b3427e803300a2095477287fd12e62bac0208089177e07d43218645037218ec2f1886d1a8a2b6c088846d154604862148c6a822313f45758ecd0af23c4c63584e315d210a47c48aa315062d446b9839502422b42079cecd08da11cc1d280f281931ef43fd87cf0fd640543fe40af8576047203fc157054501c64c18ce30815018615d8b38809700cc02882711dca018405780c9009606ac5a186c7045a01a40a5817b06fa0b52034c0710f9a023c3db404b80a209c4025893d1dc2073c5a1404b80a20aec0258c8d0a01012e064811d1dca02742bc8ee50b26012c0348983002e004400c807f1f421b4c259850080d3027400b818c8097032402882711dca012c088809d0b262ce403483090f5101a61dd8019002201a45a1411180fe0272025c59300a209c408887a91a5e02ac0254111875e3f62064cee502ad02be772815700c200cc05780c881e33b9404e84e30af2126c20540c980a20aec06440d785760142064c4e3054642bc2c98ee50af2126c11840bf89b21baa057c03300c202fc2c980af07fe0324772805101e2035c271857905d2005c00c807f0aee140426982e305460ad482340f1813a09c409f81ed05450326772805104e2032206bc0110139032627182bb013a0a8c08380111e2e04fc02f846f04f502be2718061006602fc5a180af00a209c412a8ee50af20acc15b82bb089a0a8c14c816318d6315411580fd019200b402e8f57035e065c358824d104e)))) (q (q (q (ReplayFast.packedGroup 6 0x72439c807704fe1d747c2870a80ef0124021807680db2cf4333406b80961cac022804700d61db43a8806d0e8e199c53586550cae049c31d86610c2e07a4385807f20e235d43c289d30f0501fe23a804900861d741c9835703460b64408856d07b101b6395804b00d61db42d681c90e7202ec38581a3102101ae79188df0d3a1d1c32381c920061ce2033c05f0f1a1e04035877b075a0114024800108a6384c35586590cce019c0ca406b801a103c000843500d6384a033c78f001a103c0e480010e76384c033877b086a01ae793808f15a9019e006840f008a0fb202fc05f00ce00040e4800d081e15e40228043009601ac0d18f63181611a4036807f0116039430a86410c0e412c1e38557042a1c8c16e872480ff012402186fd0e061c14047807787260b741e58fd306ad01b602280431c261cec074870c80d7000479381a320c5019e00086cf03a21b3c2bc80670346302c70980450086199c32b861713ce17143884067801a01ac0338e130f1e3c9c39d889f0cce10d414d86530ef619340258baa80d71b3c035806d1e3e003c0228049008e199c5358655024e18ec33089d500ee2c344e987690eee35d43cb4077824e1dcc3b18d7516fa1e42036c049008e384c3c787890cce2e7c586406b801e011402380671c263c9c53584670256180438b40678ba21b3a030c5c70f4d017e3d385c70f19016e04580ea804f15c41da83b10766009c089841b0039014e6b68db3014e32da025c25d04c6003c45185c501950086036834f0042014a016cee100532e1478540278a4e12fc0c389f88027009c014852b005a026c49b8012805b012c013874d1a3600b41e8827a805b00a42958013802632e2014c04b138e009e2d880270b56004c025802d005234cc1a44029801e16ec02a8b4b056e09e2009c04b005a0ebc2be843500b6004c17882ef005215ac2d585f709fa3ecc02a8c5304763bca014c01300b610d44e440139dc2016c21a804b005a166c1d7857d0b6e16c4239847508ce17dc3a682cb00263424014836b07ad004e26088150026284a014c59b1d7a13bc50d80291e1a045202dc43516850146109842280972e14025810b0bf228b2025c1d50a0a15bc7878106805b149c2d48811170a042c5c281d51e15008e3688880802b09b4558400d8096164401684ef09f23b940288f9720a6003400a83a509fa008c17c800307ba293412a85790bbe08fc049813501e6093c15b82bb14821134742815105ca004c00d8de9071d00b6025800d002a000c1ee80510046293427e859104e215e403081410bbe00b40dd81b5035e06fc08c8c0b1ead00b6028800307ba3b94138804b09fa018478b80a1001a00541d2802305f229340168c8317be31ac04b8957011e225a025c023002a000c028827104aa3b94709804b1e4e3c8c04786930c9201dc4a5806714b9012e0288271000600540118e1300963b94001800d002a008c1d283dd149a016c4a78ffb1321016e006802300063b942e8809312d62574063832a805b014415d8a6e8047016c747805b1dca000c1ee80a3004613f426a8dcd005a2042011cee50046003402f402380a2008c02d847500d601fc26c83d280ff01ac02d856d09ae2042035c05b1d1e014413886a1001a29ea034c3dd101611fc152405f8db6054202dc107002b0054236810300b6017c49583d480bf040c028801500b60c0478c846d001a000c7728579095216e415d80691a21016e0818051002a11b400183dd1dca423c006857900be12a402d85b9056e0aec03483d50ace15c42ba837d051a0dec2808381048d01a61ee908f09fa0df4034405f80a20054236800307ba3b94847800d056e0aec0b086d700be13f41c4806982ae42bc068405f802a11b4772800d00a20adc0b086d70576040c00183dd211e09c41ea85670ae20e141c4805f02820e340689053182d017e15d8501071a13ec8298240802b040c00183dd1dca028c006800300a209c4772801509fa0be402f822d00d2094420e8fa680bf3b9402882710006003400a84fd04aa017c04981350132225461288c680bf01dc001401580a209c4006800307ba3b94035838302b2373418a837d002a017c1ee819f00ee2e5c034406b80a209c40018ee500d61b1c03b88cd14863df44a7407780821074635406b800601ac01685791d5642bc0288ee500ed01ae0288271001a3b940358c29047e08b415d8f5700fd01ae0068ee500d60bec0aa8051001a0864057406b80a23b94035807782ae02ba035c05104e2000c7728f05047e01ac16d82bb128e105c069406b80d21b1c0a580971b56369c6d28d1f05ce36a2030c05100473b9400183dd014602ba006cee500060f7404a846f0146003427e852900c100360288271001a3b9400183dd012a028c15d807700d60274011850f1129008e04b8b970046366a04ec81f172e232c412409580a209c40068e1280ef0144138800d1c2614b400183dd1dca30f40518094801b000c1ee8ee5001a11bc05180771f120256016838900b501de0648077001a01ac772805100060f74051827101ae0e8c15d80d120a60544009805d1e6e02745ff809501121eb206bc00d08de0df432740c98206003203bcee500060f74051800d0a5211bc00183dd09fa0182035c46f00060f7402882711dca050409f84fd0a520284030c32d062200b62ef850907c6) (ReplayFast.packedGroup 6 0x11a40284129944e024a036c04b012601041398c7880a30144344810300da401a059c3151b9a0b3a04bc535121d01ae83c8e4e80cf0054059405b85c2024a028c05100ce016c0948aac80d341e40a6405b80d609bc034805b012e024c007804118bd01a6099806b03aa124c049826f001e04d4034804119a504d603581c90126016c09990070ba223744ec405b80b623d4099c06b0126003421c826f001e016c020834118bd025e044808f0fd901ae0358096817b14ac5bd826911f5025e04b81291621025e02d800d081e024c0998439086e02f43df889d11b623a419f8bdb012e012c85540bd80d60034099843715ae02f40358f7d130102f600681330872024c207805b0fda259419f80bc8267024c006840f00b604cc21a805100da384c402897d1e4e0cfc80181f50096190c3228ba30cb619bc17083c715f6154c58084fd15fa14dc2744133826a04cc02841358126016c474896f159e1fe45df80890096352a099c5c701260034207805b1c2620144be8089017b012c5df80970c8a178c05e40678b8a172450a405b8002016c033848c8253170c02841218646024a08cc3250125045618f809281af035c0f3411388e23d8a049c093149224bc227800d08fa024c2e28129086e10e47668113039226dc46888df1495044e497844f001a10dc766843908fa024c2e28a4b151e2552088c0d10a0501262cf86ed0c7e172c2ce80490ee903e6515893f053626b2034c06910160bdc40140f398de31842e08c6c81e3186c60340eb80f231240b840d78b86038a068c0d10b32035c0cb80e5170d035e06885ad0af612c42cc82030aee035c075806f80de0af206bc0d701d716640688bcf01cb039410840d781a216b406b83110fb101be099806e81af035c51840e99eb22ff4042884281af166425880d701a215ec10180c3026616b43ea852b0aee16745c38f59010a139c074884317f903a621d866a81a3293c0788529096203a400780d30dda18fc0798f7b024e136c16c80eb051e034434a812b0b962eec43340f381d61734081892881e303a406986ed0c7e003c07880c3024e3dec4de40f181d2003c06986ed0c7e030c0938f7b01a21a542e589c5139e3f5c04940eb81a203a410780d30dda18fc00780f10186049c07540f181a203a42ce80f101e61044095810d082903ce07480d101e203cc07c85cb0256219c086c46f021903e62ce80f301a23cf2079c529096203c409384db05ea0b640cc80e901a61bb434a800f0de212c42bd83c5074e254c2d5901881e30344074820f001e034c376863f01d73dec10d85cb0fad034607484b102fe003c06986ed0c7e049c7bd80d081cb080c01f82a901c903a600a877481cb3f9c20f40d782761e7c06140d3970e167478585cb001e03940748ee70b86172c06b85cb0eea003c2e180d281d3172c00785c304d61dd407480d38b3e2dfc06940e98b3a10c449740e59736293c2cf40d78856034e5c28aca81a3172c6cf404380860732065c0430a9d03266e981e103ca214a063c5970962050a00ac0151dcd02ee172812f00f2082a057c6510d46031412c89d6813b04ac80e407984ba01e204ccd27145d0256134802a80f3012c0008079001e1714133408b838e267c10c40798096000403c407f9a92140203bc12b034d01b62e3805080d7171402840678b92016a032c5a519dd017e21c800c80a3014452d405b80022392028c051057e2c52028c05b09fa23945828b1300a2000400688f9009604bc593805f155d016e28088e5001a1694000804b00822c2c589806517ea332c1838ad9179a016a032cb1316162c3c2a1853319a901860ce8cc280bf10e402dc5d1160501462078431083a2c5400188e4809321a4028404781f20192022c2351fcd010e02185c30b961e92021c04500861c4c3d240458b92010c3a4871300870124081804900be000402d872f00ee011c0068001086e103c021806b00da019a021c04500861bec030871480ef3c64316406d8af2068c36e80450086023c56a81370e161a7430c89e680d711bc7c44067808a010c382875b00c31a5c4f3405b8092017c00684390002011402187270e0e012c02d4047801a000421c80450086011c393804b02061c1c02dc08900da1d0c0e480e90e6d011e000872f001a103c21b800100b6010c023804b011e01b480780610d3a191c80181030e02072437f4061801a103c0478ad5086e15e409b8ba90ef21df4384875b0a52302a02dc05b0c2a1904303806101220f1c2ab804b042901865ed872880b70114021805a80bf1e9c2e287a28093017c0338061000201ac03b8f1f03460124022807f1d2611443bf800d086a1dda03fc00d0af2011402480430d4e1aa435586850c76186432c81e90cce01fc3cc8095011610d438387430e9e340c3ac839306b1025602483ad08f6060c0c5873503921d0203fc095001a1d3c03f84351d99025600685790092010c03f808b086a1c1c3a18d030eb20e4c1ab82df09fa1dc2045c76b0e8a02dc384407f801a01241ee8183087a01fc39980b70dfd01fe0e4870104c2204203bc00d081e01140248047139a2b54354866100ee022c37e807f0e4a3e5448789d30e621cb428a868280ff00342078049008a2c2416e872280ef01240228baf139901ae006840f0af2010c395804b00d61de421a876d0ea2068c047806d0e8e)) (q (ReplayFast.packedGroup 6 0x11e0fc876f03fa16b45168f0b012e011c5a48ec3022e031c008905e808f1dbc5168f0b01120374068804683f31dbc2d68a2d1e16037427f80890622011e16d8046833f067c11d4117802e417c08b402d9be60adc64740299cb6333c1658e64800700b4014846d086a000c2ea41a5850a1e4a060c1f7042629ac32180c1018a0f9c0888283034a0a640268295049d067e2e3823682ef04442d481830b3212e4141852317c6067c1479000828f0ff41f781cc82772acc785413785a639aa06bc0d505120a8a003c0d7000d01d606b8074826309e413f817281db05ac16e40e78ede0a6c2e281f91df205ac5ca8f8681af0b6c06e4097812e040c06e4097812e1e4c044803f04fe051c2918001012a035a04bc0950112039c1508f590182025c066876f02563be2066c0ed04a204ec21181e1019903b610d864505b624ea04bcb6502ee09e4044831104d209bc2568507134204dc098809681cf09e404a808901da0c4407380d784ea050406b8d5681cf03b48118279062209a404490210182039c30a867f17623be2076c2db01da1dbc0708089008f011c00340ed812a022412f8bb90c8a185c16d80ec85bf3cbc322866f1d4104c60988bc903a10b7612381cb1a72096216dcef9009a043a16ac2bf04160f2a12fc1810b8a07720d3c1151bf102260448001020624f2044c1030002017c12f85c5034e02240bc42d39cde112c6f142d185060842115c5c9038504ce36a8b2908f608aa06cc29502661bdc14c801701b1024e1828092859f0c5c04942cd863a024a165c31b01250b16190809285870c9c04942bf8852024a15ec39901250aee18c8092856f0ca404942b5883a024a159c30701250ac62108092854b111c1e040df888e037a028c45d00a10a8e22f8050853311840284295868a0142147c34700a10a36245805081ab0354028428b877a0142144c46b00a10a0e233805084ff1194028427d876e014213cc5ab00a100ee03c803a808701cc021427780f214fa09fc56d027d098e03c8480824701e4091417180f205c20bac07902e9000e1ee8002836b16b40da41b984c606e207dc07901f5040603c810084e312c42cc80d284df049c13e80d684db0e4c049426b8462069c05d8acc8027004c3fa426980262caa0b5c01302d501d60098074821f004c087426780262d12132c01315c90986009879484bf004c187425d80263ac212cc01315e9095e009895e84a3004c46b424f80262a6a126c0130fd1091e00988188483004c447423f8026224a11dc013164908de0098b3a8463004c54f422d802627d2115c01315f10776009899c8397004c4f841a7802624620c0c013133105e6009881c8277004c41741378026223c4458535112504d60098dc8812f004c48c8097084504461d8805081a716b4101816e81a311bc0d3401380262b1a061c0c3110e079442640c383ba078451140bd83ba250204ec83d03ca20d2024c46f028d004e0e5897f009203444c587d90126004c29185a904d22e1409d40498b3a3c2c04980490026148c4c585a904d204ea009c7d91866004c1cf859d013a06040888048813b02f4009846f073e14a42e182690b3a172c77a8793028e27cc4c5876f14ea02742078a4f0c562d4a05ec013021a0e7a009c39f002611942d5827b0269004e1cf859d026a262c00980bd170e040c09b4013873e262c02880c3024e170c2ce80d30dda1b2400980d1120605e4211890f0a1a24320bcc05101a61bb4352863f04d23dec2e785cb145e2cdc84589f31f5a3a6a009c39f018604d4093839f0026034c376863f1316170c134859d1866172c3b78f2f2146206a09acc330b860e7c06181270b3a04d406986ed0b96276c77a8793145a18bc40d804d034a05dc0bc8b6513e504d613480931316012409a4217926a01420e5c1cb001e21820e5c8610396161410b80d30dda1ad409384cd05be024a10ecf93028908665a68050842f276c0e5c2170b5a072a10bc21710c2034c376863f1872085c097886101a61bb410c86b5173a170c4f742198b52072e0e581e70fb1085e3ba88610b3a12720e5c1cb1de905b62b6816c8423116c02841cb970e072c00780d30dda23842ce85cb0542108a106c09307120dfc3d041ff870627ac0ff420b85ba024a0f6c0790b7507a600b8fc081230244141406f840616b40378b6c83cf14b40f1c46f02e5077e27784f702dd0106020809283ab07bc006850483a7397c72c844b1bbd0746098821a839f22044168d191089073611f80928387283c2e28a1081d341e407440c7a0f2031a0e0d079111902fe83c80be837741e452f4033a0f200ca0dad07903a505b683c816c835f41e44fb4193a0f2064a0d6d0790bc106ae83c8ebc834f41e437c41a3a0f22c820d0d079143d067e83c851e833b41e45e9419ba0f226920ccd07917a1065683c8c9e832341e4166418fa0f234d20c5d0791a15061e83c885a830741e4684417fa0f23e120bed07905a105ee83c86b082e741e42dc416fa0f215da0b0c00d0ba9055683c8f12805705f40154151a0f2340a0a6c3d91f3a351a0a3d07917f9050e04f83b507b104fe83c85710b0504f683c859b1a2a15da09dd07910b604d2024c13b04d2262c1cf87d920f211b409384d709b22ff468b8a4f0b02012209dcb8718020e7c0618d75026f09a44c589a6826b16742138a748267) (ReplayFast.packedGroup 6 0x1402015c0070b6e408c03385a30002005401582af1db60df4038402b800e044c0bf83a4804f001c81185ad03fa019c2d1817309ae140450d81a302de09f401381d90002005415783a51db602e482f4027800e16b40fe902300ce168c0b984d70a02286c0b78003017e051c2648b8c80270acc745401188da0584003ca2d000e004413c8f0b08da004c78580270022025a013c0070022044413c8503000200ac0138793009a060c2118047206e0862013c503097200ac01f80070022044413c8f0b01120004026800f0b3205bc1208423039620dc0bb80d900c6091c0958141004e03340608d2b050208cc696404d8056000401f8007000608dc12c81cb01ce0602015c0010ede140c0268793097200fc003801102223c2c044883701b2025477c80dd0056043a026c001007e141c77c809304cd00fe003801104f23c2c236808900021dbc206827b007d011e13482630395004678580890002001c00180590ede040c008804709061714076404780223c2c08180010ede02240bc822d00f23bb2008c0071e160044206879300021dbc23680890b5a09ec02340119df220dc00385031e160134001859901ca003c02c83ad011201bc09580dd04ce086c366864309060a740088236809b0254026806f80021dba026c04d000e01647858089000604ac1768643053a004411b818109060b742d680d106221e4c8378268802304ac0f08010809b01340008251049a093c12b82db04b5013641b80010ede03740268f0b011204ac1a182ec80b3001c00181348093334472e82cb1ccd009e120824f009a091a008c04102e9001e558876f1e16009c00385c504ba28b4044801104620c44068803f84d200fc3c94011812a001c0088ef9027603745168089005704ac80680768023009c00385c504ba28b4044813b041e079c087826b1e5e0374133826900f2004429581dd02620eac10586ca804f07dc09d820f000e0d8404a8f2f042a3c2c2e286450cde009c11f802b05aa043a015c4e303cd009e00381f7008206e2003c19f004e28b40038103145a2ac42118f2f048e0254294804903960434120846f01123e0c31e865111be0964015805904fa0a343c9904f00a100ae32883ab018a02bc0d24007804e2ac4211846f145a02247978269000e040c123806f03960664120802b0976025c16f81d080df0964211816b11bd001e51681031562108c797846f000e072c0fb8269048e01d413c828d03ce016c0378265081e2dba03ac247145a3cbc237800703962ac421183ab018a01d401582370b7e024203ac247084602240b586cc804f28b400080a7145a3c2c0448f2f049e108c03a81030a56091c0b581310756082c01386cb039600440c04075945a3c2c081806300e9029e5168f0b049e02241348f2f0176000421140938f26048c3b74011802228b2037c27d00a2343c108405989660a543e88216809f0214152402784163ec2010c07d09fa0004006805f0b4a00841d284731f1205041d28473020e0e04408805902a20df41b2814d0495008600685a50042009c34d800302860c2a013c69b00be01bc27e807d0002003401085a50096083406384f9000a000c1c1838b07b20ed404f8093020e05040bd8811004e313c0d881b700a605940278549153101be0018001009600342d2807d0042031c27c805f08e63e246ea816d020e0544125402180be041c00683cd07a213f403e80010b4a012c02f8003102201bc07a905100420e241c181ab05a2020c06f8209043a024e02580031c26303c0ff812f011b32446ce80a71aad0086001800d07a213f402f80010096169403e83cd102201bc07a905105b200847c4815102820c2c04681a71921023641582bd1542073a010c003001a0f4427e805f0002012c2d2807d079a204403780f520a21b6c10e830b20a2012c27e8e1301de317c63c8ccb1922312c046811707d2024c66980db070a0e3406a8ccd0a9a088c01041179e6209b415e8a8881df0454617406f86da33b401780ef05320bf406d82c700dd03a609b81d302320cea063c01d0051026e02585a50b7501f60f685b10ada16941ea40558b4a177c2b585910bb20b342ee837b00aa2e2c1c084fa80df04dc19d81151cd237842258e62803b007466481151cad00761678119199500460e481f3002200747ac81c90276026c82f81f30b323d6415482030b5a01f404281df04a500460f98f59039204ec063809b00de16b482f8f0b002211b40f381e8818f07245b285ad03622dec785401d945a2d940d8818502760a847ac82030b5a16641b080c7028a12c4138819d036a03a40428411087e364400e81330515031e5168b65036204ec7ac80111e16417c098409b945a16b4785827f04f62d240aa879301121dbc023c269007f12b413b403b84fa0a342028210800f16b4003801384f61412003c13b145a00fc00981811e1608dc2c480031e5e025c1d5804703ea091c130820f0b5a001c3c9816b17721b2c31e85fb095a09a4188820b021d001e00180131e1600fc0c0804701a2043c0fa8f2f04c200ec1348b5f000d004e009803f8406166c516803f1eb22d941548c1f1e16094c04b809b20bd004e51680470b5a004c2e2823f00f217140ee80dd1e162ee432183e7018e1e4c5dc86430c72096c28882db062209a2063cf0b01a201dc0874013808e000c04485d10025))) (q (q (ReplayFast.packedGroup 6 0x11c0108145001e00f4060815d00c60b5c080887f011e01044f180c9196d0076002800f00a2000200cc047000a040c04f8204802f001403f81030002003c00c85bb00a6011c18a8017003a042400f4017802e001407381530315014e01e8f1700a6026c0ae4053800a051400082eb0a02003c27c80518212031a025c05b123d00de08a803680930a5c08b4043800a00040b683f3176d00de002800f02d100d6002810502750016002800101da01fa002c0a30009007601e804b0a02134400e403199e633642e08cf08057078404e400580fe017c002802b031e000401e804b0166135417c806900d6043c043805280570014000803d0096012400f80c70706127c06b802b007a012c0638383003e12541c5809b0062332463c8cb7199a335401b80fd069a010a018c001093e007c24a8035023236f471d81d31cc203f40a38c4f008500ae01e804b026a331c08c8e54800b000425380d9000200f402580b3020600140548051008e00ac17c8133026e01b4018808c80a303640818dcd0082332c0b08cc6800b000400f803d0096007406c85bb0166040c07481bb062a011c27c809b000a03ec03e804119910126253800080472a84011400180fe0214250804901820594028808100020acc0614081810202e47204001800203bc03a405180920214060808101de0df402881591c790146040808501de0df47348e670176159c0a1800107c2120c6df84a5014a0142042c165003e01e40424049807a012c04d8165010a007c1be804900fe16ec280822906ce13644d481c4810b03bc0484049810a0122000c09b02ca000205cc2c5196d000600080b90ba62cca000c1570dea00f408680050296000465b80b51ad900060a1800082af050c0ab40cf819e2a9c1588ae082d30a4c71e416581ca02ea031c54300c6054a048c16902ca37340488e6682d305a409082b7199105a672e811919a10596166811519a102160428ccb0586395a042c2bb058a3322041c085010605ba091c16502460adc1668cd882cb336c73b82c51cf5048e66e81151cf103de12a812302ca018416580f682cb0aec1618cbc824732ec72382c51c9501be091806f1671048e117842f058a374206dc23503bd01f6089805b024500fe006805b0416036a000c001007d00ae000802a800f01f4003405580020154003409d80020272061c001018501b6000806c81f3000407c41618002075a030c061000d019603280068133000404c4159800212da0aac001038103de07b800682a3000415c410980020422064c001019105360ec8006828f0004143400b800e000400540878002021a0a2c243000d050e608800682770a7c00341378002424a09ac001055d04ce000849882633414003412d9886001a095cc5b000d048e0008840823f00041fb411780020dca089c001102504460008764821f0004821410d8002230a085c001101d041e7a48006820b00041564103979a001a077cb93000d03b621b800681d3168400340e78b2a001a072c591000d038e0008a2081bb00040e140db8002280206cc001055503460008a1c819b000445f40c580022502060c00103e102fe0008272817b169400340bb8b4e001a05cc001144902ce21c8006815f00044d740a1800e007c12a81a90142361c1628c688153136437040a1800e028400f85a5011609540d480a7857e0032050c00118d213e46b281ef1ab1026e00081ee812b001c00f85a519f1020601e804a80c7047c16b402986da064200fc30b000e00f4025801f179a000c031401f8002001c01e804b199e414404f80a31aee020405a8e6d003e001c2ca803d00963064103816f087a127c2518051026e0e0c01484d105d500b6000814101c603240f8802d0129019e033803c812f001c000811118b6175204ac0010282038c06481f11be9024e15f8cdc81230adc665408b8022000c0594089856a0b2203fc0010ba901de000878680eb000411540718002042a037c2cd085d017e0008104801b2824000c007001a1694000802180f2017a000c001004202245834063960e35da02fc04118bd0086003800d0b4a001c00680010096017c01085bb07a226a40b9405f800e0864010800d0b4a018c000805f0006012c06d806f018e0e0c18a801920be03a2037c007001a1694000804b0b76008402f85010d160e92031c007001a017c2d2802100de018c03f83a480c7001c00684750002012c2d2802100c6000c0f580c680df00040374063800e11d4006800100c6026c36b406f809616ea031c007004226a2026c001004e0aaa01ec0010079011e27e8006807f250c0f2899a807b1754003803f000200540238bcd004e12640f68079056a01046688439102600f4420805b0116332201ec007007e00540008027008201e4023813909fa07c44198f0507ee32dc01e81e1017900fe0008015007e408c155403f802a001c5e6803f0441011e00385f3000200540f6804d0b2213f42d38439008e204c42080790082016c6488cc9025a0be44cf883280b3001c2c8817d054a06aa015c1ef005501360038015000217cc5e6804703ae01e40208ccb02b207bc0ae4047800e000400a85f305562f3410f803f84020284054402b80f2331c6fb81691c71009e00385fd03fa000400a874b1692001c2d681fd2046019c2d18193000602fc013802b039a3f641dd8ea70626) (ReplayFast.packedGroup 6 0xc007808b07aa002c2b883b5013e04141c683850246364c5c885210002008c02082b512b5008e4f2829701c5000615980011d1a3a2415b8cf2803f006400f8007000a000c03f80b31d6a022c0968ebf020a0e341c285711b2605245c8852100462cc40208032804702cc0018023011201044ad4023875a162c15984af09d61b1433982b507d50066003805f08ea001400a800301ba0b2403f80b31d6a022c09680191d7e0b64082838d070a15b42b881231b262e44290807513a223cc579833101fe054413d8874803f11e4005401d81661132003c00300ce001a00bc0990189000600080230a6e17240624001805e000400b84dd0a620304280903b0e322e441c18041057e0ad400e800d0006056200ec6111941005e017800f09ba14c4280804120761c645c88383195a139400f40018082005403b8531005e00c429b85a9001e161c2e480af002e049c09780d10e3212cc186838305b200cc06e80030002003413e808f003900ce15982b519dd005e2988031015e16a4007801701d618f427084e51c1a0e9c01980d10e3212cc1c1800119de0ad406e403396ba005a018c0ad0a4e00546d68189013606fa017c5390215008e29b85c90046019c001800d044e01340138099005b010415f800f19b9008e2e480230a6e0332014c0410125008e1078227000d000609e8000804301e4030401f80ca000200ec0791f61005e03c8f7a801704c403f40098a0200160008047000a002c36d80bd001200441ea80211e89002e00080bd0012004400e4009800200140058047017a0be40e684f90012005c011801f1d5a32ec15b8e48804738a415b8ca4803f000400b8009017a002c023800505f20734276802301ca007c6728ceb00e615240ad8c930052335c0128f170d420e241898135020a033c31b80d280530004023800505f2002c004802319d600e405e81cd09ba032c1c48ce8804b0054026401f802e002c15b80b50141005e0008009017a002c023800505f2073427c8ce71c56026c0b18e4a8013000405e8047000a007c004801702323ab466140178012002c02080948013002c09080a107860032002c00500120e0c8084007817e0002002c05f0002001c0128005032a071c05e80bf002e0c4c0334017800202fc0fd8066800b00040038025032a071c060800b017a005c002823d00dd005e23b8016804b11dc00080bd003b002c0e680178002002c05e8389095201fa003c001017a001c012800720cd002e0008029017a01fc6b98001001600a400380bd00220072005c0010052000c0338007017a00441be83a5070202fc02f8feb020e036c00583db002e2e3a014c001008e00a405e837d03aa0be407b801f001a000405e82bf0082339a00fc03f03ca1fcc549820b157500761b2817280370ea40b3815f1b6d002602a8000800b017c00d8079003a007c00a80470012050406080e70aea00bc0168031089a094c03d84f309f2001416c8033031a3cdc02081cf044a012441040338002066c02240318002002400a80470282030411c811c805f007c014c3a300fd006e000801b01b600240608015008e046a00ec047002a006c004801f02820304014805f03220da400e40298052182a012c01111420f54179800b0052017200fc04700be007c747898507660bf4010c02f0015007e000804705f2002400a81410182007c010837f06fa029c07b815900820b02010c04705f2007200fc05f00fe11c40a6401d800a13e408e4009803a002402f401d8036065429681e300e1006e2ef8f910a110026000807f002e11c40d78197008e137407382f90012008c00e85ad0406063c06d81830356094c002837b014e006c01281b301e9006e11380410035007603f8017008e0be40118009035e065c073801f004200742b9810504a5008e2788381000900860008047002a053c06d809b0b5e06fa00ec1070706007200fc0e70136041479982530ade061c0d8811c803b010426e8227014e006e263895b01e232b2004c07f08e2053403f8471003e03d400480d50ae2039c2b680830aea005c02382f9035e0054027801900b2006c350809b07020dfc0de80250082007434082c119ce04a4576401d81e6091401880ab057631f2004c57101ce15b403f8471003e03d40418017008e06bc06f8009007612a404d838106fa041408381491e6606f4093844d05f201040b886210c7e008400e82450062170415d8cea804301e417c80150d023d3c0258ce6803f01fc2b681870aea011c00b847101c200cc0a3805703660a44092813f05f2089c00c838106fe0414226801f0d0201042638c6b054e322200fc44d0b7e007602080f3048a02ac642401989520e240024017808e04ac6b983b3000e419c7ed800a801f02f40004005800202f40e64001802e0084002807f028a003c01e85bb0032140401a805100a6026c00e84f30086040400083a3003e00dc65b8c910a920fc40ca802280a72d8c00240518206027a000c005028a000400782f900a1010e0008005028a003c01e86e100a100d600280190a02003c2dd84f909da007600280e700fe010c0698103020a06841244019800a003c2dd801700fe040c0738047003200740d68203034200d200ec07f008e001400785bb0042051401e801d09b2135402982290162026c0ae80630201014e002807f003a135426c80170032)) (q (ReplayFast.packedGroup 3 0x11c08f800d17ee32b40a5800703b600ac09c8b38801b002c00a8003004e047c002804100020afc007854301f214cc67e400380160094007802900050016001800b004a009c00a80050059000600081128017002c00080a68017003c03b804118d6023c0014007857e010404d8020800b005c4288ea880070034000c00100be02dc0078011000a26a41ed4001801e00441ea800f002200042b6800500060f6c4d48154800715b403f8005000608a428040038002000c1be807f025a025c1bf8005001e0304003801b0192030c24182b50025001e001807f01ba04142e981110039000604b801f0032001c02f8475000a) (ReplayFast.packedGroup 1 0x2c00a8027000a000c0008009001a0794003400d8016001400a80270006010400082bf001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27873 : (runProg 6 (evenMask 217) (s27873,get4 s27873 0) p27873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h94 h100 h103 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u16 := (R u80 Z758 80)
  have u39 := (R u103 Z1977 103)
  have u52 := (R u116 Z2666 116)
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
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have good : Claims4 f s27873 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5026 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1271 121),Z5602,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z6484,Z2232,Z2232⟩,⟨Z3427,Z7547,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z428 65),(R Z5300 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z5718,Z1461,Z1461⟩,⟨Z2408,(R Z6759 u68 68),Z2408,Z2408⟩,⟨Z3671,Z7799,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z725 7),Z5401,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u100 100),(R Z5820 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R Z6885 u74 74),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩,Z4067⟩,⟨⟨Z1047,(R Z5485 u120 120),Z1047,Z1047⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z6114 u74 74),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u57 Z3019 57),(R Z7146 u74 74),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4623⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5194,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5643,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2253,Z6580,Z2253,Z2253⟩,⟨Z3509,Z7594,Z3509,Z3509⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5321,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1574,Z5754,Z1574,Z1574⟩,⟨(R u80 Z2489 80),(R Z6807 u68 68),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3722⟩,⟨⟨(R u65 Z854 65),Z5422,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5847 u120 120),Z1827,Z1827⟩,⟨Z2771,Z6905,Z2771,Z2771⟩,(R Z4251 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5511,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2055 u39 39),Z6180,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u116 Z3105 116),Z7216,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5222,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1378,(R Z5665 u100 100),Z1378,Z1378⟩,⟨(R (R Z2292 u76 76) u100 100),Z6708,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3566,Z7693,Z3566,Z3566⟩⟩,⟨⟨Z599,Z5350,Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5780 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,(R Z6834 u68 68),Z2556,Z2556⟩,Z3786⟩,⟨⟨(R Z912 u84 84),(R Z5440 u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u103 Z1900 103),(R Z5964 u68 68),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u103 Z2863 103),(R Z7041 u74 74),(R u103 Z2863 103),(R u103 Z2863 103)⟩,(R Z4375 u100 100)⟩,⟨⟨(R Z1126 u94 94),Z5542,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2131,Z6256,Z2131,Z2131⟩,⟨Z3231,Z7252,Z3231,Z3231⟩,Z4946⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5267 u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u20 Z1405 20),(R (R Z5690 u100 100) u120 120),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2346,(R (R Z6739 u68 68) u74 74),Z2346,Z2346⟩,⟨Z3613,Z7747,Z3613,Z3613⟩⟩,⟨⟨Z652,Z5377,Z652,Z652⟩,⟨Z1726,(R Z5799 u120 120),Z1726,Z1726⟩,⟨Z2626,(R Z6856 u68 68),Z2626,Z2626⟩,Z3835⟩,⟨⟨(R u20 Z975 20),(R Z5463 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1957,(R Z6032 u74 74),Z1957,Z1957⟩,⟨(R u121 Z2953 121),(R Z7099 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4531⟩,⟨⟨(R u20 Z1195 20),(R Z5571 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2196,Z6404,Z2196,Z2196⟩,⟨Z3328,Z7355,Z3328,Z3328⟩,(R Z5000 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5040,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1279 121),(R Z5614 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6508,Z2239,Z2239⟩,⟨Z3439,Z7568,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z452 12),(R Z5307 u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1490,(R Z5722 u120 120),Z1490,Z1490⟩,⟨(R Z2427 u39 39),(R Z6775 u68 68),(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3679,Z7826,Z3679,Z3679⟩⟩,⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R Z5407 u127 127),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1787 u39 39),(R Z5829 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2731,(R Z6890 u74 74),Z2731,Z2731⟩,Z4087⟩,⟨⟨Z1058,Z5492,Z1058,Z1058⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z6128 u74 74),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u57 Z3031 57),(R Z7154 u74 74),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4659⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5199,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,Z5648,Z1347,Z1347⟩,⟨(R u12 Z2257 12),Z6604,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3522,Z7607,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z549 12),Z5331,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1580,Z5759,Z1580,Z1580⟩,⟨(R Z2501 u128 128),(R Z6812 u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3738⟩,⟨⟨(R u20 Z866 20),Z5426,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1836,(R Z5852 u127 127),Z1836,Z1836⟩,⟨(R u126 Z2815 126),Z6912,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4279⟩,⟨⟨Z1103,Z5515,Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z6196,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7222,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5238,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1388,(R Z5670 u100 100),Z1388,Z1388⟩,⟨Z2308,(R Z6720 u68 68),Z2308,Z2308⟩,⟨Z3572,Z7707,Z3572,Z3572⟩⟩,⟨⟨Z620,(R Z5356 u100 100),Z620,Z620⟩,⟨(R u65 Z1692 65),(R Z5786 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6840 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3803⟩,⟨⟨Z917,(R Z5446 u100 100),Z917,Z917⟩,⟨(R Z1922 u69 69),(R Z5984 u68 68),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2888,(R Z7047 u74 74),Z2888,Z2888⟩,(R Z4459 u120 120)⟩,⟨⟨(R u7 Z1135 7),Z5551,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6276,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7261,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5276 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R (R Z5697 u100 100) u127 127),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u126 Z2382 126),(R (R Z6743 u68 68) u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3635,Z7751,Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5382,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1735,Z5803,Z1735,Z1735⟩,⟨(R Z2635 u52 52),(R Z6860 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3841⟩,⟨⟨(R u20 Z982 20),Z5468,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1966,Z6052,Z1966,Z1966⟩,⟨(R u121 Z2957 121),(R Z7104 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4551 u127 127)⟩,⟨⟨Z1206,(R Z5580 u127 127),Z1206,Z1206⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨Z3373,Z7494,Z3373,Z3373⟩,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5048 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1302,(R Z5624 u127 127),Z1302,Z1302⟩,⟨Z2243,Z6532,Z2243,Z2243⟩,⟨Z3447,Z7584,Z3447,Z3447⟩⟩,⟨⟨Z459,(R (R Z5311 u120 120) u127 127),Z459,Z459⟩,⟨(R Z1498 u94 94),(R Z5737 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2438 103),(R Z6796 u68 68),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3696,Z7834,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z828 1),Z5413,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1805,(R Z5835 u120 120),Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6894 u74 74),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4119 u127 127)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5500 u120 120),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2030,(R Z6144 u74 74),Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R Z7167 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4679⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5207 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1365,(R Z5652 u127 127),Z1365,Z1365⟩,⟨(R u12 Z2262 12),Z6636,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3530,Z7633,Z3530,Z3530⟩⟩,⟨⟨(R u12 Z556 12),(R Z5340 u100 100),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5769,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6818 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩,⟨⟨Z882,Z5432,Z882,Z882⟩,⟨Z1876,(R Z5865 u127 127),Z1876,Z1876⟩,⟨Z2825,Z6961,Z2825,Z2825⟩,(R Z4311 u127 127)⟩,⟨⟨Z1109,(R Z5521 u100 100),Z1109,Z1109⟩,⟨(R u121 Z2115 121),Z6216,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z7234,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4928⟩⟩,⟨⟨⟨Z269,(R Z5244 u120 120),Z269,Z269⟩,⟨Z1392,(R Z5678 u100 100),Z1392,Z1392⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6726 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3589,Z7723,Z3589,Z3589⟩⟩,⟨⟨Z631,(R (R Z5362 u100 100) u127 127),Z631,Z631⟩,⟨(R u65 Z1701 65),Z5790,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2589 116),(R Z6844 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3809⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5451 u100 100) u120 120),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1931,(R Z6000 u68 68),Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z7055 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4483 u100 100)⟩,⟨⟨(R u7 Z1143 7),(R Z5558 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,Z6352,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7274,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5281,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1433,(R (R Z5702 u100 100) u120 120),Z1433,Z1433⟩,⟨(R u126 Z2390 126),(R Z6750 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3649,Z7765,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z682 80),(R Z5387 u120 120),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1755,(R Z5810 u127 127),Z1755,Z1755⟩,⟨(R u116 Z2645 116),(R Z6866 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3864⟩,⟨⟨(R (R u20 Z994 20) u52 52),Z5474,(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1972,Z6068,Z1972,Z1972⟩,⟨(R u121 Z2961 121),(R Z7124 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4567⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5584 u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2217,Z6440,Z2217,Z2217⟩,⟨Z3380,Z7515,Z3380,Z3380⟩,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5054 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5635 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2249 12),Z6552,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3458,Z7590,Z3458,Z3458⟩⟩,⟨⟨Z519,Z5317,Z519,Z519⟩,⟨Z1560,(R Z5747 u120 120),Z1560,Z1560⟩,⟨(R u64 Z2462 64),(R Z6801 u68 68),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3712⟩,⟨⟨(R u65 Z847 65),(R Z5417 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z5841,Z1820,Z1820⟩,⟨Z2761,(R Z6898 u74 74),Z2761,Z2761⟩,Z4231⟩,⟨⟨Z1077,(R Z5506 u120 120),Z1077,Z1077⟩,⟨Z2047,(R Z6160 u74 74),Z2047,Z2047⟩,⟨(R u121 Z3059 121),Z7203,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5213,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1372,(R Z5659 u100 100),Z1372,Z1372⟩,⟨Z2280,Z6664,Z2280,Z2280⟩,⟨Z3545,Z7688,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z566 12),Z5346,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u80 Z1640 80),(R Z5773 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2544 121),(R Z6830 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3780⟩,⟨⟨Z908,Z5436,Z908,Z908⟩,⟨(R Z1894 u39 39),(R Z5871 u127 127),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2836,Z6995,Z2836,Z2836⟩,Z4339⟩,⟨⟨Z1118,Z5537,Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z6240,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7245,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4939⟩⟩,⟨⟨⟨Z291,(R (R Z5255 u100 100) u120 120),Z291,Z291⟩,⟨(R u12 Z1397 12),(R (R Z5684 u100 100) u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2339,(R (R Z6735 u68 68) u74 74),Z2339,Z2339⟩,⟨Z3596,Z7742,Z3596,Z3596⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5372 u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1712,(R Z5795 u127 127),Z1712,Z1712⟩,⟨(R u116 Z2602 116),(R Z6849 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3824⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5455,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6016 u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7088 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4515⟩,⟨⟨(R u7 Z1149 7),(R Z5563 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u74 74),Z6380,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3319,Z7283,Z3319,Z3319⟩,Z4981⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5292,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5707 u100 100) u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2401,(R Z6754 u68 68),Z2401,Z2401⟩,⟨Z3663,Z7778,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z719 7),(R Z5396 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u100 100),(R Z5816 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2649 116),(R Z6874 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3881⟩,⟨⟨Z1032,(R Z5478 u120 120),Z1032,Z1032⟩,⟨Z1976,Z6092,Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7133 u74 74),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4591⟩,⟨⟨(R u57 Z1248 57),(R Z5589 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z6460,Z2224,Z2224⟩,⟨Z3386,Z7524,Z3386,Z3386⟩,Z5021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5028 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1274 121),Z5604,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,Z6492,Z2236,Z2236⟩,⟨Z3430,Z7548,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z430 65),Z5301,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5719,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2413,(R Z6760 u68 68),Z2413,Z2413⟩,⟨Z3674,Z7808,Z3674,Z3674⟩⟩,⟨⟨(R u80 Z800 80),(R Z5402 u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1765,(R Z5822 u127 127),Z1765,Z1765⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R Z6887 u74 74),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩,(R Z4075 u100 100)⟩,⟨⟨Z1049,(R Z5487 u127 127),Z1049,Z1049⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z6116 u74 74),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u57 Z3021 57),(R Z7147 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4627⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5195,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5644 u120 120),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2254,Z6584,Z2254,Z2254⟩,⟨Z3512,Z7596,Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5324 u120 120),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1577,Z5755,Z1577,Z1577⟩,⟨(R u80 Z2493 80),(R Z6808 u68 68),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3733⟩,⟨⟨(R u65 Z856 65),Z5423,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z5849 u127 127),Z1829,Z1829⟩,⟨(R u126 Z2803 126),Z6906,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4267 u100 100)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5512,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u103 Z2058 103),Z6184,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u116 Z3106 116),Z7217,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5229,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1379,(R Z5667 u100 100),Z1379,Z1379⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z6713 u68 68) u74 74),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3568,Z7696,Z3568,Z3568⟩⟩,⟨⟨Z606,(R Z5351 u127 127),Z606,Z606⟩,⟨(R u1 Z1666 1),(R Z5782 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6835 u68 68),Z2560,Z2560⟩,Z3789⟩,⟨⟨(R Z913 u84 84),(R Z5442 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,(R Z5968 u68 68),Z1902,Z1902⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),(R Z7042 u74 74),(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,Z4383⟩,⟨⟨(R Z1127 u94 94),Z5547,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,Z6260,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7253,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,Z4947⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5268,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5691 u100 100),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2347,(R (R Z6740 u68 68) u74 74),Z2347,Z2347⟩,⟨Z3620,Z7748,Z3620,Z3620⟩⟩,⟨⟨Z657,(R Z5379 u120 120),Z657,Z657⟩,⟨Z1727,Z5800,Z1727,Z1727⟩,⟨Z2630,(R Z6857 u68 68),Z2630,Z2630⟩,Z3837⟩,⟨⟨(R u20 Z976 20),Z5464,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1960,Z6036,Z1960,Z1960⟩,⟨(R u121 Z2954 121),(R Z7101 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4539⟩,⟨⟨Z1197,(R Z5576 u127 127),Z1197,Z1197⟩,⟨Z2198,Z6408,Z2198,Z2198⟩,⟨Z3337,Z7357,Z3337,Z3337⟩,(R (R Z5001 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5041 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1280 121),(R Z5616 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z6512,Z2240,Z2240⟩,⟨Z3441,Z7578,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z453 12),Z5308,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1495 u94 94),Z5733,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2428,(R Z6793 u68 68),Z2428,Z2428⟩,⟨Z3689,Z7827,Z3689,Z3689⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z5409 u120 120),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R Z1788 u39 39),(R Z5831 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2735,(R Z6891 u74 74),Z2735,Z2735⟩,Z4091⟩,⟨⟨Z1067,(R Z5493 u127 127),Z1067,Z1067⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z6132 u74 74),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u57 Z3032 57),(R Z7158 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5201,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1358,(R Z5649 u127 127),Z1358,Z1358⟩,⟨(R u12 Z2258 12),Z6620,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3524,Z7608,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z550 12),Z5336,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5760 u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6813 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3741⟩,⟨⟨(R u20 Z875 20),Z5427,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1839 u52 52),(R Z5860 u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2816 126),Z6949,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4283⟩,⟨⟨Z1105,Z5516,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6200,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7223,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4922⟩⟩,⟨⟨⟨Z247,Z5241,Z247,Z247⟩,⟨Z1389,(R (R Z5671 u100 100) u127 127),Z1389,Z1389⟩,⟨Z2310,(R Z6721 u68 68),Z2310,Z2310⟩,⟨Z3574,Z7708,Z3574,Z3574⟩⟩,⟨⟨Z621,(R Z5357 u100 100),Z621,Z621⟩,⟨(R u65 Z1694 65),(R (R Z5787 u120 120) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6841 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R u20 Z926 20),(R Z5447 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1924,(R Z5988 u68 68),Z1924,Z1924⟩,⟨(R u64 Z2898 64),(R Z7048 u74 74),(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4467 u127 127)⟩,⟨⟨(R u7 Z1137 7),Z5553,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6280,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7266,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,Z4952⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5278,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1421,(R Z5698 u100 100),Z1421,Z1421⟩,⟨(R u126 Z2384 126),(R (R Z6744 u68 68) u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3642,Z7754,Z3642,Z3642⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5383,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,(R Z5804 u120 120),Z1743,Z1743⟩,⟨(R Z2637 u52 52),(R Z6862 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3854⟩,⟨⟨(R u20 Z984 20),(R Z5470 u120 120),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1968,Z6056,Z1968,Z1968⟩,⟨(R u121 Z2958 121),(R Z7114 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4555⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5581 u120 120),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2210,Z6424,Z2210,Z2210⟩,⟨Z3375,Z7497,Z3375,Z3375⟩,Z5012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5050 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5628,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2244,Z6536,Z2244,Z2244⟩,⟨Z3449,Z7587,Z3449,Z3449⟩⟩,⟨⟨Z493,(R Z5312 u127 127),Z493,Z493⟩,⟨Z1553,(R Z5740 u120 120),Z1553,Z1553⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6798 u68 68),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3707⟩,⟨⟨(R u65 Z840 65),(R Z5414 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1808 103),(R (R Z5836 u120 120) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6895 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4211⟩,⟨⟨(R Z1074 u69 69),(R Z5502 u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2041,(R Z6148 u74 74),Z2041,Z2041⟩,⟨(R u121 Z3047 121),(R Z7169 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z5208,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1368,(R Z5653 u100 100),Z1368,Z1368⟩,⟨Z2269,Z6644,Z2269,Z2269⟩,⟨Z3531,Z7639,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z560 12),Z5342,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1606,Z5770,Z1606,Z1606⟩,⟨(R u121 Z2538 121),(R Z6819 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3775⟩,⟨⟨Z897,Z5433,Z897,Z897⟩,⟨Z1879,(R (R Z5867 u120 120) u127 127),Z1879,Z1879⟩,⟨Z2826,Z6978,Z2826,Z2826⟩,Z4315⟩,⟨⟨Z1112,(R Z5528 u100 100),Z1112,Z1112⟩,⟨(R u121 Z2117 121),Z6220,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z7238,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4931⟩⟩,⟨⟨⟨Z270,(R Z5246 u127 127),Z270,Z270⟩,⟨Z1393,(R (R Z5679 u100 100) u127 127),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6727 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3593,Z7727,Z3593,Z3593⟩⟩,⟨⟨Z632,Z5363,Z632,Z632⟩,⟨(R u65 Z1703 65),Z5791,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2590 116),(R Z6845 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3818⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5452 u100 100),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1937,(R Z6004 u68 68),Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7082 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4499 u100 100)⟩,⟨⟨(R u7 Z1145 7),Z5559,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z6360,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7278,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5282 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5704 u100 100) u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u126 Z2391 126),(R Z6751 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3651,Z7769,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z693 80),(R Z5389 u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1756,(R Z5813 u127 127),Z1756,Z1756⟩,⟨(R u116 Z2646 116),(R Z6868 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3866⟩,⟨⟨(R (R u20 Z995 20) u52 52),Z5475,(R (R u20 Z995 20) u52 52),(R (R u20 Z995 20) u52 52)⟩,⟨Z1973,Z6076,Z1973,Z1973⟩,⟨(R u121 Z2962 121),(R Z7128 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4575⟩,⟨⟨Z1235,(R (R Z5585 u120 120) u127 127),Z1235,Z1235⟩,⟨Z2219,Z6448,Z2219,Z2219⟩,⟨Z3382,Z7517,Z3382,Z3382⟩,(R Z5018 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5055 u120 120) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5637 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2250,Z6560,Z2250,Z2250⟩,⟨Z3500,Z7591,Z3500,Z3500⟩⟩,⟨⟨Z535,Z5318,Z535,Z535⟩,⟨Z1566,(R Z5750 u120 120),Z1566,Z1566⟩,⟨(R u80 Z2484 80),(R Z6802 u68 68),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3713⟩,⟨⟨(R u65 Z849 65),(R Z5419 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5842 u127 127),Z1822,Z1822⟩,⟨Z2766,(R Z6900 u74 74),Z2766,Z2766⟩,Z4239⟩,⟨⟨Z1079,(R (R Z5507 u120 120) u127 127),Z1079,Z1079⟩,⟨(R Z2052 u39 39),(R Z6166 u74 74),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z3060 121),Z7204,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5216,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1373,(R (R Z5660 u100 100) u120 120),Z1373,Z1373⟩,⟨(R Z2289 u100 100),Z6672,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3550,Z7689,Z3550,Z3550⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),Z5347,(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R u80 Z1649 80),(R Z5776 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2547 121),(R Z6831 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3782⟩,⟨⟨Z909,Z5437,Z909,Z909⟩,⟨(R Z1895 u39 39),(R (R Z5872 u120 120) u127 127),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R Z2849 u39 39),Z6996,(R Z2849 u39 39),(R Z2849 u39 39)⟩,Z4343⟩,⟨⟨Z1121,Z5538,Z1121,Z1121⟩,⟨(R u121 Z2125 121),Z6244,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3219 64),Z7248,(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R Z4940 u100 100)⟩⟩,⟨⟨⟨Z293,(R (R Z5257 u100 100) u127 127),Z293,Z293⟩,⟨Z1398,(R (R Z5686 u100 100) u127 127),Z1398,Z1398⟩,⟨Z2342,(R (R Z6736 u68 68) u74 74),Z2342,Z2342⟩,⟨Z3610,Z7743,Z3610,Z3610⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5374,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1714,Z5796,Z1714,Z1714⟩,⟨Z2611,(R Z6851 u68 68),Z2611,Z2611⟩,Z3825⟩,⟨⟨(R u20 Z971 20),Z5459,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6020 u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),(R Z7091 u74 74),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4519⟩,⟨⟨Z1182,(R Z5565 u127 127),Z1182,Z1182⟩,⟨(R Z2188 u74 74),Z6384,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3322,Z7289,Z3322,Z3322⟩,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z5708,Z1447,Z1447⟩,⟨Z2402,(R Z6755 u68 68),Z2402,Z2402⟩,⟨Z3665,Z7787,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z720 7),Z5397,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z5817,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,(R Z6878 u68 68),Z2665,Z2665⟩,Z4055⟩,⟨⟨Z1038,(R Z5480 u127 127),Z1038,Z1038⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6100,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7134 u74 74),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4595⟩,⟨⟨(R u121 Z1265 121),(R Z5592 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2225,Z6468,Z2225,Z2225⟩,⟨Z3388,Z7530,Z3388,Z3388⟩,Z5022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5029,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1276 121),(R Z5607 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,Z6496,Z2237,Z2237⟩,⟨Z3433,Z7557,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z431 65),(R Z5302 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5720,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2417,(R Z6761 u68 68),Z2417,Z2417⟩,⟨Z3675,Z7814,Z3675,Z3675⟩⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R Z5405 u120 120),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨Z1767,(R Z5827 u127 127),Z1767,Z1767⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R Z6888 u74 74),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩,Z4079⟩,⟨⟨Z1054,Z5490,Z1054,Z1054⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z6120 u74 74),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u57 Z3022 57),(R Z7148 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4635⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5196 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5646 u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u12 Z2255 12),Z6592,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3515,Z7601,Z3515,Z3515⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5326 u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1578,Z5756,Z1578,Z1578⟩,⟨(R u80 Z2495 80),(R Z6810 u68 68),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3735⟩,⟨⟨Z859,Z5424,Z859,Z859⟩,⟨Z1831,(R Z5850 u120 120),Z1831,Z1831⟩,⟨(R u126 Z2806 126),Z6909,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4271⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5513,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6188,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u116 Z3117 116),Z7219,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4727 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5232 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1384,(R Z5668 u100 100),Z1384,Z1384⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6717 u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3569,Z7704,Z3569,Z3569⟩⟩,⟨⟨Z609,(R Z5352 u100 100),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5783 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6838 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3791⟩,⟨⟨(R Z914 u84 84),(R Z5443 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1905,(R Z5976 u68 68),Z1905,Z1905⟩,⟨(R u64 Z2886 64),(R Z7043 u74 74),(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4387⟩,⟨⟨(R Z1128 u94 94),(R Z5548 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6268,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7254,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5271,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u20 Z1409 20),(R (R Z5692 u100 100) u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 Z2377 126),(R (R Z6741 u68 68) u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3632,Z7749,Z3632,Z3632⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z5380,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1729,(R Z5801 u127 127),Z1729,Z1729⟩,⟨Z2632,(R Z6858 u68 68),Z2632,Z2632⟩,Z3839⟩,⟨⟨(R u20 Z978 20),Z5465,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1962,Z6040,Z1962,Z1962⟩,⟨(R u121 Z2955 121),(R Z7102 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4543 u120 120)⟩,⟨⟨(R u20 Z1200 20),Z5577,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2200,Z6410,Z2200,Z2200⟩,⟨Z3339,Z7490,Z3339,Z3339⟩,Z5002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5046 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1282,Z5619,Z1282,Z1282⟩,⟨Z2241,Z6516,Z2241,Z2241⟩,⟨Z3443,Z7581,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z454 12),(R Z5309 u127 127),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1496 u94 94),Z5734,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u103 Z2429 103),(R Z6794 u68 68),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3690,Z7829,Z3690,Z3690⟩⟩,⟨⟨Z811,(R Z5411 u127 127),Z811,Z811⟩,⟨(R Z1790 u39 39),(R Z5832 u120 120),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6892 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4095⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5496 u120 120),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z6134 u74 74),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u57 Z3033 57),(R Z7159 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4667⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5205 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1363,(R Z5650 u120 120),Z1363,Z1363⟩,⟨(R u12 Z2260 12),Z6628,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3527,Z7614,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z554 12),(R Z5337 u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5761,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6814 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3754⟩,⟨⟨(R u20 Z877 20),(R Z5428 u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1844 u52 52),(R (R Z5861 u120 120) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2818 126),Z6950,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4291⟩,⟨⟨Z1106,Z5517,Z1106,Z1106⟩,⟨(R u57 Z2095 57),Z6208,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7227,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4925 u100 100)⟩⟩,⟨⟨⟨Z267,Z5242,Z267,Z267⟩,⟨Z1390,(R Z5673 u100 100),Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6723 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3575,Z7714,Z3575,Z3575⟩⟩,⟨⟨Z623,(R Z5358 u100 100),Z623,Z623⟩,⟨(R u65 Z1695 65),(R Z5788 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6842 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z943,(R Z5448 u100 100),Z943,Z943⟩,⟨Z1925,(R Z5992 u68 68),Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R Z7049 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4471 u100 100)⟩,⟨⟨(R u7 Z1139 7),Z5555,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,Z6284,Z2164,Z2164⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7267,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,Z4956⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5279,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1424,(R (R Z5699 u100 100) u120 120),Z1424,Z1424⟩,⟨(R u126 Z2386 126),(R (R Z6745 u68 68) u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3644,Z7759,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5384,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1744,(R Z5806 u127 127),Z1744,Z1744⟩,⟨(R u116 Z2642 116),(R Z6864 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3859⟩,⟨⟨(R u20 Z987 20),(R Z5472 u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1969,Z6060,Z1969,Z1969⟩,⟨(R u121 Z2959 121),(R Z7118 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4559⟩,⟨⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),Z5582,(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2212,Z6428,Z2212,Z2212⟩,⟨Z3376,Z7508,Z3376,Z3376⟩,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5051 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5629 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2245,Z6544,Z2245,Z2245⟩,⟨Z3454,Z7588,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z500 12),(R Z5315 u100 100),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1554,(R Z5742 u127 127),Z1554,Z1554⟩,⟨Z2454,(R Z6799 u68 68),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R u65 Z843 65),(R Z5415 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5837 u127 127),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R Z2745 u61 61),(R Z6896 u74 74),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4219⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5503 u120 120),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2042,(R Z6152 u74 74),Z2042,Z2042⟩,⟨(R u121 Z3048 121),Z7178,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5209,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1369,(R Z5654 u100 100),Z1369,Z1369⟩,⟨Z2271,Z6652,Z2271,Z2271⟩,⟨Z3533,Z7648,Z3533,Z3533⟩⟩,⟨⟨(R u12 Z561 12),Z5343,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1637,(R Z5771 u120 120),Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z6825 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3776⟩,⟨⟨Z899,Z5434,Z899,Z899⟩,⟨Z1888,(R Z5869 u120 120),Z1888,Z1888⟩,⟨Z2827,Z6988,Z2827,Z2827⟩,(R Z4323 u100 100)⟩,⟨⟨Z1114,(R (R Z5529 u100 100) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6224,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),Z7241,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4934 u120 120)⟩⟩,⟨⟨⟨Z271,(R Z5248 u100 100),Z271,Z271⟩,⟨Z1394,(R Z5680 u100 100),Z1394,Z1394⟩,⟨Z2334,(R (R Z6731 u68 68) u74 74),Z2334,Z2334⟩,⟨Z3594,Z7733,Z3594,Z3594⟩⟩,⟨⟨Z635,(R Z5370 u120 120),Z635,Z635⟩,⟨(R u65 Z1704 65),Z5792,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),(R Z6847 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3821⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5453 u100 100) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6008 u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z7084 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4503 u100 100) u120 120)⟩,⟨⟨(R u7 Z1146 7),Z5561,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u74 74),Z6364,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7279,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,Z4975⟩⟩,⟨⟨⟨Z387,(R Z5284 u127 127),Z387,Z387⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5705 u100 100) u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),(R Z6752 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3653,Z7772,Z3653,Z3653⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5390,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1757,(R Z5814 u120 120),Z1757,Z1757⟩,⟨(R u116 Z2647 116),(R Z6869 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3868⟩,⟨⟨(R (R u20 Z996 20) u52 52),Z5476,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1974,Z6080,Z1974,Z1974⟩,⟨(R u121 Z2963 121),(R Z7130 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4579 u120 120)⟩,⟨⟨(R u57 Z1239 57),(R Z5586 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,Z6452,Z2222,Z2222⟩,⟨Z3384,Z7518,Z3384,Z3384⟩,Z5019⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5056 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1316,(R Z5640 u120 120),Z1316,Z1316⟩,⟨(R u12 Z2251 12),Z6568,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3501,Z7592,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5319,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1568,(R (R Z5751 u120 120) u127 127),Z1568,Z1568⟩,⟨Z2485,(R Z6805 u68 68),Z2485,Z2485⟩,Z3715⟩,⟨⟨(R u65 Z851 65),Z5420,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z5844 u120 120),Z1823,Z1823⟩,⟨Z2767,Z6903,Z2767,Z2767⟩,(R Z4243 u120 120)⟩,⟨⟨Z1082,(R Z5508 u127 127),Z1082,Z1082⟩,⟨(R Z2053 u39 39),(R Z6168 u74 74),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z3071,Z7205,Z3071,Z3071⟩,(R Z4711 u120 120)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z5219 u120 120),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1375,(R (R Z5662 u100 100) u127 127),Z1375,Z1375⟩,⟨(R (R Z2290 u76 76) u100 100),Z6680,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3563,Z7690,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z570 12),Z5348,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5778 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z6832 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨Z910,Z5438,Z910,Z910⟩,⟨(R Z1897 u39 39),(R Z5956 u68 68),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R Z2850 u39 39),(R Z7039 u74 74),(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z4355⟩,⟨⟨(R Z1123 u94 94),(R Z5539 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z6248,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3220 64),Z7249,(R u64 Z3220 64),(R u64 Z3220 64)⟩,Z4943⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5261,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5688 u100 100),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2344,(R (R Z6737 u68 68) u74 74),Z2344,Z2344⟩,⟨Z3611,Z7744,Z3611,Z3611⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5375,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1723,Z5797,Z1723,Z1723⟩,⟨Z2613,(R Z6852 u68 68),Z2613,Z2613⟩,Z3830⟩,⟨⟨(R u20 Z972 20),(R Z5461 u120 120),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1951,(R Z6028 u68 68),Z1951,Z1951⟩,⟨(R u121 Z2951 121),(R Z7096 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4523⟩,⟨⟨(R u20 Z1193 20),Z5568,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,⟨Z3325,Z7322,Z3325,Z3325⟩,(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5295 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,(R Z5714 u120 120),Z1458,Z1458⟩,⟨Z2404,(R Z6756 u68 68),Z2404,Z2404⟩,⟨Z3668,Z7793,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z722 7),Z5399,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u100 100),Z5818,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2694 116),(R Z6880 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4059⟩,⟨⟨Z1044,Z5481,Z1044,Z1044⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z6104 u74 74),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7141 u74 74),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4599⟩,⟨⟨(R u121 Z1268 121),(R (R Z5595 u100 100) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,Z6472,Z2226,Z2226⟩,⟨Z3390,Z7535,Z3390,Z3390⟩,Z5023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5035 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1277 121),Z5608,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,Z6500,Z2238,Z2238⟩,⟨Z3437,Z7567,Z3437,Z3437⟩⟩,⟨⟨(R Z436 u74 74),(R Z5304 u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1487,Z5721,Z1487,Z1487⟩,⟨(R Z2425 u39 39),(R Z6769 u68 68),(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3677,Z7823,Z3677,Z3677⟩⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),Z5406,(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,⟨Z1773,Z5828,Z1773,Z1773⟩,⟨Z2719,(R Z6889 u74 74),Z2719,Z2719⟩,Z4083⟩,⟨⟨Z1056,(R Z5491 u120 120),Z1056,Z1056⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z6124 u74 74),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u57 Z3029 57),(R Z7153 u74 74),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5198,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,(R Z5647 u120 120),Z1341,Z1341⟩,⟨Z2256,Z6600,Z2256,Z2256⟩,⟨Z3519,Z7605,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z548 12),(R Z5328 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1579,(R Z5758 u120 120),Z1579,Z1579⟩,⟨(R u80 Z2498 80),(R Z6811 u68 68),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3737⟩,⟨⟨Z864,Z5425,Z864,Z864⟩,⟨Z1833,(R (R Z5851 u120 120) u127 127),Z1833,Z1833⟩,⟨(R u126 Z2807 126),Z6911,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4275⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5514,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2083,Z6192,Z2083,Z2083⟩,⟨(R Z3120 u128 128),Z7220,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5234 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1386,(R (R Z5669 u100 100) u120 120),Z1386,Z1386⟩,⟨Z2295,(R Z6719 u68 68),Z2295,Z2295⟩,⟨Z3570,Z7705,Z3570,Z3570⟩⟩,⟨⟨Z615,(R Z5353 u100 100),Z615,Z615⟩,⟨(R u65 Z1689 65),(R Z5785 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6839 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R Z916 u84 84),(R Z5444 u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1914,(R Z5980 u68 68),Z1914,Z1914⟩,⟨(R u64 Z2887 64),(R Z7044 u74 74),(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4391⟩,⟨⟨(R u7 Z1132 7),(R Z5550 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6272,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7256,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,Z4950⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z5274 u120 120),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R (R Z5695 u100 100) u120 120),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u126 Z2380 126),(R (R Z6742 u68 68) u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3633,Z7750,Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5381 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1734,Z5802,Z1734,Z1734⟩,⟨(R Z2634 u52 52),(R Z6859 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3840⟩,⟨⟨(R u20 Z981 20),Z5467,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1963,Z6048,Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z7103 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4547⟩,⟨⟨(R u20 Z1201 20),(R Z5578 u120 120),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2206,Z6412,Z2206,Z2206⟩,⟨Z3372,Z7491,Z3372,Z3372⟩,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5047,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1288,(R Z5622 u120 120),Z1288,Z1288⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨Z3446,Z7582,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z456 12),(R Z5310 u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1497 u94 94),(R Z5735 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u103 Z2432 103),(R Z6795 u68 68),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3691,Z7833,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R Z5412 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u39 39),(R Z5834 u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6893 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4111 u120 120)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5498 u127 127),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u103 Z2024 103),(R Z6136 u74 74),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z3034 57),(R Z7163 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5206,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1364,(R (R Z5651 u120 120) u127 127),Z1364,Z1364⟩,⟨(R u12 Z2261 12),Z6632,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3528,Z7623,Z3528,Z3528⟩⟩,⟨⟨(R u12 Z555 12),(R Z5339 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5767 u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6817 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨(R u20 Z879 20),(R Z5431 u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1871,(R Z5862 u127 127),Z1871,Z1871⟩,⟨(R Z2821 u120 120),Z6955,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4303 u120 120)⟩,⟨⟨Z1108,(R Z5518 u120 120),Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z6212,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3197 126),Z7228,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4927⟩⟩,⟨⟨⟨Z268,Z5243,Z268,Z268⟩,⟨Z1391,(R (R Z5677 u100 100) u120 120),Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6725 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3579,Z7715,Z3579,Z3579⟩⟩,⟨⟨Z625,(R (R Z5360 u100 100) u120 120),Z625,Z625⟩,⟨(R u65 Z1700 65),Z5789,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2587 116),(R Z6843 u68 68),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3808⟩,⟨⟨Z958,(R Z5449 u100 100),Z958,Z958⟩,⟨Z1928,(R Z5996 u68 68),Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R Z7052 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4475 u100 100)⟩,⟨⟨(R u7 Z1141 7),(R Z5556 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2167,Z6292,Z2167,Z2167⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7268,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,Z4957⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5280,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1427,(R (R Z5701 u100 100) u127 127),Z1427,Z1427⟩,⟨(R u126 Z2388 126),(R (R Z6747 u68 68) u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3645,Z7760,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z680 80),Z5385,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1746,(R Z5808 u120 120),Z1746,Z1746⟩,⟨(R u116 Z2643 116),(R Z6865 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3861⟩,⟨⟨(R (R u20 Z992 20) u52 52),Z5473,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1971,Z6064,Z1971,Z1971⟩,⟨(R u121 Z2960 121),(R Z7123 u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4563⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R Z5583 u127 127),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2216,Z6432,Z2216,Z2216⟩,⟨Z3378,Z7512,Z3378,Z3378⟩,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5053 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1312 u58 58),(R Z5631 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u12 Z2246 12),Z6548,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3456,Z7589,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z503 12),Z5316,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1557,(R Z5744 u120 120),Z1557,Z1557⟩,⟨Z2459,(R Z6800 u68 68),Z2459,Z2459⟩,Z3710⟩,⟨⟨(R u65 Z845 65),(R (R Z5416 u120 120) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z5840 u120 120),Z1819,Z1819⟩,⟨Z2755,(R Z6897 u74 74),Z2755,Z2755⟩,Z4227⟩,⟨⟨Z1076,(R Z5505 u127 127),Z1076,Z1076⟩,⟨Z2044,(R Z6158 u74 74),Z2044,Z2044⟩,⟨(R u121 Z3058 121),Z7202,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5212,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1370,(R Z5658 u100 100),Z1370,Z1370⟩,⟨Z2274,Z6656,Z2274,Z2274⟩,⟨Z3534,Z7651,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z562 12),Z5345,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u80 Z1638 80),Z5772,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2542 121),(R Z6829 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3778⟩,⟨⟨Z907,Z5435,Z907,Z907⟩,⟨(R Z1893 u39 39),(R (R Z5870 u120 120) u127 127),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2830,Z6993,Z2830,Z2830⟩,Z4331⟩,⟨⟨Z1115,(R (R Z5531 u100 100) u127 127),Z1115,Z1115⟩,⟨(R u121 Z2121 121),Z6232,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3207 126),Z7244,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4937⟩⟩,⟨⟨⟨Z290,(R Z5249 u100 100),Z290,Z290⟩,⟨(R u20 Z1396 20),(R Z5683 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2336,(R (R Z6734 u68 68) u74 74),Z2336,Z2336⟩,⟨Z3595,Z7741,Z3595,Z3595⟩⟩,⟨⟨Z644,Z5371,Z644,Z644⟩,⟨Z1706,(R Z5793 u120 120),Z1706,Z1706⟩,⟨(R u116 Z2599 116),(R Z6848 u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3823⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5454,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z1946 u46 46),(R Z6012 u68 68),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2947 57),(R Z7085 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4507 u100 100)⟩,⟨⟨(R u7 Z1148 7),Z5562,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u74 74),Z6376,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3318,Z7280,Z3318,Z3318⟩,(R Z4976 u120 120)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5285,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5706 u100 100) u120 120) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2394 126),(R Z6753 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3661,Z7777,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),(R Z5394 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5815 u120 120) u127 127),Z1758,Z1758⟩,⟨(R u116 Z2648 116),(R Z6870 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3875⟩,⟨⟨Z1023,Z5477,Z1023,Z1023⟩,⟨Z1975,Z6084,Z1975,Z1975⟩,⟨(R u121 Z2964 121),(R Z7132 u74 74),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4587 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R Z5588 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,Z6456,Z2223,Z2223⟩,⟨Z3385,Z7522,Z3385,Z3385⟩,(R Z5020 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5193,Z35,Z35⟩,⟨(R Z1336 u94 94),(R Z5642 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u12 Z2252 12),Z6576,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3505,Z7593,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5320,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1569,(R Z5752 u127 127),Z1569,Z1569⟩,⟨(R u80 Z2487 80),(R Z6806 u68 68),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3719⟩,⟨⟨(R u65 Z853 65),Z5421,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z5846 u127 127),Z1825,Z1825⟩,⟨Z2770,Z6904,Z2770,Z2770⟩,Z4247⟩,⟨⟨Z1088,(R Z5509 u100 100),Z1088,Z1088⟩,⟨(R Z2054 u39 39),Z6172,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7212,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,Z4715⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5221 u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1376,(R Z5663 u100 100),Z1376,Z1376⟩,⟨(R Z2291 u76 76),Z6688,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3564,Z7691,Z3564,Z3564⟩⟩,⟨⟨(R (R u12 Z572 12) u16 16),(R Z5349 u120 120),(R (R u12 Z572 12) u16 16),(R (R u12 Z572 12) u16 16)⟩,⟨Z1659,Z5779,Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z6833 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3784⟩,⟨⟨(R Z911 u84 84),Z5439,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u103 Z1899 103),(R (R Z5960 u68 68) u74 74),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R Z2851 u39 39),(R Z7040 u74 74),(R Z2851 u39 39),(R Z2851 u39 39)⟩,(R Z4359 u120 120)⟩,⟨⟨(R Z1124 u94 94),(R Z5541 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z6252,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3221 64),Z7250,(R u64 Z3221 64),(R u64 Z3221 64)⟩,Z4944⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5265 u120 120),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u12 Z1404 12),(R Z5689 u100 100),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2345,(R (R Z6738 u68 68) u74 74),Z2345,Z2345⟩,⟨Z3612,Z7745,Z3612,Z3612⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5376,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1724,Z5798,Z1724,Z1724⟩,⟨Z2625,(R Z6855 u68 68),Z2625,Z2625⟩,Z3833⟩,⟨⟨(R u20 Z973 20),Z5462,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1954,(R Z6030 u74 74),Z1954,Z1954⟩,⟨(R u121 Z2952 121),(R Z7097 u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4527⟩,⟨⟨(R u20 Z1194 20),(R Z5569 u120 120),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2194,Z6400,Z2194,Z2194⟩,⟨Z3326,Z7354,Z3326,Z3326⟩,(R (R Z4999 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5297 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,(R Z5716 u127 127),Z1459,Z1459⟩,⟨Z2407,(R Z6757 u68 68),Z2407,Z2407⟩,⟨Z3670,Z7798,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z723 7),(R Z5400 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),Z5819,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z6884 u74 74),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z4063⟩,⟨⟨Z1046,Z5484,Z1046,Z1046⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z6108 u74 74),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7144 u74 74),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4619 u127 127)⟩,⟨⟨(R u121 Z1270 121),(R (R Z5597 u100 100) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z6476,Z2230,Z2230⟩,⟨Z3425,Z7538,Z3425,Z3425⟩,Z5024⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27873 ok27873)
