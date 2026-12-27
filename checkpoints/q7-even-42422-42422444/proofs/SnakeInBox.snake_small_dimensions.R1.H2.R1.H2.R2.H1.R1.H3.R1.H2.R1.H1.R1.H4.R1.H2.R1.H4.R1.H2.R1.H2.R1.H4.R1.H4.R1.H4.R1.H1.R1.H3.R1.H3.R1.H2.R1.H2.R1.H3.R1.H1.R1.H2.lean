import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s23709 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8412724198492798189612) (lf 286725) (lf 286725)) (node (lf 167133284016168) (lf 1130522263792844822) (lf 167133284016168) (lf 167133284016168)) (node (lf 15101272279) (lf 1071941381091754010) (lf 15101272279) (lf 15101272279)) (lf 3195205)) (node (node (lf 7526974222789667537028) (lf 123157516910646) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639157) (lf 1103492970520854566) (lf 12416639157) (lf 12416639157)) (node (lf 195719848296484) (lf 8781505954281794551846) (lf 195719848296484) (lf 195719848296484)) (lf 3416479)) (node (node (lf 118759605043336) (lf 1008923970718351446) (lf 118759605043336) (lf 118759605043336)) (node (lf 14295867589) (lf 1103512765085892696) (lf 14295867589) (lf 14295867589)) (lf 1974385) (lf 125353654517850)) (node (node (lf 1026919682161262724) (lf 1103478674856214536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040714443) (lf 828739301008556044) (lf 16040714443) (lf 16040714443)) (lf 991329) (lf 1116987273641295912))) (node (node (node (lf 1335443) (lf 8412535051706494795828) (lf 1335443) (lf 1335443)) (node (lf 12550856883) (lf 134700509823002) (lf 12550856883) (lf 12550856883)) (node (lf 15101305037) (lf 7969822186842263846938) (lf 15101305037) (lf 15101305037)) (lf 3342673)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (node (lf 1126003273486450842) (lf 138003608223786) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16040911015) (lf 100064886702120)) (node (node (lf 86322065875085) (lf 1026943867054456922) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430036163) (lf 6789194527430081380360) (lf 14430036163) (lf 14430036163)) (lf 2007219) (lf 1080992562758418538)) (node (node (lf 8486322024707295297670) (lf 1130484879725854732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134467) (lf 828743699054985236) (lf 14430134467) (lf 14430134467)) (lf 3326217) (lf 1116992771199516712))) (node (node (node (lf 13221568645) (lf 116560312827956) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759972) (lf 138001997414432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338137) (lf 111056043720736) (lf 6510338137) (lf 6510338137)) (lf 3375461)) (node (node (lf 117110136283283) (lf 13690945612) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292335) (lf 1103490772705525816) (lf 12819292335) (lf 12819292335)) (lf 1630363545429098570) (lf 819754097556504628)) (node (node (lf 516123) (lf 8855473106447699329120) (lf 516123) (lf 516123)) (node (lf 118760544960648) (lf 8191020978444014092300) (lf 118760544960648) (lf 118760544960648)) (lf 2023543) (lf 98966515908636)) (node (node (lf 1342130966965346338) (lf 137998641659924) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 9003002018649834291348) (lf 8781343815899115896854) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3309863) (lf 131948912263208))) (node (node (node (lf 1187977) (lf 128654940913716) (lf 1187977) (lf 1187977)) (node (lf 105015777091751) (lf 1103490771363348516) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 999889283538616356) (lf 7181492323) (lf 7181492323)) (lf 3342703)) (node (node (lf 963870385950048390) (lf 117661971955796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161584323) (lf 1103503967650562116) (lf 14161584323) (lf 14161584323)) (lf 1957999) (lf 1053944576715079738)) (node (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 747674506507845644) (lf 42336231399437) (lf 42336231399437)) (lf 1693419988264353848) (lf 1035913683048022044)) (node (node (lf 1062952877965025444) (lf 1103472078725873686) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 135804653068439) (lf 7453376400973216923670) (lf 135804653068439) (lf 135804653068439)) (lf 3391797) (lf 9150395803058917769260)))) (node (node (node (node (lf 1161964990027153412) (lf 8634103141776224976940) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16174686381) (lf 134700509429786) (lf 16174686381) (lf 16174686381)) (node (lf 15101272277) (lf 7231862351899992031258) (lf 15101272277) (lf 15101272277)) (lf 3211591)) (node (node (lf 1187979) (lf 126456051843126) (lf 1187979) (lf 1187979)) (node (lf 1515701) (lf 1103500667102363686) (lf 1515701) (lf 1515701)) (node (lf 1892455) (lf 909828284765110314) (lf 1892455) (lf 1892455)) (lf 774704907143184412)) (node (node (lf 6107389979) (lf 8634085150467459645526) (lf 6107389979) (lf 6107389979)) (node (lf 15369543813) (lf 6124985639985762959368) (lf 15369543813) (lf 15369543813)) (lf 132507124990128) (lf 1106010)) (node (node (lf 56628540153895) (lf 1103486371437723656) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071978770998051014) (lf 8781478918390379118604) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3187075) (lf 963869282075574312))) (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (node (lf 12550824083) (lf 1130534358689366042) (lf 12550824083) (lf 12550824083)) (node (lf 14832738461) (lf 7453376403172240179226) (lf 14832738461) (lf 14832738461)) (lf 3490133)) (node (node (lf 10403094675) (lf 9150611983537613340730) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 1103490772168654896) (lf 12685107373) (lf 12685107373)) (lf 9076870067985174806694) (lf 125353654517800)) (node (node (lf 103914386137229) (lf 1117018059967332442) (lf 103914386137229) (lf 103914386137229)) (node (lf 15503909063) (lf 666609712812425228) (lf 15503909063) (lf 15503909063)) (lf 2023603) (lf 1117024658312331376)) (node (node (lf 31339370061863) (lf 137998104789004) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734814781461) (lf 6493992585651732906004) (lf 46734814781461) (lf 46734814781461)) (lf 3326221) (lf 1008918473160097832))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 134704670638112) (lf 1499191) (lf 1499191)) (node (lf 6510288977) (lf 6789149506826970382372) (lf 6510288977) (lf 6510288977)) (lf 3506533)) (node (node (lf 12147925125) (lf 123158993305676) (lf 12147925125) (lf 12147925125)) (node (lf 12685090993) (lf 1103512762938409016) (lf 12685090993) (lf 12685090993)) (lf 1126029664987136202) (lf 1026919680415924276)) (node (node (lf 778303) (lf 128657893703776) (lf 778303) (lf 778303)) (node (lf 1486246157188948034) (lf 7305586270103599759372) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 7986798679) (lf 8855274910680699322396)) (node (node (lf 24741897609229) (lf 1130494775867523092) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 999881586956828694) (lf 48934106488855) (lf 48934106488855)) (lf 3162411) (lf 15033172008))) (node (node (node (lf 1155085) (lf 9150422830154240180278) (lf 1155085) (lf 1155085)) (node (lf 105015642841239) (lf 1103512761596231716) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789603) (lf 6789194543922755797030) (lf 15369789603) (lf 15369789603)) (lf 3424627)) (node (node (lf 12416376969) (lf 8486511196778003169364) (lf 12416376969) (lf 12416376969)) (node (lf 15235375299) (lf 138001997496390) (lf 15235375299) (lf 15235375299)) (lf 201218077835366) (lf 112159514902604)) (node (node (lf 55528894308389) (lf 136355548954736) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713566560397) (lf 882782497342226444) (lf 112713566560397) (lf 112713566560397)) (lf 2056379) (lf 8855446047466539712540)) (node (node (lf 8707709976289488437388) (lf 1103478675795738646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076770979996205891734) (lf 972859988790345750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522869) (lf 100067101294636)))) (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 137999044395034) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 8191102050933888303130) (lf 16711885013) (lf 16711885013)) (lf 3342663)) (node (node (lf 1695883) (lf 8486421110491804434490) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 1103512761730449446) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012121219142) (lf 8781478938181588418608) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 954848892238331932)) (node (node (lf 102264984453258) (lf 9150611998930776129622) (lf 102264984453258) (lf 102264984453258)) (node (lf 125908377182341) (lf 6125057697579801018376) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 15033491552)) (node (node (lf 1324114369164148775) (lf 1103492968507588616) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1728595) (lf 6125012668180596998164) (lf 1728595) (lf 1728595)) (lf 3326211) (lf 1080962874132037672))) (node (node (node (lf 4630585349) (lf 8486421107193269551156) (lf 4630585349) (lf 4630585349)) (node (lf 1387139475112869908) (lf 16844668960) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6510338135) (lf 747687700647411744) (lf 6510338135) (lf 6510338135)) (lf 3359067)) (node (node (lf 12013756563) (lf 126456320278586) (lf 12013756563) (lf 12013756563)) (node (lf 1548445) (lf 134701986218032) (lf 1548445) (lf 1548445)) (lf 2040039) (lf 136348770959400)) (node (node (lf 990895282651873420) (lf 15435874394) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13356277897) (lf 6493920523659648335884) (lf 13356277897) (lf 13356277897)) (lf 1859795) (lf 16644137080)) (node (node (lf 26940786647049) (lf 1103483073171226636) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531270608053633044) (lf 6789149498030877360148) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391) (lf 1008922871206674472))) (node (node (node (lf 1237127) (lf 8486511179185817124916) (lf 1237127) (lf 1237127)) (node (lf 34638307680295) (lf 1103473179177041956) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709958095064) (lf 828752495148089380) (lf 123709958095064) (lf 123709958095064)) (lf 3539303)) (node (node (lf 117110136283269) (lf 128656551526476) (lf 117110136283269) (lf 117110136283269)) (node (lf 12752191664) (lf 1130514569895690302) (lf 12752191664) (lf 12752191664)) (lf 15906726093) (lf 954863185889493046)) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 6051225687487578062860) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130775) (lf 112160655638556)) (node (node (lf 1351106279510409228) (lf 1103490770289606676) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610110881991) (lf 7010510428015306260502) (lf 122610110881991) (lf 122610110881991)) (lf 3440941) (lf 1117021358502264872))) (node (node (node (lf 1207006484530044932) (lf 116560447045686) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9076653868811560468630) (lf 1130500274633703462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442819) (lf 7453313359374526644262) (lf 15772442819) (lf 15772442819)) (lf 3252619)) (node (node (lf 14563844233) (lf 9150611997831264501844) (lf 14563844233) (lf 14563844233)) (node (lf 46734412128261) (lf 1103512763877933126) (lf 46734412128261) (lf 46734412128261)) (lf 131407411994831) (lf 963886877818667092)) (node (node (lf 125906229436579) (lf 1130485978969063432) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062970472097464516) (lf 738667307521572876) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007277) (lf 125354795368476)) (node (node (lf 12819226791) (lf 1130507970141470742) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 738675003700281370) (lf 66526426882133) (lf 66526426882133)) (lf 3522871) (lf 8412670155297269645356)))) (node (node (node (node (lf 1597575) (lf 7527091336166825705524) (lf 1597575) (lf 1597575)) (node (lf 12282405043) (lf 1103489671180615706) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275530) (lf 891797393312661530) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178833)) (node (node (lf 9731940489) (lf 9150539925943575281722) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 138001460477994) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007367) (lf 7969903274725300846660) (lf 15504007367) (lf 15504007367)) (lf 1080949681804935196)) (node (node (lf 15944730714125) (lf 128657222615126) (lf 15944730714125) (lf 15944730714125)) (node (lf 179227241013314) (lf 6494001586253917896712) (lf 179227241013314) (lf 179227241013314)) (lf 2023669) (lf 15301959780)) (node (node (lf 819750800901554310) (lf 1103503963624030216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107619411) (lf 7969687075554907602964) (lf 6107619411) (lf 6107619411)) (lf 3211529) (lf 954863182198259752))) (node (node (node (lf 4630814725) (lf 7896161325630509187124) (lf 4630814725) (lf 4630814725)) (node (lf 101716973740197) (lf 138001057775648) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034212558) (lf 91262283989024) (lf 15034212558) (lf 15034212558)) (lf 3490139)) (node (node (lf 10182836931262867980292) (lf 8265096220299510841420) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 1130525564072607792) (lf 1564735) (lf 1564735)) (lf 136355549855972) (lf 94567328858156)) (node (node (lf 270359) (lf 16643981402) (lf 270359) (lf 270359)) (node (lf 1777861) (lf 7305577262904345001996) (lf 1777861) (lf 1777861)) (lf 2040053) (lf 10469310492)) (node (node (lf 10920724719606218145800) (lf 1130485979774369812) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9003002018649834406084) (lf 6125012669280108625942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277089) (lf 1008923970718318632))) (node (node (node (lf 145138219294724) (lf 9150611980239078457396) (lf 145138219294724) (lf 145138219294724)) (node (lf 93696104730989123407855654) (lf 1103483074781839396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101296856) (lf 7231952429390097743908) (lf 15101296856) (lf 15101296856)) (lf 3162479)) (node (node (lf 12282159251) (lf 8265105231896812109908) (lf 12282159251) (lf 12282159251)) (node (lf 5033730115) (lf 1103490773510832196) (lf 5033730115) (lf 5033730115)) (lf 16175177901) (lf 1080963975456096310)) (node (node (lf 15235063971) (lf 131956697071716) (lf 15235063971) (lf 15235063971)) (node (lf 1053955576127045770) (lf 6789095450437302304780) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577650871) (lf 9150539909450900865052)) (node (node (lf 103915728511117) (lf 1103503964429336596) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609976631495) (lf 7305793441184017317910) (lf 122609976631495) (lf 122609976631495)) (lf 3244337) (lf 6715425585324827770924))) (node (node (node (lf 95118293049477) (lf 9150548930943806783542) (lf 95118293049477) (lf 95118293049477)) (node (lf 66524279136297) (lf 1103489671985922086) (lf 66524279136297) (lf 66524279136297)) (node (lf 195719848542276) (lf 8781478932684030279718) (lf 195719848542276) (lf 195719848542276)) (lf 3473785)) (node (node (lf 118757323341960) (lf 128657088397396) (lf 118757323341960) (lf 118757323341960)) (node (lf 14295802051) (lf 1130522267282505802) (lf 14295802051) (lf 14295802051)) (lf 8855513644349823500462) (lf 1008923973604081750)) (node (node (lf 125906229436549) (lf 1103472077786349576) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854107422429315212) (lf 7969732107153134878732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941693) (lf 136349911810076)) (node (node (lf 62125695672361) (lf 1130514567211335702) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509781) (lf 828746997589868570) (lf 123709622509781) (lf 123709622509781)) (lf 3506491) (lf 9150548925446248644652))))) (node (node (node (node (node (lf 548869) (lf 8855446056262632734764) (lf 548869) (lf 548869)) (node (lf 11879702701) (lf 1103503964563554326) (lf 11879702701) (lf 11879702701)) (node (lf 15101272279) (lf 738675004102967322) (lf 15101272279) (lf 15101272279)) (lf 3227973)) (node (node (lf 7527046280383705464964) (lf 8486529194683838267446) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515703) (lf 1130514568285077542) (lf 1515703) (lf 1515703)) (node (lf 15906676901) (lf 8781559997477323096102) (lf 15906676901) (lf 15906676901)) (lf 3383707)) (node (node (lf 1269787) (lf 1117010363385856086) (lf 1269787) (lf 1269787)) (node (lf 15369609413) (lf 5460866824533992112136) (lf 15369609413) (lf 15369609413)) (lf 62129856716849) (lf 128652189450330)) (node (node (lf 8412526040113556504708) (lf 1130500272620437512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972615) (lf 909804095509184524) (lf 14966972615) (lf 14966972615)) (lf 925793) (lf 11543085096))) (node (node (node (lf 1597587) (lf 8633895980591412068404) (lf 1597587) (lf 1597587)) (node (lf 12282388643) (lf 137999044706330) (lf 12282388643) (lf 12282388643)) (node (lf 15101304989) (lf 8191183115727181119514) (lf 15101304989) (lf 15101304989)) (lf 3375445)) (node (node (lf 1543675923) (lf 12482986042) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078618) (lf 1130504673351368752) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16577781927) (lf 112159514787880)) (node (node (lf 121506572230805) (lf 1080987063388209242) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503777987) (lf 7453313342881852227592) (lf 15503777987) (lf 15503777987)) (lf 2056439) (lf 1117021359777448042)) (node (node (lf 26940786663461) (lf 1103466580496564236) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430134419) (lf 855765297221861396) (lf 14430134419) (lf 14430134419)) (lf 3178765) (lf 12214255656))) (node (node (node (lf 10000375941) (lf 8265105214304626065460) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 138002265882656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690018337) (lf 122052099571744) (lf 53332690018337) (lf 53332690018337)) (lf 3391845)) (node (node (lf 10537312389) (lf 8634085144969901506636) (lf 10537312389) (lf 10537312389)) (node (lf 105015844192430) (lf 1130514569493037112) (lf 105015844192430) (lf 105015844192430)) (lf 9224444023324234498250) (lf 918833289358835764)) (node (node (lf 778267) (lf 9150621011627589025888) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 8781316788803793485836) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 8855256896282189807644)) (node (node (lf 1417261) (lf 1103472078591655956) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 891795194289324054) (lf 1761367) (lf 1761367)) (lf 3326247) (lf 737320))) (node (node (node (lf 1155211) (lf 131953475846196) (lf 1155211) (lf 1155211)) (node (lf 105015777091735) (lf 134701180911652) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504023779) (lf 8191327236412815376420) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 10134659209) (lf 1117009263874228308) (lf 10134659209) (lf 10134659209)) (node (lf 15235326147) (lf 1103512763743715396) (lf 15235326147) (lf 15235326147)) (lf 62129856929895) (lf 1080966174479351866)) (node (node (lf 55528894275619) (lf 136354877866086) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388872717) (lf 76968632778764) (lf 44535388872717) (lf 44535388872717)) (lf 16712130777) (lf 10469720092)) (node (node (lf 1062946280693858444) (lf 1130493676490096662) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571270) (lf 7969885235038023893014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424565) (lf 98967589650476)))) (node (node (node (node (lf 1106053) (lf 8855464070661142249516) (lf 1106053) (lf 1106053)) (node (lf 16174686353) (lf 137999044313114) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930389) (lf 747682203357724698) (lf 136904298930389) (lf 136904298930389)) (lf 3227975)) (node (node (lf 1433745) (lf 128655075131446) (lf 1433745) (lf 1433745)) (node (lf 16711622837) (lf 1130522264866586662) (lf 16711622837) (lf 16711622837)) (node (lf 56631493189671) (lf 101160438923306) (lf 56631493189671) (lf 56631493189671)) (lf 810733704162213916)) (node (node (lf 85772310036618) (lf 8855446079352376918102) (lf 85772310036618) (lf 85772310036618)) (node (lf 125908377247941) (lf 6493920521460625080328) (lf 125908377247941) (lf 125908377247941)) (lf 974947) (lf 1138778)) (node (node (lf 1324087979945549858) (lf 1130507969201946632) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 184724396580940) (lf 7969903243938975268876) (lf 184724396580940) (lf 184724396580940)) (lf 3195139) (lf 1008905279020367912))) (node (node (node (lf 872488965) (lf 8855274923874838855732) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 134701180551200) (lf 1482805) (lf 1482805)) (node (lf 1008927826794610844) (lf 891797393983979546) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3539285)) (node (node (lf 12013707411) (lf 125356808634426) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 1130512369932877872) (lf 12685107357) (lf 12685107357)) (lf 16175128805) (lf 126453166161960)) (node (node (lf 846763051944411276) (lf 15301640282) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127008023044291) (lf 6051198665889813790732) (lf 127008023044291) (lf 127008023044291)) (lf 2056419) (lf 16107233392)) (node (node (lf 26940786663433) (lf 1103472078054785036) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972254741) (lf 6789140490831622602772) (lf 48933972254741) (lf 48933972254741)) (lf 3178773) (lf 1117004865827602472))) (node (node (node (lf 13221666949) (lf 1116991671688183860) (lf 13221666949) (lf 13221666949)) (node (lf 34638441930791) (lf 134705073340448) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287299617) (lf 7010510435711887654948) (lf 53332287299617) (lf 53332287299617)) (lf 3539301)) (node (node (lf 14295408773) (lf 9150611993433217990732) (lf 14295408773) (lf 14295408773)) (node (lf 104466222612656) (lf 1103489673596534846) (lf 104466222612656) (lf 104466222612656)) (lf 1126030764498763978) (lf 1116991672963498036)) (node (node (lf 158336117121052) (lf 9150666047623862812768) (lf 158336117121052) (lf 158336117121052)) (node (lf 113813212455107) (lf 7453160222693544607756) (lf 113813212455107) (lf 113813212455107)) (lf 7986798647) (lf 102265050841116)) (node (node (lf 26941055082509) (lf 1103478675661520916) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 1071939182068498454) (lf 52232641372183) (lf 52232641372183)) (lf 3195179) (lf 1117018059967332392))) (node (node (node (lf 42334217805837) (lf 112162400469046) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642742935) (lf 134701314818086) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772475619) (lf 7010591501604692099110) (lf 15772475619) (lf 15772475619)) (lf 3473779)) (node (node (lf 14563860617) (lf 8855446078252865290324) (lf 14563860617) (lf 14563860617)) (node (lf 8338874188302428700867) (lf 1103500669249847366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507192090855) (lf 1053954472319729740)) (node (node (lf 55528894341157) (lf 1130480481410842632) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849485) (lf 909804095509102604) (lf 121509793849485) (lf 121509793849485)) (lf 2056429) (lf 9150593952646429409308)) (node (node (lf 11879702695) (lf 1130500273559961622) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061472918) (lf 999881586957221910) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359031) (lf 9150422824656682041388)))) (node (node (node (node (lf 1597573) (lf 128654404042796) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 1130500273828397082) (lf 3959857203) (lf 3959857203)) (node (lf 1843417) (lf 792718200034115610) (lf 1843417) (lf 1843417)) (lf 3195211)) (node (node (lf 1433735) (lf 9150503897146556252218) (lf 1433735) (lf 1433735)) (node (lf 1414164371814629418) (lf 134701985955882) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208400242012121219110) (lf 7969849224932702535736) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85771235835932)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 6493992579054663139336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811059) (lf 15033524320)) (node (node (lf 1324114369164140578) (lf 1130514566271811592) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5839167571) (lf 693635709294297108) (lf 5839167571) (lf 5839167571)) (lf 3547567) (lf 1116991671687872552))) (node (node (node (lf 1409392645) (lf 8855355988668131672116) (lf 1409392645) (lf 1409392645)) (node (lf 11363446580124630417428) (lf 134701985955872) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 123710025162959) (lf 90162772344864) (lf 123710025162959) (lf 123710025162959)) (lf 3391835)) (node (node (lf 14161240211) (lf 128655343566906) (lf 14161240211) (lf 14161240211)) (node (lf 12685058221) (lf 138000521101360) (lf 12685058221) (lf 12685058221)) (lf 1974501) (lf 1138728)) (node (node (lf 8117414155484147122316) (lf 1080992560946430042) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1777863) (lf 6789068428839538032652) (lf 1777863) (lf 1777863)) (lf 1859763) (lf 819740897712603164)) (node (node (lf 31338833158153) (lf 1130507969470382092) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311307530389) (lf 909808493958610964) (lf 119311307530389) (lf 119311307530389)) (lf 3440925) (lf 1026937269984591912))) (node (node (node (lf 1368199) (lf 9150593965840568942644) (lf 1368199) (lf 1368199)) (node (lf 34638307581975) (lf 1130494776941264932) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709958095064) (lf 855774093314965540) (lf 123709958095064) (lf 123709958095064)) (lf 3391851)) (node (node (lf 7822230220957683957892) (lf 9150666036628746534988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12617973936) (lf 138001460625470) (lf 12617973936) (lf 12617973936)) (lf 15906726061) (lf 100064886997046)) (node (node (lf 2886000675) (lf 9150639028225121796196) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 6125012663782550487052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712130743) (lf 7896161312436369653788)) (node (node (lf 103915728511141) (lf 1130514567077117972) (lf 103915728511141) (lf 103915728511141)) (node (lf 122610110881943) (lf 7969741119849947774998) (lf 122610110881943) (lf 122610110881943)) (lf 3457325) (lf 15704342568))) (node (node (node (lf 95118293082253) (lf 8265105215404137693238) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515577) (lf 1103483074916057126) (lf 1515577) (lf 1515577)) (node (lf 15772442787) (lf 828753596270444582) (lf 15772442787) (lf 15772442787)) (lf 3375481)) (node (node (lf 14564139157) (lf 125358553464916) (lf 14564139157) (lf 14564139157)) (node (lf 11953868503918561476612) (lf 134703731048522) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 131407411994799) (lf 116557561413716)) (node (node (lf 99517413499013) (lf 1130488177992351752) (lf 99517413499013) (lf 99517413499013)) (node (lf 990904631520952460) (lf 6493992581253686394892) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007261) (lf 126454307012636)) (node (node (lf 16040452263) (lf 1103489670912180246) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 747682203089240090) (lf 66526963769431) (lf 66526963769431)) (lf 3326265) (lf 9150539918246993887276)))) (node (node (node (node (lf 1204363) (lf 7822239241346715402292) (lf 1204363) (lf 1204363)) (node (lf 12550840499) (lf 1130511268944838682) (lf 12550840499) (lf 12550840499)) (node (lf 1558297154224275482) (lf 909811792090578970) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211601)) (node (node (lf 11879456909) (lf 116560715481146) (lf 11879456909) (lf 11879456909)) (node (lf 1126004373065261234) (lf 138001997414442) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15504007335) (lf 1116978478823964700)) (node (node (lf 18143888187405) (lf 9150666042126304673878) (lf 18143888187405) (lf 18143888187405)) (node (lf 179227241136199) (lf 6789149491433807593480) (lf 179227241136199) (lf 179227241136199)) (lf 2056437) (lf 1080990363735162982)) (node (node (lf 1035923583015338118) (lf 1103512759717183496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430150867) (lf 738671705165398036) (lf 14430150867) (lf 14430150867)) (lf 3227913) (lf 963870381587218472))) (node (node (node (lf 9463472261) (lf 8265096207105371308084) (lf 9463472261) (lf 9463472261)) (node (lf 99517816152213) (lf 138001460477984) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967029966) (lf 828753594659684384) (lf 14967029966) (lf 14967029966)) (lf 3539291)) (node (node (lf 10182981046450943836164) (lf 116561923440716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228341815) (lf 1103512762401538096) (lf 4228341815) (lf 4228341815)) (lf 1925227) (lf 1008900883859898412)) (node (node (lf 516129) (lf 8855464099248444571744) (lf 516129) (lf 516129)) (node (lf 14564237449) (lf 7453151215494289850380) (lf 14564237449) (lf 14564237449)) (lf 2007269) (lf 94568469331996)) (node (node (lf 10920724719606218129416) (lf 1103466581033435156) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 9003002018649834406036) (lf 693636808805924886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326241) (lf 1026938369496236072))) (node (node (node (lf 17716813828) (lf 125356405981236) (lf 17716813828) (lf 17716813828)) (node (lf 93696104730989123407855638) (lf 1130504672546062372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1859683) (lf 828752496758816804) (lf 1859683) (lf 1859683)) (lf 3244399)) (node (node (lf 14429642899) (lf 8412679184486756958292) (lf 14429642899) (lf 14429642899)) (node (lf 5033746499) (lf 1130514570298343492) (lf 5033746499) (lf 5033746499)) (lf 15906676941) (lf 1116992772475125814)) (node (node (lf 12013854883) (lf 136354743648356) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 7010456379322219577356) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 116558702215196)) (node (node (lf 103915460010125) (lf 1130488178931875862) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609976631447) (lf 7453367393773962166294) (lf 122609976631447) (lf 122609976631447)) (lf 3309873) (lf 7896017206044386557996))) (node (node (node (lf 112710479093893) (lf 12214550582) (lf 112710479093893) (lf 112710479093893)) (node (lf 66524279119913) (lf 1130511269750145062) (lf 66524279119913) (lf 66524279119913)) (node (lf 195719848542244) (lf 7305766428382346068006) (lf 195719848542244) (lf 195719848542244)) (lf 3539321)) (node (node (lf 118759605059732) (lf 9150666041026793046100) (lf 118759605059732) (lf 118759605059732)) (node (lf 15369543875) (lf 134704670638160) (lf 15369543875) (lf 15369543875)) (lf 1080995317913600174) (lf 1053959969877868630)) (node (node (lf 810742502000967812) (lf 1130493675550572552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062970472097415308) (lf 6789149493632830849036) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1810621) (lf 954857684640038952)) (node (node (lf 167129056116776) (lf 134700241387542) (lf 167129056116776) (lf 167129056116776)) (node (lf 14564384981) (lf 855768595756744730) (lf 14564384981) (lf 14564384981)) (lf 3350935) (lf 117659287601196))))) (node (node (node (node (node (lf 548883) (lf 9150593961442522431532) (lf 548883) (lf 548883)) (node (lf 16174686383) (lf 1130525562327777302) (lf 16174686383) (lf 16174686383)) (node (lf 1777879) (lf 6493992588950267789338) (lf 1777879) (lf 1777879)) (lf 3342661)) (node (node (lf 7527046286980976582794) (lf 125356540198966) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622839) (lf 134701315129382) (lf 16711622839) (lf 16711622839)) (node (lf 15369543845) (lf 828759092217905194) (lf 15369543845) (lf 15369543845)) (lf 3342721)) (node (node (lf 3959660571) (lf 14362034262) (lf 3959660571) (lf 3959660571)) (node (lf 15369674949) (lf 630578717441228808) (lf 15369674949) (lf 15369674949)) (lf 16175194289) (lf 131950724382810)) (node (node (lf 1026919682631049348) (lf 1103483072902791176) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16040714439) (lf 7453313345080875483148) (lf 16040714439) (lf 16040714439)) (lf 211114286514272) (lf 918833285130780712))) (node (node (node (lf 1597603) (lf 8855256909476329340980) (lf 1597603) (lf 1597603)) (node (lf 12282388627) (lf 1130522264061280282) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 7305793443383040573466) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 1812111379) (lf 9150593969139103825978) (lf 1812111379) (lf 1812111379)) (node (lf 1548475) (lf 1130507971886301232) (lf 1548475) (lf 1548475)) (lf 15503777959) (lf 9328869416)) (node (node (lf 103914386186381) (lf 1117015860944044122) (lf 103914386186381) (lf 103914386186381)) (node (lf 14430101703) (lf 5534689831825006821388) (lf 14430101703) (lf 14430101703)) (lf 2023651) (lf 15704580202)) (node (node (lf 31338833174565) (lf 1130488178260787212) (lf 31338833174565) (lf 31338833174565)) (node (lf 963886882651390098) (lf 972858889278324756) (lf 963886882651390098) (lf 963886882651390098)) (lf 3195149) (lf 1116994970222805032))) (node (node (node (lf 11074117765) (lf 8412679166894570913844) (lf 11074117765) (lf 11074117765)) (node (lf 9002857884217955877012) (lf 16442327072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338129) (lf 747687700915863588) (lf 6510338129) (lf 6510338129)) (lf 3424613)) (node (node (lf 12147990677) (lf 8855446073854818779212) (lf 12147990677) (lf 12147990677)) (node (lf 12819341497) (lf 134702523088952) (lf 12819341497) (lf 12819341497)) (lf 1126030764565946594) (lf 98965375369268)) (node (node (lf 516119) (lf 126458870415456) (lf 516119) (lf 516119)) (node (lf 58829979623499) (lf 5682272791614206427148) (lf 58829979623499) (lf 58829979623499)) (lf 8121147479) (lf 9150404801462079504412)) (node (node (lf 26941055131685) (lf 1130493676355878932) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 82468741054486) (lf 52232775721031) (lf 52232775721031)) (lf 3408169) (lf 1026943867054456872))) (node (node (node (lf 1269899) (lf 136351522422836) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 1103500666968145956) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772459235) (lf 828753594659717158) (lf 15772459235) (lf 15772459235)) (lf 3359091)) (node (node (lf 12416376981) (lf 14227816532) (lf 12416376981) (lf 12416376981)) (node (lf 13624729795) (lf 1130514570432561222) (lf 13624729795) (lf 13624729795)) (lf 1648379043718709350) (lf 1116994971498381370)) (node (node (lf 29140078370853) (lf 131957099724906) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495237412451287052) (lf 828739301008474124) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1121531563521802424) (lf 8412724189696705167388)) (node (node (lf 1062952877965025420) (lf 1130494776001740822) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8191327264458147414166) (lf 909809593470238742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473717) (lf 8412535047308448284716)))) (node (node (node (node (lf 1138821) (lf 9150611975841031946284) (lf 1138821) (lf 1138821)) (node (lf 1080961229026328720) (lf 1130493676758532122) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272277) (lf 6789149501329412243482) (lf 15101272277) (lf 15101272277)) (lf 3260743)) (node (node (lf 1695889) (lf 131953610063926) (lf 1695889) (lf 1695889)) (node (lf 16711622837) (lf 1103503965637296166) (lf 16711622837) (lf 16711622837)) (node (lf 61029808136231) (lf 972878680487821354) (lf 61029808136231) (lf 61029808136231)) (lf 819740903416971292)) (node (node (lf 102265051635850) (lf 9150593984532266614870) (lf 102265051635850) (lf 102265051635850)) (node (lf 117111747289221) (lf 675614713715015688) (lf 117111747289221) (lf 117111747289221)) (lf 974931) (lf 1053965467436007520)) (node (node (lf 1324114368224616482) (lf 1103489669972656136) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 184725470322764) (lf 5682272796012252938260) (lf 184725470322764) (lf 184725470322764)) (lf 3252619) (lf 1026919677798285352))) (node (node (node (lf 1409359877) (lf 9150422829054728552500) (lf 1409359877) (lf 1409359877)) (node (lf 31339638464533) (lf 134701314785312) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 909811792493494298) (lf 1826911) (lf 1826911)) (lf 3408215)) (node (node (lf 14161191059) (lf 8634112156672061128762) (lf 14161191059) (lf 14161191059)) (node (lf 1548469) (lf 1103492971191943216) (lf 1548469) (lf 1548469)) (lf 1892581) (lf 128652189450280)) (node (node (lf 990878240020267148) (lf 1053968763756265562) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466157489704943750) (lf 6124985642184786214924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056403) (lf 16107266160)) (node (node (lf 31338833174537) (lf 137998104870924) (lf 31338833174537) (lf 31338833174537)) (node (lf 1531272257522516036) (lf 7231862348601457147924) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195157) (lf 13690830888))) (node (node (node (lf 13221798021) (lf 12080332852) (lf 13221798021) (lf 13221798021)) (node (lf 34638441930775) (lf 138003608223776) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510288929) (lf 7969741127546529169444) (lf 6510288929) (lf 6510288929)) (lf 3359079)) (node (node (lf 14295670933) (lf 125358016593996) (lf 14295670933) (lf 14295670933)) (node (lf 12752224440) (lf 1130511271360757822) (lf 12752224440) (lf 12752224440)) (lf 16175177963) (lf 12080734260)) (node (node (lf 1335331) (lf 131956428636256) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 675616915288408076) (lf 129206509478091) (lf 129206509478091)) (lf 7986667575) (lf 8265060165114212745244)) (node (node (lf 1351106279510458404) (lf 1130507970007253012) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 103367511432038939215151126) (lf 738672805079711766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244331) (lf 15301640232))) (node (node (node (lf 1206988891270258692) (lf 8265096208204882935862) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 9076653869361651925142) (lf 137999849701414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 7231952430489609371686) (lf 15504007363) (lf 15504007363)) (lf 3506547)) (node (node (lf 14564139159) (lf 9150593983432754987092) (lf 14564139159) (lf 14564139159)) (node (lf 1613893) (lf 1103503967784779846) (lf 1613893) (lf 1613893)) (lf 132507192090831) (lf 1117004867103031372)) (node (node (lf 99517413499043) (lf 1103463281693196296) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886871693) (lf 76971182915596) (lf 130305886871693) (lf 130305886871693)) (lf 2056413) (lf 123155772080156)) (node (node (lf 12819243183) (lf 1103483073842315286) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 8191327228716233981974) (lf 1777753) (lf 1777753)) (lf 3408183) (lf 102266124582956)))) (node (node (node (node (lf 1204359) (lf 131952938975276) (lf 1204359) (lf 1204359)) (node (lf 3557187619) (lf 1130504671874973722) (lf 3557187619) (lf 3557187619)) (node (lf 16711950553) (lf 828746997589950490) (lf 16711950553) (lf 16711950553)) (lf 3244363)) (node (node (lf 1695919) (lf 112162668904506) (lf 1695919) (lf 1695919)) (node (lf 1414164371814629402) (lf 138000520839210) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400238163494748198) (lf 8191210153817619808312) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1008892087766876188)) (node (node (lf 18143888236565) (lf 9150621006130030886998) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 6789140484234552836104) (lf 1630279) (lf 1630279)) (lf 679987) (lf 1053967666459263076)) (node (node (lf 127005875298467) (lf 134699301863432) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 6789095454835348815892) (lf 6107603027) (lf 6107603027)) (lf 3383707) (lf 12080021544))) (node (node (node (lf 4630618117) (lf 9150503893848021368884) (lf 4630618117) (lf 4630618117)) (node (lf 1387137825643986964) (lf 138000520839200) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123160269340878) (lf 828752495148040224) (lf 123160269340878) (lf 123160269340878)) (lf 3440987)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (node (lf 12685058205) (lf 1103500667773452336) (lf 12685058205) (lf 12685058205)) (lf 2040037) (lf 819749699509993516)) (node (node (lf 990895282651824268) (lf 15704342618) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14564253833) (lf 7010429357724455305228) (lf 14564253833) (lf 14564253833)) (lf 1728691) (lf 1008892084880736284)) (node (node (lf 31339370061833) (lf 134699570298892) (lf 31339370061833) (lf 31339370061833)) (node (lf 117112149942421) (lf 8781559987581718446100) (lf 117112149942421) (lf 117112149942421)) (lf 3522845) (lf 1117009263874179112))) (node (node (node (lf 1630343) (lf 123157382692916) (lf 1630343) (lf 1630343)) (node (lf 65425170161703) (lf 134701180600356) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101313244) (lf 6789194542823244169252) (lf 15101313244) (lf 15101313244)) (lf 3441003)) (node (node (lf 1237015) (lf 131955086458956) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1130522266477199422) (lf 1597507) (lf 1597507)) (lf 16175177957) (lf 1008906381418037302)) (node (node (lf 11208532131) (lf 128658162139236) (lf 11208532131) (lf 11208532131)) (node (lf 1053955576194228362) (lf 693631311247785996) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16577781975) (lf 8265096193911231774748)) (node (node (lf 97318390243469) (lf 134700107169812) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804250415303) (lf 999881586956910614) (lf 135804250415303) (lf 135804250415303)) (lf 3522861) (lf 16107044904))) (node (node (node (lf 112710479126669) (lf 8412679167994082541622) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772813353) (lf 1130504672680280102) (lf 31339772813353) (lf 31339772813353)) (node (lf 8634112179769926238370) (lf 7969822193439333613606) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408249)) (node (node (lf 14564139145) (lf 126458065109076) (lf 14564139145) (lf 14564139145)) (node (lf 11953940561512599404548) (lf 138002265931850) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1080995317913796814) (lf 1008922874092453972)) (node (node (lf 125906229502117) (lf 134699301470216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062962225558880396) (lf 6789140486433576091660) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007229) (lf 128653330300956)) (node (node (lf 16040583343) (lf 1130511268676403222) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 84665214173210) (lf 66526963769429) (lf 66526963769429)) (lf 3359035) (lf 116559775957036)))) (node (node (node (node (lf 1335435) (lf 7896026217641687826484) (lf 1335435) (lf 1335435)) (node (lf 12148170915) (lf 1130512368456482842) (lf 12148170915) (lf 12148170915)) (node (lf 1558295504352788506) (lf 84667764391962) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244369)) (node (node (lf 11879456905) (lf 8265105217603160948794) (lf 11879456905) (lf 11879456905)) (node (lf 9224227824150620029082) (lf 16844980266) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577847527) (lf 10470121500)) (node (node (lf 1279039888305635348) (lf 131955757547606) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1468229559387742274) (lf 792708304429465608) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 2007267) (lf 1117019160754192486)) (node (node (lf 1035927981061849222) (lf 1130534357481406472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 747678904554356756) (lf 14295916739) (lf 14295916739)) (lf 3260681) (lf 1026920777309929512))) (node (node (node (lf 10000343173) (lf 8855392017465150701620) (lf 10000343173) (lf 10000343173)) (node (lf 101716973625493) (lf 134703328296992) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 909834881834975264) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 12147925139) (lf 9150548943038434689100) (lf 12147925139) (lf 12147925139)) (node (lf 12819325111) (lf 1130507972423172152) (lf 12819325111) (lf 12819325111)) (lf 61030076801067) (lf 1116987274916986924)) (node (node (lf 778273) (lf 9150612004428334268512) (lf 778273) (lf 778273)) (node (lf 1613961) (lf 666609716033650700) (lf 1613961) (lf 1613961)) (lf 2007253) (lf 8264952078723155656732)) (node (node (lf 58827831877675) (lf 1130488178797658132) (lf 58827831877675) (lf 58827831877675)) (node (lf 9002984002601856041108) (lf 693636811356061718) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162407) (lf 1117010363385823272))) (node (node (node (lf 145138219294724) (lf 126455917625396) (lf 145138219294724) (lf 145138219294724)) (node (lf 93696104703966975552176150) (lf 1103486373316771876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6913040483) (lf 7969822192339821985828) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 14429905047) (lf 8855401042256591503444) (lf 14429905047) (lf 14429905047)) (node (lf 13356277955) (lf 134703328395332) (lf 13356277955) (lf 13356277955)) (lf 15906676909) (lf 12214951990)) (node (node (lf 15235080355) (lf 8855491124144743727206) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 7969687071156861091852) (lf 44535388921925) (lf 44535388921925)) (lf 8121147481) (lf 8265105201110486532124)) (node (node (lf 130303739076749) (lf 134700240994326) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804653068487) (lf 882787995705966614) (lf 135804653068487) (lf 135804653068487)) (lf 3326257) (lf 8264952087519248678956))) (node (node (node (lf 112711552966797) (lf 8855446061760190873654) (lf 112711552966797) (lf 112711552966797)) (node (lf 1405189058262908980) (lf 1103490771497566246) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1603336999258325028) (lf 7969849215037097885734) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3187075)) (node (node (lf 972878684649324680) (lf 131955623329876) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111747289283) (lf 134705073340496) (lf 117111747289283) (lf 117111747289283)) (lf 1080995317645164718) (lf 14362435670)) (node (node (lf 1026919682631049378) (lf 1103473177297993736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893198023) (lf 7453232280287582666764) (lf 13893198023) (lf 13893198023)) (lf 1126034063100707004) (lf 1008900880973791272)) (node (node (lf 1369155862660481064) (lf 137998776270870) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 136903762043093) (lf 972862187813208090) (lf 136903762043093) (lf 136903762043093)) (lf 3547567) (lf 1116987273641672748))))) (node (node (node (node (node (lf 548899) (lf 123156845821996) (lf 548899) (lf 548899)) (node (lf 11879686289) (lf 1130534358420930582) (lf 11879686289) (lf 11879686289)) (node (lf 16711885015) (lf 6789140494130157486106) (lf 16711885015) (lf 16711885015)) (lf 3162439)) (node (node (lf 7527046286980775231620) (lf 9150620988537844842550) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622839) (lf 137999850012710) (lf 16711622839) (lf 16711622839)) (node (lf 9003074083391570215076) (lf 882806686598234154) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 85771235426332)) (node (node (lf 50031738724379) (lf 8412724221582542372950) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295801989) (lf 6051198663690790535176) (lf 14295801989) (lf 14295801989)) (lf 16175177905) (lf 136348770959450)) (node (node (lf 1368103) (lf 1130504670667014152) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 8191183108030599725068) (lf 16040845519) (lf 16040845519)) (lf 3162371) (lf 954862082686615592))) (node (node (node (lf 7158066364012550996100) (lf 9150404814656219037748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824099) (lf 1130525562596212762) (lf 12550824099) (lf 12550824099)) (node (lf 14832803997) (lf 882790194729222170) (lf 14832803997) (lf 14832803997)) (lf 3473749)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (node (lf 12685107381) (lf 1103489672657010736) (lf 12685107381) (lf 12685107381)) (lf 131407143297191) (lf 123154631229480)) (node (node (lf 121506572230797) (lf 15033172058) (lf 121506572230797) (lf 121506572230797)) (node (lf 15503843527) (lf 5682263784414951669772) (lf 15503843527) (lf 15503843527)) (lf 2023635) (lf 15704612970)) (node (node (lf 22542605918217) (lf 134699569905676) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972369477) (lf 6125057704176870785044) (lf 48933972369477) (lf 48933972369477)) (lf 3244301) (lf 12482723880))) (node (node (node (lf 13221601413) (lf 9150548929844295155764) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424645268) (lf 16844980256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332689952801) (lf 6494001601647080685604) (lf 53332689952801) (lf 53332689952801)) (lf 3457381)) (node (node (lf 14295474325) (lf 9150593979034708475980) (lf 14295474325) (lf 14295474325)) (node (lf 12819308721) (lf 1103500668310323256) (lf 12819308721) (lf 12819308721)) (lf 1126030764565946570) (lf 1008905281906409524)) (node (node (lf 778263) (lf 8855491120846208843872) (lf 778263) (lf 778263)) (node (lf 1486246156249423938) (lf 7231799293808627335180) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 8121147447) (lf 100066027552796)) (node (node (lf 26941055131661) (lf 1103473178103300116) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 972859988789952534) (lf 52232775720983) (lf 52232775720983)) (lf 3457321) (lf 1117015860944044072))) (node (node (node (lf 1663115) (lf 8412553067204515938358) (lf 1663115) (lf 1663115)) (node (lf 135802102669479) (lf 1103503965503078436) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789635) (lf 1071947978161602598) (lf 15369789635) (lf 15369789635)) (lf 3391859)) (node (node (lf 14563860629) (lf 8412724220483030745172) (lf 14563860629) (lf 14563860629)) (node (lf 14161633475) (lf 134703462613062) (lf 14161633475) (lf 14161633475)) (lf 201218144985190) (lf 12483387450)) (node (node (lf 55528357437477) (lf 136355146301546) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849541) (lf 855760899175350284) (lf 121509793849541) (lf 121509793849541)) (lf 2056427) (lf 8486511165991677591580)) (node (node (lf 1062952877763625100) (lf 137998775959574) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798002144061571222) (lf 7969903249436533407766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3506485) (lf 9150404810258172526636)))) (node (node (node (node (lf 1204357) (lf 125355869110316) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 1130494776270176282) (lf 1466419) (lf 1466419)) (node (lf 1777877) (lf 7305658335394219212826) (lf 1777877) (lf 1777877)) (lf 3293511)) (node (node (lf 1433739) (lf 136351656640566) (lf 1433739) (lf 1433739)) (node (lf 2039993) (lf 1130525563401519142) (lf 2039993) (lf 2039993)) (node (lf 65427854647335) (lf 1071957873766367274) (lf 65427854647335) (lf 65427854647335)) (lf 918820095219302428)) (node (node (lf 837755303000948874) (lf 123159664394326) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125907840311429) (lf 74769609523208) (lf 125907840311429) (lf 125907840311429)) (lf 974899) (lf 1080987065200279648)) (node (node (lf 10847144912192706764834) (lf 1103490769484300296) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 184725470445649) (lf 6051225691885624573972) (lf 184725470445649) (lf 184725470445649)) (lf 3318163) (lf 1053941275965161512))) (node (node (node (lf 2483101701) (lf 102266661453876) (lf 2483101701) (lf 2483101701)) (node (lf 1387139475112869924) (lf 137999849668640) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53332690034775) (lf 972862187813601306) (lf 53332690034775) (lf 53332690034775)) (lf 3178841)) (node (node (lf 10403111059) (lf 8855473085556978401338) (lf 10403111059) (lf 10403111059)) (node (lf 1548461) (lf 1130514568956166192) (lf 1548461) (lf 1548461)) (lf 1974503) (lf 131950724382760)) (node (node (lf 990895282651873428) (lf 1080990361923141722) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630405) (lf 666609713483513868) (lf 1630405) (lf 1630405)) (lf 2056371) (lf 16644104312)) (node (node (lf 31339370061861) (lf 1103478675124649996) (lf 31339370061861) (lf 31339370061861)) (node (lf 1531272257522515988) (lf 6494001592850987663380) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227925) (lf 963886874261880872))) (node (node (node (lf 1122439) (lf 8412724202890844700724) (lf 1122439) (lf 1122439)) (node (lf 31339772698647) (lf 138004682096672) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223393) (lf 792723697592254500) (lf 6510223393) (lf 6510223393)) (lf 3408231)) (node (node (lf 117110136348821) (lf 126457528238156) (lf 117110136348821) (lf 117110136348821)) (node (lf 12752224432) (lf 1130512370872401982) (lf 12752224432) (lf 12752224432)) (lf 15906726117) (lf 918834388870463542)) (node (node (lf 2617548835) (lf 136354475212896) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 8191029985643268849676) (lf 129206375243971) (lf 129206375243971)) (lf 16712130791) (lf 8486421093999130017820)) (node (node (lf 1351104630041640972) (lf 1103489670777962516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311441748167) (lf 6789149499130388987926) (lf 119311441748167) (lf 119311441748167)) (lf 3391789) (lf 15435874344))) (node (node (node (lf 1207006483456303108) (lf 9150539923744552026166) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 9076626847213796245654) (lf 1103478676869480486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 7305739406784581795878) (lf 15504007331) (lf 15504007331)) (lf 3539315)) (node (node (lf 12416360585) (lf 123159530176596) (lf 12416360585) (lf 12416360585)) (node (lf 55531042086981) (lf 1130525565549002822) (lf 55531042086981) (lf 55531042086981)) (lf 132507192090799) (lf 13691347020)) (node (node (lf 125905692565667) (lf 1103464381204840456) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 972854491231813644) (lf 121509793800333) (lf 121509793800333)) (lf 2056381) (lf 9150611967044938924060)) (node (node (lf 16040468655) (lf 1130504671606538262) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 8781650060673777647638) (lf 53332287348821) (lf 53332287348821)) (lf 3424567) (lf 112161729380396)))) (node (node (node (node (lf 1335431) (lf 136350985551916) (lf 1335431) (lf 1335431)) (node (lf 3959873587) (lf 1130507970409906202) (lf 3959873587) (lf 3959873587)) (node (lf 2040025) (lf 855768595756826650) (lf 2040025) (lf 2040025)) (lf 3457357)) (node (node (lf 927837190414745734) (lf 8855392020763685584954) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1414162721943142426) (lf 138001057775658) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16040911075) (lf 8191264197013148352568) (lf 16040911075) (lf 16040911075)) (lf 1053928084040663068)) (node (node (lf 18143888236557) (lf 126458199326806) (lf 18143888236557) (lf 18143888236557)) (node (lf 179226167271490) (lf 7010501413119470108680) (lf 179226167271490) (lf 179226167271490)) (lf 1666396739890462770) (lf 1117018061242564708)) (node (node (lf 127005875364007) (lf 1103500665089097736) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704933395) (lf 7010456383720266088468) (lf 5704933395) (lf 5704933395)) (lf 3178761) (lf 918834384642424872))) (node (node (node (lf 4630683653) (lf 112162266251316) (lf 4630683653) (lf 4630683653)) (node (lf 1387139475112755220) (lf 134702522892320) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15034212566) (lf 999889283538255904) (lf 15034212566) (lf 15034212566)) (lf 3473755)) (node (node (lf 46732801187861) (lf 136351925076026) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 1103503966308384816) (lf 12684992669) (lf 12684992669)) (lf 2040049) (lf 954857688331354156)) (node (node (lf 270363) (lf 16107044954) (lf 270363) (lf 270363)) (node (lf 1630345) (lf 7231790286609372577804) (lf 1630345) (lf 1630345)) (lf 9224480056518695862450) (lf 1116978477548240924)) (node (node (lf 10920724719606218145828) (lf 1103512759985618956) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 121510330671253) (lf 693636808134836246) (lf 121510330671253) (lf 121510330671253)) (lf 3244321) (lf 14227767336))) (node (node (node (lf 1122313) (lf 8855464075059188760628) (lf 1122313) (lf 1122313)) (node (lf 93694038668630720082395158) (lf 1103478676735262756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101313240) (lf 7010555471708161441828) (lf 15101313240) (lf 15101313240)) (lf 3457387)) (node (node (lf 1252047979033059346) (lf 136353133035596) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4765294659) (lf 1130525565012131902) (lf 4765294659) (lf 4765294659)) (lf 16175177933) (lf 1053942377691824182)) (node (node (lf 12013838499) (lf 9150666049822886068324) (lf 12013838499) (lf 12013838499)) (node (lf 1053954476615417994) (lf 6493947545257412608012) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577781943) (lf 8412670146501176623132)) (node (node (lf 130304007577765) (lf 1103500665894404116) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441649815) (lf 8191147084731138834454) (lf 119311441649815) (lf 119311441649815)) (lf 3178801) (lf 16643981352))) (node (node (node (lf 112711552868493) (lf 8486466144289054965814) (lf 112711552868493) (lf 112711552868493)) (node (lf 66524279136309) (lf 1130507971215212582) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 8191183122324250886182) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 101165137297544) (lf 9150639019429028773972) (lf 101165137297544) (lf 101165137297544)) (node (lf 13758931139) (lf 1103500669518282826) (lf 13758931139) (lf 13758931139)) (lf 1080995317913796782) (lf 1117009265149542484)) (node (node (lf 125905692565637) (lf 137997836353544) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464460) (lf 7010501415318493364236) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1941725) (lf 131951865233436)) (node (node (lf 1450033) (lf 1103490770423824406) (lf 1450033) (lf 1450033)) (node (lf 1549291054346977364) (lf 792718200034033690) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3440955) (lf 8412679162496524402732)))) (node (node (node (node (lf 1597579) (lf 8264961099116549947444) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 1130514567479771162) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 7010591495007622332442) (lf 15101305045) (lf 15101305045)) (lf 3293521)) (node (node (lf 96766755176584) (lf 9150548933142830039098) (lf 96766755176584) (lf 96766755176584)) (node (lf 1126004373065261210) (lf 134704670638122) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16040911047) (lf 98965375057960)) (node (node (lf 1279038238836817932) (lf 136353804124246) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13893165251) (lf 855758700152176648) (lf 13893165251) (lf 13893165251)) (lf 2007251) (lf 15436177510)) (node (node (lf 1035927981531652230) (lf 1103463281961631756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916691) (lf 81366679289876) (lf 14295916691) (lf 14295916691)) (lf 3293449) (lf 1080963973643681832))) (node (node (node (lf 11074084997) (lf 9150539922645040398388) (lf 11074084997) (lf 11074084997)) (node (lf 103915996881045) (lf 134703462531104) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690018385) (lf 107757508788256) (lf 53332690018385) (lf 53332690018385)) (lf 3514795)) (node (node (lf 14295408787) (lf 117661435084876) (lf 14295408787) (lf 14295408787)) (node (lf 12819325103) (lf 1103489673193881656) (lf 12819325103) (lf 12819325103)) (lf 61030076604459) (lf 11543863340)) (node (node (lf 221207) (lf 125359358771296) (lf 221207) (lf 221207)) (node (lf 1777801) (lf 7969660049559096819724) (lf 1777801) (lf 1777801)) (lf 2007221) (lf 9150395794262824747036)) (node (node (lf 1342130966025822242) (lf 134700106776596) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 9003002017000365523092) (lf 8191048005539336503318) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227943) (lf 14362001448))) (node (node (node (lf 17717067785) (lf 9150639001836842729524) (lf 17717067785) (lf 17717067785)) (node (lf 93696104730989123407757334) (lf 1103489671851704356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7181475939) (lf 8191183121224739258404) (lf 7181475939) (lf 7181475939)) (lf 3309935)) (node (node (lf 118209782145171) (lf 9150548947436481200212) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624713411) (lf 1103500669115629636) (lf 13624713411) (lf 13624713411)) (lf 15906480301) (lf 1008908580441292858)) (node (node (lf 1017911383462019235) (lf 128658296356966) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 44535388921869) (lf 738667307118886924) (lf 44535388921869) (lf 44535388921869)) (lf 8120901689) (lf 9150548916650155622428)) (node (node (lf 846773498580074636) (lf 137998775877654) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609976533143) (lf 7969876227838769135638) (lf 122609976533143) (lf 122609976533143)) (lf 3375413) (lf 8855247897879028072492))) (node (node (node (lf 6346382602072256233604) (lf 9150593966940080570422) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639157) (lf 1130512369261789222) (lf 12416639157) (lf 12416639157)) (node (lf 1603336999258325028) (lf 8191210143922015158310) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3219847)) (node (node (lf 118759605059720) (lf 136353669906516) (lf 118759605059720) (lf 118759605059720)) (node (lf 125908377182403) (lf 1103503968992739416) (lf 125908377182403) (lf 125908377182403)) (lf 1076488969238724782) (lf 123154631229530)) (node (node (lf 1026915284114751620) (lf 137997836435464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 8191102043237306908684) (lf 14966972619) (lf 14966972619)) (lf 991345) (lf 1080958476085461032)) (node (node (lf 167133284016172) (lf 1103500666028621846) (lf 167133284016172) (lf 167133284016172)) (node (lf 14564384981) (lf 999883785980084250) (lf 14564384981) (lf 14564384981)) (lf 3178821) (lf 11543461932))))))
set_option maxRecDepth 524288 in
private def p23709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35ac4de49e588b210da392c5f5050615bc169856f0ada02d43928a15025e08b450685671116278e4d487749117018c04d81d515d11c9605a852f0ade146c121856710c117d62b7856d1ada1c9409785670bea1dd449a89bd05720b3428d852d0512218405b88f9077610341ff8949086e35bc2178a268e4b359c2fa8d6d1116350c529856f05720b3c16687250ace343c0108d7513ca06244af89e3021b0a2408649e38ade146c2978567048a278c4308169095a2552529c56f05720b3c166872504a6343c0108a531aeb07ac0cc4a538ace0a241478861021a259c5298165102608246af4d738bca171e33185c69ae327344b34d6d9ab235b26b7c567123135b62fa82b90ade0b3c2fa82b91ada25cc3928d671ade06b40d98d709adf28540798d6e8e4b159c3924d71941a32d45074d6f944a282c2b685671446116422589489adb15bc07782cc9ad715bc689c0e5059932d60f58d128beb17d465a488b8ace222a2fac5670bea222a55ec459087104360328569022204342b7856d0042003c0548abd02f5242622183c7085a0f9c2298908957b075409a46338d0218ca2fac2171ace159c55e89670a8e09e46b58861052a17d42fb86830cee177c2f7822f04b205a40c4895512be15fc25589649ad70a242b7851b0a5e35aa55ec5670e4e24d410b8d670ade146c29785230ad22af413982750aca218420384150486246421b8949017a0314217810f144d35ae50a8d5904852af62b38d670ade146c2978569052a17d434185df051e2af450a8d590586090c0f881ed10c229d455181a3045d35a650b8d4313e1359e2b387d293df27bc6a18a148c4b1a043124d65842608c26b1c2130529358668f8a109abf15fc4b24d5d842608ba4e6c581129126ce0328569005600b44d989cd0152048408745ad8b5a19fc2cc4d39942212fc50f4293852607dc69c4d5b8132163a6acc0a91a1d0a4e0fb82931a9d270625084fe935326a44e089a1022a26924e0c11b022e26f24d4c9c1141604644d44d57847a05ea149c29303ea15a414182c29487290c09c89f89aab0a240bd4d4b9a96276c09b89de8b9328c409b81391422350c4f344bd8cfa1722149ca4f04e60ae42b385690f061fb440981a305061fa40c48217051e0a2440888170fc608bc2f485df0bfa1a0c32585f5052615fc25e847b102a12ac4074d5382a612340c945bf8ce216fa4bdc1a3035625ea6a8c6710b35353e69a8d4f1a86283c09b8a2e9a9f34d44f28139145d353634185f49a9704e409f8a0a8bc317841174d499506123457245a58cfe169269ec567141e287c2468cd11439347623d8af58a2e34743204ae9808a01fa2e5c67f0b9525761c18d448b1f018c01d807e8b13162451a85c100ba163c4c9860f13d516262b48567141e2a0c25f88ad021224b202ec5bd0b8216242c785970c1e34f402e460b8ce2182a497c5c10c7a183a457c5690ace2ba4281895d125e22bc0de81fd0bae16242de8a350212283a574ca8715d228d42e0858f0c1e0c6418d82db07862bd46a3c37f087528d60a9818c93d70b6c18c418580c628d409b8139142606144f54d4587be10ea6a1c065030907fe0ff85db8b1e176a6a0cd3f144e051c4ed4d3f827e050c5024d3d80060c6269dca13027e27aa69bc1f100a609840cc4d358ade34d469b4d398ade0b4a69bc1f10ad20b0a691cd230b7934d613082d29a6719f42de4d3185060b4a697c56f0ad60792696c67d0c0d34ae071812e9a5315a4693c0650219349616181ed05a5024e297852300a2014c13780928b1b16342cd805e9a4719f42cb4d1d8d061992660c0671981194e3408652830b15a468e417d82fa00440c24a4f949e15a409b81391452281c690c0651a39347e0a9818a9a3b02bc08840938ad2024c1614d1b8966083268cc5691a2f022c1614d1580a607c4689c15503313446009802502f5343e2b48d0d80ca0442685c4b31a1315fc40a4d078ab20a0c06e822304d917c629e8301084a0ee22c9c5930be133be67785f49a0b14f41fe85649a07056c0ae85369a030374137411d820e047267fc67519fb1a042f04cfb8a7e08641214cf98aa614e4142856499ef330c0134cf58556031467a45eb8d0617aa67ac53904360a341214cf3818e04ba678c53d07360ffc21380c7077533be34185de99db14f410d80cd048533ae1ca83ae8cd308440c482588c6319a428b45958b2a18c420c4ce9809205fa673c41508b118e614a85f98c7218fc2fc4ce58d0618c2671c107052d33862bd8458853f15a414f45b38b66178e33b85e299bf0a3c1664cdd8416081404b4cdb8a5614746544cd9856215f266bc42509b60c2c1b84cd587260eb2669c15719990fae17283ea99a3019c1be82e506b1333e2de867d0bad0a862b482a9054133362b482a09997023421c4cc987be10d2663c2af0af93316153821b0481330e0ab81590a6d33061bf8358997f0e1c04b4cbd815a0e9265dc42106ed32e6210837a996f15a445b4ca591ae329440b4cb58ace15a44594cb38c0e19f430c4cb1817a05b40134caf83de13f21f5c06706fa0d421f2c3eb0a4e0f92656c56d08b132ae0bc8171004d32a61588ca7885215f2321c6810c85329626f8ca3884215f2650c3450839327e059810a91bb237447583f1121523761f983f511b932761ce839f004d326e21783990831) (q (ReplayFast.packedGroup 6 0x19f42de8d6081af35dc163826e8143140c1c640159af2064448485670ad200540508a171ad2293c03281110046035c25f8ad106b20dfc0a38ad681af2a64050c0150ada15ac2b3892d014207ac4e089b300ce0d541ac8d9b1b49028649681910ace15a412880a100ce33441ac8a1d00460442050c251002a24b40c889090ad226cc0328d431a52044408980a1015224cc21d83c304aa0c7425f8a8315ca27e44e983d104a600b457c80d70b6219f42d580bb07560cbc56d431d9a8605144f34255828a281a128c015125a06442b3893308760f0c51c834300ce0d541ac835b00460b5416f8d0f143628a45078d3d00620c7430386090c1e19f433f863d0bfe162c2e082f505e60644484845f1422054c51a8d530012069c12a8251072e347251cc92d126610ec21c8315002a148c29689b31a862aaa4e0c56f0ada15a451c49b38322363a496c015125a350c0c8890912660dfc0a28a0713f212fc4f349338322175a496c191121228a469c837f0bad00560c8856f0ada15a40f789c1142e01946948111002a02a449981911ad2285c4d98381070e0e145688ad7159e0b6c4964a3980ca34a40888015015224ce49980969383367c0c883870bad24ce04d8134925b0f2c02d83170f8334b42cb45d7828a05245028d43144d162653b8a4f0a56148c2b384a9159e12344964191832216243e085d712661f0a457ccd10951175e2eb8ad31472175c54e47c18bae064455945d7832216242b589c10a1222bc52785d70a061f04499c1ab1a9d175e2eb8191138222bc69a8a4f14fe040c0a18d3b12ba2ae2457c9c10b12175c0c8856b0a1222bc0a08567149e2b3c54c850319a224ca4e0c5d7020615a452081f505862a3c4e0826b070e3502547c1911b060e1c1c2814315dd29062eb8a41028204fc6d88acf1a8a27c2538c6670c9d29061c38db0915f06442c48a8e8baf06442c4852b0a4615ac18a85d70a1222bc69a8a4f095229046d68a70915f06442b585d70a12162454a8a8e8baf175c2b388af03ea3602457c1910bae27040a08db1087610e41e1843d1549175e0c885890ad6159c2eb88af1a6a142454781411b62293c54c837f0a0624ce56884bf12652a565208a4e951f15a457488a29483140c49b48af8bae02542b483871b6236a469f45d7862a06442c481030a56148c2b585670bae14242548143149e24dc2818a7115722a54246837f125a12fc45745d7812a06442b38569070e050c6d88a8f15720b0c0d582490bae2a820c8c19103d629026c2c2db1b1529060a08daa947316246cb4191832236146d38d988323064409b8d991b3a29020c8cd851b5e293c0f68569058609241638137145e28e424681ad00ba06426d7c3871b3136160a08a771b6216246d98d9f149e36142958523062a36ba6d9c58907060e1c1bf8acf149e2b4424682db13d636cc30486138cfe184a6dac06706a936ce6c58a989b6305040a18ad69b5f12a46d6c48d12612aae20183e894ff15ac2848a7f155606ac28187d49b4f10e421d856d0a5e148c2b481ed0586116416383d304dd3616567895d027e27c26c1c5670ad207d416184fb09fe09242808489093e361453f81ab1b052abe02d8003062d2a9655781f5153229dc55281530356369c18b82d505b635245684da78ace181c307867d0c7a18642e0838f031a140424484f48b1336642c484391b4e10ea6d5c1030ad204dc6a58a3b1b5309ac1614da78ada361e2008458955f159c27d84ff0a0212245574d498ace2b0e0338358955f0c6c659838e8b1336641c18589026e29022c4c589026e291a2c4c1411b320e1c527837f0ad6159c2e485890a122abc69a8ad1154a12fc2818964955f36641c3856b0b12142452785c906fe0e0c081852b0a46159c2b484a9115e12fc08488b2915f2abc5418d49035622ba2c4c1411b320dfc04a81030ad216245618ad114a7294c1614ac3821236641c38a4f1b0e17222c4c1411b320e1c52785c906fe0e0c08180570a56148c25481091b4e2a0c6a48ad10b1206b41638ac29b4f36641c38d87149d369602981eb012d27062b389c09b3b15b41c1843b1b3a10e24e0c1f31381368e16d83169b430e1c6cfc56703de359a6cec3d108b1366e16f809b06f5333e0d58201199e347a6ccc143026e29322ebcd1f0b7a017433e84890bae13dc28082009b2f15a414888a29b2b0a446c3c5670ad2361a6c9c1b300b13646017805a9b1f24246c6cd391451362e25f83489b13354430e4d87897e22ca2cdc0590b3619c42ec82009b0b127c5554d838322333c10046678d02199c28b4d8189fe12bc27d4d7f805e01626becd510bb135ee223838e9af315bc1674d778ad235be0f682c29adb141427b4d6b8afe0e3a301c6710c0518462fd86109acf141427d4cff99fe35722d6c02d022a016c2d680b8996b34a46a54ae9952a0a445524a2582aa34da036c06d00b628566a885a6941b0e64217841a937b014c65a45e18d021782484c5f50e4a015c1418d431ab203da392c9090e4a26f42b78a15141a25ca50acd670bea242450981b505062852506c0ef05a5242639289bd0ada148c2968a0d01e2038c5128a0b13b6242451389e507d20c9455e49e58ada2792484c56d0a46159c2968908941b17d46b38973141a0b1c50a81ad141e294e1358d4a941b17d42978523141a0a0c1364a0d8e4a) (ReplayFast.packedGroup 6 0x11ac261407186c200d403849e3884604d24efc0310632274e3e0805a93932dac1b18c3c938300ec04049b9811a022c337846b09f526ce2098456935b03841e98100935305f415a817d02fe087412149a5806a0d8c0384725899e1c9218fc473063d11d623a853683b3109c2be412983b204a46ad499d8c6218d420c4993872a10624c5c2190481261e15882cc93070e0c06b497f80a2025a4bbc2c90af925ce015836312e3016c50a806e92d71344264458b83de162a4aec33f01f524ce22e847e925f13f427d892d88d61322484c3fb073617c2461c44b071522e616b8316915b13b404b4761814e03823a7c3870cdd1d360fa8cbe8e4b11942644685899a1322341c36300dd1a0624f80d68cff08e40c0467d998605fa33bc5390af919c61d580ba8cdf07d427e466d884a15f2335c5910bbd199616b831883c7134c0f041df83c615e40ef466386060dc2330c5950bbd197e26981e48cbb167c2ed81fa85c70b8c170853683b707740ed46598bd6177a32bcd5100b1193649783188b5b032465840a5814a16b2322c0491aad18c633b86308bdf19dc2f7463f8cee19122e7c6810b9d16be33885ae8b0f19f42c345fd8cfa19622f4c5fd0bd117562fe85d48b6b17f42da46298c7e18a2323c6630cad185e33186168c7b198c32345918d0616422fdc6830c9916162fd85848c4317ec33046078bf61882302c5fb0c09180631e865e8b7319742dc45ff8cfe18022c2c6850b09145e33785168baf19b428b45d38cd6145a2c8c6650a2d00262c880088b0f161c00445c98aa234122e0c2a719d90d460338350810f018c043408380c6020a122c53f04890666029819886a7019c1a9435780ce0d5a262c5670989068602981a0833b014c0ce419b80a6066a0cfc053033d0a762b4829c877714f41dd44c98ace1322070c05101c10206031808080ff018c03f408580c60212243c53b090d0f0629e83c0877b14f41de43b98a7a0ee21dfc53d077d131e2b384c68997159c26544c38ace130a121c53f0485091e29f8246848314fc12045658a721592151c56905450a6e2b4829a8b7b019464f410b80ca042a087c065021d024e1a180928b6314fc6624015802a264a2d5c015130d163e00a89828a5f00544bf451b802a25da1cbc01512e10d6600a896a865b00544b941db83b615f218fc471004d0506268857c825b1794095c6630ba5044615781e081b304b42bd812a81af01541964093821a14bc29180931a86035a049c10d03da15a416183590a4614bc0a0826f012604442b7856d0262159c07189e28127027408685230a5e09bc049856f0ada0364695858e81b304340f6809d00c6025c01d856f0ada14bc295852d03aa038c0af812f01b2009c040831f05ee0baa088c5230a5e0504137856f0ada14ac2b58131072e25746d084a9149e044425f8a6d146226b454d8117091a1d841a283770e9d0e5e2b7856d02620d64291852f028209bc2b58d991416289c4d2837714461154223835f0e9a038c4d44359802a25cc09b897682830b1c086c56f059e15bc1668141021a014c1418d750042343a12ac023062504360a0810d1476040c09c8d68821b05041cb856f059a0954077810d06b2027401d80650ada15ac147851b04120cf41b880828a37146c29585230ad60cdc19e84a9090e12e22c4c4b302f90e5e0a08d430a5e148c138856f059a350c5218255013a07bc1cb85890b171414106458981ea03bc08185f51a8634a419e807d0b12162c1a2887b04a62a1c1ae8a7a8b1715b422c851b0a5a0eec4358253150e27245458a7b075622e42258a2e8b1315b422c851b0a5a0eec4fe89df137228044fa844b07560d7445c439784aa03bc1accd430ade15b409a8cb484ab005409d8976828335e412a8141022207ac2b384a11ad909562b78255059d0c760aa817e84ab0c745688a9904aa293c25f8015131628ec2b6856b0ace2b4c19f833d15aa11641b88acd08960d74461431d9b620c7400a899306b2050218ec1411b62095418e835983d6014c2b7856d0a4614b4166828301d203d40cf8459086e0d5619483e8863b00544ce8d9512fd09566d8814103d6159c1c38d6684a30e0c2544141828235e20c8c41308b106162bf8936828314ac29185670ad206140888141027e36c45688a771532293c4f8895d097e12a45678589091a04244564185830a285c6d085d6830b36846d841119b1a1c9200ac569002a04440f882c304d606140c88d4b063a0dfc4e04191822234d400a4185802a04442b481f1058609842b782d3030a0054088856903e20b0c13589c106aa0c741c38a4e830b0054088856903e2294a088c5670ad2061403381910222008c1ac837f063906460c88a1104a206445098a0f0356159c0c28cd1143a0d0c12a8a4f1a7a017451a4255802a159c2b481f507020b0c27d82490a02333a0c2c2551a8606145278355832224242e484bf1485061600a8d591a52094415c856f0ada159c2b481f5058609242e48135030a0c741c38439087613ec6c1843d078614045528ccf150d0c766a1831d0272051c526431d93be04f4502425584a206445078a130356064450f80150ace15a44d98a1103ea0b0c1248ccf1a3e14042e084fb09ee18f41c284890c1e27ac50e4251802a064429785230ad207b416182c7049209bc06a8d4313de283c0d6805f0b2e))) (q (ReplayFast.packedGroup 6 0x1941648b17058a1c3c0e4c06300ca07240e28b56858b0ab416282c90da6041c3628a550d8d2c5e15682c505921b4c0e1800d003a05ec35a81070e061b1452ac29105751b4e0e1800d003a05ec047819900c61a34343868b02ca1ad45d1829116ee071c62b46c380da0a3c3988c05011e00740cc81c3001a295415682c5059205ec361868d0d0e1a2c58b80f508b11b0e0e1800d003a2954156817b05920b142bc806d00ce1b0c36286c705762dc414887250d3e1ad2362c1c3001a0074156817b05920b14047819901de1b4c3528b170d891b0e0e1800d003a05ec62281070d6a3234361469f8d3e05940b586a88d3f1a7c0b386c88d871a8c0b286c2991b019c03183769843059c5cfc45f08f529561478731180a308452a869d16e31b1c5b1c1bd0e4d29565b9828f0e62301436a81c3011e0224266820d13770b0c16746c78d8e26ec08b8119173d26ee3638063165e04545b1470380c62dc408b8c328dab019c006801d0afa14fc28e86d513de132464689bb0d8a1c0c52a86a4991b003400e89ef0a7e1a2c343869714ab05940de8a549377018c0328107134626ec08d8a0896e7023c03382c302191a4e0318c4b0d261c14352806b03f2059c5b94c4b988a15fc34c4c4580c60194083806b0d6a2d5c0e28b5498432e4c048845908aa0fe421d4c1f80d6059c5a846a18d421a5a602c2b116462fd62c08712976f0d142604b1782ca1ad45d1829118962c5c0d58c569747314c5e6825318892e5e1a284189727006c006828901a52e361d7823116cf17a4315470f96aa072c60946b580c601945a88c03038e301224bc00d003a355214ac29504a62e345db811b1689101e24b8536852b018c0328bf31722046c5a9406d80da006c0708295080e1cc214ac01b01c201b414a469593de079a32cc4d903c90a56398828f1a8901b614a86950d6a01b432c46d18c7a11e232cc2b9011e022410686d080db1ad4373806d052a1a5434e82b90aee019c32c86d10e1a1afc36381bd0e4e1414263470d820e1c2a37fc16715711b462bd82ce8d8f018c0328b5517ea046c5c946b5852a1ad4360c57f0e591a5603686950d391ad62bd857700c61a9e10481e48d2b0a5404782c30d291a8608387028d2b0aec32cc57b1a2517be14482cc85e31604386429580360a54070840300da1bdc373829501ce03b4178808f058617ba2fbc5810afe1c3a2f7c1070bee0b341568c210d421b02178c01b052a038420186fe852b0a5438542bb80c60aec69d8ba302322d9a15dc06300ca0aea14ac45905290aee5cb8bfa852b006c07086b5148201b437382950d1a1b4408382f0852b006c0708a4101aa0a5414486f70b021bd436380b705761962178c06300ca307c5cc4295852a0ae416682ad0bde1a543488c8d05e11a560838c210bef018c0328bf916b2046c5ca45ef80ca1a5437a86c7020e02dc13b8b94852b151c10b85810d2a041c14a85f70bde096c13c86a6991b09e43434a3b8a7e28ea60fcbfd02362d7235ac08f05861ad438546ff8b021bfa35acd130036039403686e701c2003460f868d020e0abc15680d30d820e6c1dc86b50d4309ec35046b58d6a018c006801d00ca2d6460a806b039232343674c1f8dce01b434e810701ca344c03282ad18422fe409d8c1e991b301c1858182984309dc13c869e8def160434a46d58036003429f853d01a50bc61fa86f680db0bc44c3806d0dce0354031806505720ac459180d9016a031461085810da9308632c85810d8d19662a3821704ee08c432c825a8da31b441fa86d49647018c032842302611bde0328c21191a0a44649406d856201b2178c06300ca039406c406d8dce006c6a080e119e2044c031806501b204c405a80c501ca038c2148d450dda1c1c36d86f70d9601b413a86b080db0e5403380631aca179c31483b105de0bc438b87250e460d145c28b23191206f40364d458aa215926a0c06300ca039c06c4d3f8af60b4a69ec2ad05992e5e5cb811b16b534ee08a811716692dbe08c8b6e9a73154420385649a5707ac6824d1d808e020a687c0dd07360ee419783e89a0b05540cd4ced85c20e6c256831299a3123418d4ccf8afe2582662c45f08fd27c61af835d166d097e4f8831a84af095c287825e997f00ac1af806e996b12fc1a34671806e19c2658ccd107d6327e26884c4987b02c46864bd3809a009a5b5c46d0aae14da57cc207055e137c03b81e495df121c26d84dd010d2ba6281820095cb02bc0704adb84320ad41214ad78136020a56ac2bd04420a6a569c42900fa04d2568c387195d2b3e20f8458959b31d41268bd29573117423d4ab387260fbc1d74aab8bf61902552c64308f52a8622e8d1c851b0a3454ec0c504852a6e0668a998512090a54ac41f0af92a3e20f83b8951702a40874a87899a15f232ac4790c7e1952541c5e9045d29fe299848694f7086c6664a778c4a190c23c8511075929c6144824694db15641364a53860a290e1cd83bc94830e6c1dd4a3b855a15f251cc2ad048528c61858486945f33bc6b24a298ab203741364a2788ca130a50fc55901ba0ffc1f34a1d88d2119c0134a1b855215f250bc0cf0489285606383ba942708241674a1184121422507c213052d282e1ca841c940f29c424949fd808e02024fccdb515860b7c65c49f5863227c63e0805893df14fc29d818093cf) (q (ReplayFast.packedGroup 6 0x1b7e00086de969b0e1c21c419382a6064a5a3c2ef1989295652a8b6f17f92d1620f83ba964715242a28962963f02cc68649c18132270258ec46f004d2c5e16182a519991a561bf843889ef0acc34a409388460adc04944f589ea025427b4b0f8a4a147429585311a062c360f5819a960b12340c64ad3885204d2566c39507592a0e2bf872e94ab046c08a8b5c93bf014407e492d823601ba396c531077d1ca6155810a8e4f08dc390c5f709011c7e2ac8d0e812713642be40158126005238ec5310a4a0fa238dccfd046d1c5626f8cc68e1f137c03e837a8e1b05ac2404001800e00044fa470588ba11e2381c2af0e03082416946fd8716160c1c646fb89ba15f237bc2d713bd1bce335822e8ddf18e455c46eb842205a422e8ab90a962bd2374c2b715a51b8e0d581a718a91a5626e817514fe0902306c5750d2916762ce860d155d1b7e02e818c8caf195c30e46dd83e236a236cc3690daf0b7c1a846d59a060662369c2ab194d1b3e1d082e985d214da363c12115151b1620084508c6f191c31b46c3854a2b5233dc5e90cf6158235fc0530336007404b46bb8ad20a942be46b98736156429b46b788be11e235ac50d0a1e2e32357c42308a91a8e1408ada8d171194262465588be195426040c1843e0304122456389c611842604551856e137c03e81e489f30bec184802684ab003c12a43cd808e021a15dc06712590a4635986dd0e3e06240e486a3079a1a3c0d084d50122023c27c81c905761a8c345801d033201b400f855101ae0b0c2b186af0e4e0a442718c668d5f2f446408c7b18fa138c1e486fa852301941488acd0dfa2ee41e48c0e879b0f3434746a3811e00740cc81a109aa0abc0e4809100ce12e4392862d09f21a8c36c86af0e361ca4390827903121a966328c71097e31e2351c08f003a06642bf871d0db61ac439186cb0312138c13a8c788d43117c348c47b0c732a0c325462d80c613740ba81e688b710442b242bb83421354371857f0dca0aec2c186de8343068437342bb882a0724178806d011e006c00685650a4e0b0c07d82cd01fe15ec156833d0772034a0d0c6dd03420aec35f82f10d3a0724351808f0e16041c20a8565079a0b0c5b18065182a302c1258c16879b024404780670a4a153c34b42bb85761cc2129c2ad0481068615d8731039234e40d0424f82ce12020d0c1a10df909361268b4d06ba2d1a126c35f06c22f720d0c1a10562072404782c3059906861e186dd039201b4048808f003a019421a824d0a9e0684129824f0e16041c34e424d8392159420881c90d460f0c04884350dba01b4032824d0d221bd4379842f020e093e6118bbf049e3042126c06d03921b7431c86a30aca0fb41e18091086a0934129c713085e1c2a126c54d042e01b404780630d4a0f341298c77049a0b0c63f43cd872602240338065079a2efc5ea862d037a071c33386a117ae116c2c584ca84a7023c127825305863252352cb87169e093c5bf46a3811e1a2600e81988c730f0c0488435042e019435d86890d6e1ae40838395085e308c20d8bbf049a18e2347c4170ac90dde20a856485771b7435f8c0505761a740e4806d06ee1c2c37781070d450dde2bf80650d1e0ddc3828721020e06f460a82790d5d1a8e0478063003a019403581990d450dde033806309a20dda15dc6bf0b023014389842105751a8e5ac8b45049e2d4a15dc69d0e1a01b40478063003a01940cc82c30dde01ac15d469f8c520eb22ebc6290bad1a6621483768d2f132426584cd09f91a4e20283e68d1b2e845ca811716650726147873103921a3435f468f89ae3232346c57f0d171354396468788120ee2322c47b0bef18f42f244d5855e018c1048658892f084411841c983921b9a178c2b116450b262aa8354858b107c1fc8a40852b2e6c08b8b2a83930a3c398806d00c6019460281c9052a0b2416286870d8e2e4c21286a50d46041c0358b54858b00740e1800d1aaa0b140328c0305e212cc34942f180ca300c047801d03320b1c34742c5811e00740cc816505e2125c162813718710b1603181a7058a2c3458282c7163e2c3c12981170d19125e07782890d8e1a2a178c1c3011e0224031806516aa072c68d8c128593070c00e800d02fe0a54036828f0e62301404786b305920b0c38c816718a50b260e1801d001a05fc15c8497011e00740cc80650d1e300a14ac1c90aee01b41478731180a023c00e81990386022403381bd05920b1c14a858b098d0aee5a28b5304a62d6a14ac6d70d2e1a8414a8b93083e0bc214ac06300ca0a5415d42c9839215ec04789ba858b069c0d18b1c839301b41478731180a070c5b9801d0d860b140e482c909aa191436386f689ab13542fb4693989e1c0c34381f90d31135616281c905921b5426a8497186604e45e6468f97461c0c346449785121a7a164c1c3011e02240de82c90d261a3c10684968d2706f41784497892e1a3e26686d4892f019c39284970d1e134436a468f8d1e041c374449798961a4c38042c980ce003400e817f0e4a0bc20e4c2c50386003400e82c9037a125c0e48d550d69125e0e1808f0112018c006801d00ca083436a84d7099a135437586970d5a05fc60f871485930b14047801d0332070c044806700c601945aa8bbb1816306c24b8c030396304c163820d0daa305c26b8c1d04a60d7c36742c580c6) (ReplayFast.packedGroup 6 0x5ac13b892505da0ee41fd8872924b331411746d38c6217444a746398ffa2d1c318855d0442148410785d1192a314c40388810da605ac13b863911911ff62ae821b0ba235d2318c631124918fe66e82d28c6316045a38cf1168e109c22f855d0442083c2e882ab0c7e1f9c3fc87fd0a9a0e643188635153236a231fc2ab0ba21574107821b0442117c5a385351726109c0b5863f0c6a24e4627891f1936365c1a288d69727109c41388470a9a212c1cc86310c6a283454cc10319e515762ae89258ba235c22aec55d19e22a643618807189605ac492845f153221ce439890f124e22041cc86f2924b15746788c4b15321744402816b124a117c48683990d8621fc2a6821117292c762aa853708db11b458e4ad589ae0c041b8455d8ba235c45a38c4b15321744155845f17263254493855d100e0e540b586f315aa22025c9c45f168e312c54c85d105563254493839515aa22042a38b929b6f0fc44874c4b9532370442a4a998b022d1c67886c31896174454c82ab199a2194081891f141a18d44b3839908be375c4474c4b8ba224e254cca99189533d61fd8a4095330aac0678a98989716045a34c45868610625a3c5d11b86256c2e88b47129d2e5628b85e9045e09d43e34b478ba2205c5ca8dc70ba231141078521044235d46b88c4f02d6223c36988d7168e192c2f4822f04ea1f5a622cdc70ba235d40b58c451b66223a622c5d11272313c6e38d75172a370c1088c4b020605f43eb8275045e177c6228ce51b6d312e1558ccc988b1b4c515844f14c52e562e88c949727084413b85910ce61582379c21104ee1bca369c4d70da517462e88dc3127e17446e18af58b0612dc4ac45d1972a2e4c2e8467796ce0ec22e8c6c3188a174467a84b710aa312c62a8927072a117c4878807110223242a6816b04222bd45a345d1988a1b0c1558569085219dc6258c5508be249c1ca8cf518720a3c16981f7121e201c4408dd90a9a05ac10885d10a2e07442f48069046a02d409a4c45972a31126b3c16b1acd31165c986c319ea12dc2c18c39188a247447e8815111a05ac108845f0a9a0e4c6ed4ddd98262d1a662c5f7198916562ca86409bb322044878dd910a9376e2c88641173d01ee03d8ad29b7f36fc4a64b95884e2e526ecc3991baf08442a68630972b2e542938dd69acf359c3f14dd7818e10441dd467789ae19da6eac12d046d374e230854b09c637460c484929b9f0c046d0463786fe10d2174c38105d22b0a260c637098137361d88c130d6d372e0b58d58959b0bbc5668dc99826120234fc2ef0d3d371e10d8dc09b8b0f9c1f483830871370e25a8dba9b830a2454e4d77842205946bb4563868a158a6dfc4e3128936f61bf83529b7712cc6294db9850628a26d9c2831b6536de50588d7068a259a6d9c2bd05560b326d8c86f04ea1ed23ccc27b04ee1e6212cc2110a8e09626d7c229053536b60328ccc9113151c2a188889b57019414f4da98ffa28343fc4229844e08a4013413380ca018c0994da7812a023410648738a8a151c4394da1884e031c20783c09b3f05941174d9d85be0d5a689c1031a25366e021807e9437136450d477d82d61df26ccc043013601fa3cec27704f61e726cbc53d09ae365621286ba9b1b14cc14d463f8bc618fc11a8d8d08fd363e2aa85369b1b0bb405a83be9b17191411b47b382d605943d94a1189b2284234fc6b70d3e19226c1c57b084636060858ccc92070e4c4814d798b0224fa6bbc275045d1b4e2b486d29aeb34ec4324a7785de29da6b6c42108a135a617786b69acf05a43c14d6185de11e26afc2110a9616426acc211045d355e3b687789aab155419483e29aa713842844d4f808a021a347c2730d1d18e631c8b469a83084413b822e85d30b9c174477d82d21df2483c3f107ea241a1b2c06b06c934ee2c088548edb16043b64d1b8bd208d2689c2a5053b088415e829c9a1f01140404cef82d21f5a653c6490c9617a431482350a2a0ec264ac8ef1927160447f4c8d82d22ae2640c93d07de244263fc2ef19a931f61f8875c98f70ae4509c2af1425286e2b48a1a90cf023456142319aca08c4108886698cf1554254479f84ee09ec3cf45f98bf20a5a475c8eb0b0615fc47648eb91d6160447d4c5791fa15fc47f4c5591fa160c4774c53989e25342bf894e989f160c2c0896898972524622c58312c930e642a858310c530ce0098180984703741f24c1f8842115260bc3b1182718a43244c118746009a607c0af0215302e33a8cfd0c4a08c428a83ae96e3117c5b84c05874614da601c3810a111d863b080fe97fb081c0f44a0f941e33bc6ae4bdd8606121a187c30f17ab05dc2434a839abe259a395ca830e552f462bf8862979b218c5d1c57f10c9292e5d1843f0896292a5dfc51504612eee5d18afa97730fd41f78846974729242238afe8c1b15c4306471f87fe1c7a371c1ad0dc51ae629e86b89743107c3434a9d856a2a72496c03312591c3e214870e972b0a3c22d4a9b855a2a6a146c2b505192d8e10d8b62944f133c5134b0f89362c3a316c2b30c591a8e06286a297270a3c69c4b738ad22dca5c6c48d0dbd2e1e1bf8db496ff102422c4b7782d6073a5b8c16908f52dbe1fd83b887cb10141f24b63854e0a6a5aec1eb033d2d6e010800f03012d5e0aa819c831f00040c74b4f8a6a09ba3b0c7610201)))) (q (q (ReplayFast.packedGroup 6 0x20ec74780dd07c621b410885470bc2097412d818711d20ae463382cf070e337447545bb9d2214f42dd8e8d11dd17862f085ec8b27164c32845bb9d220fb405a800901f214e429e83df11be160446c400987da002473d8e848b6f14e429e853f0f5e237c13d883880130eac46d80090a7614e419b833d15b22b74225814b0b6e16ec305860706360e3c24485010971002608983ed016a002413980fb022a0cf46078a18801300241d588db067a2afc074813913e5236e19e8a3c80130fb428c851f0012236c5628a3701d23a4a562ce9100123a3c2258e9701d22b1274bc8db07da146428f8e93866e0fa246dc53b0a7a14fc3d788db02d220e2004ce911d26002274ac13913c13a4e19b833d1d2603a455f8ac51582112c1fb88b91a5a18ba749c3ed0a3214f428f83e911b2112c09c89fa801314ec29f8a37145603a401f89dd0302028c0a68337147e0cf451e80371c5e0b5c0044e9187da39ea3f8c1690fe13a3e29d853d0a7e239c3d881691075053e0a7818c9d1b0fb45258a450886112c57e4e8b86d20c4a3abc53b0a721d5c3b74e89865e2632743c5390a7e211c29c853d11be02dc3af4e858a7214f464a4e838ed602dc47647578a7614f43ab83f50ec93a0629085751b5a01b273fc78b016e1cd273ec38707c539ee2b984589c5b00dc7164e798a7a14fc3ae8843016e23621e3c3c9078e2bb2138c55704e10a5e10981bd052d39de1948c669ba3152c6e84de19ae6378273ac5fb0bbd076629e82b703b139ce0b4827504221a8236ac1f10da939c61738ac2815b02b40134e6f8086021a736c1f104c21b52735c21d048139a6212830b0771050e09f813702862f2200bc025003a005c00882ab1b5d399e1cd8e658ab203741f44e038846042a602c5770af60792520c03b1c05287e0728a408b2b0e6c50f4479872a117c1778479068a16525fcc04b07712e962358c0496b32e945ac811917f1398e21383be96df0e6c5b749e789d6279a730c5750ae604ba5d2c11b16b12e7608d811516a52e660aa826b141307c40cc49a7884a0f024d1c9a71412046c4d149a7823204544d34b6596ca2cb25c8cb3f1732045c5d24b659722045c5ce4b5996ca04545ac4e5f8f961e4c0b587808fcb05940b388588fb31f6441081650fc91f660b481670fb11a2634480969cbb0ab411e82d29cb7067c0cd82671a0539662bf87768daf0dfc36b4e579a520cb272ac02b00b5394e135826505a1394620f8b7e8c0b18142d4437d86fa0b9406b4e4f82fa0c7410c827f055a0124121468b899e1a2a088c4d9022139360f9819e9c970afc5b14e49816e125a723c0dd01fd39166ec8027017a090a719c2a7048937de14082191bee38ca721c0cd081e0ef256dc0cf15b539061bf835086b314fc1ac4e3f884a0dea71ecc0309da130a71dc57b077538e61568e349c6f0a0c1684e3584fe262a711c45f0c7a388c23d4e33850229b2004c611001138c60fe838d0c0e1772717c3c9117138b616b83ab05e538ae0b486ee9c5311ac70d4a15884e2852506c1071419389e2138cd89c4b190c55c8e2382c20782710c2a90535387e39684869c3b363470dc4d30989386617683409c2f129c2864e15830205fc709c2b31c230864707c281048530162668c04848f0ad41234ad5884a2b52187c4df061d28c626d8a309be30aa40f14377854e37c21bac553050e0dda1b9c3750aee0dca326c48d0c9a2c12706c03100b5382e01f8cf69c13081c10180969c0f190c2404d65816e35922d9c11d0b6635925a2c40d16892ff60398bfc86f3018c03383789c0b037c1374e038132020a700c2b113c537fe1ca83b09bfb0e7c6864dfb844a34326fcc437071133ce1d082ea96472c8c679417b82f637de0aa8d0086b308645b541cd837a07320e3c58f038e0d626fac5690556049a6f9c2ff073a0efa602c4eb098914be2aa8c04852707bc26241c78526071c2974683806a1a0a6f8c21b0485283e0de8a0e9bdf0d5c23382df090d23a63d8818911d137b610481e89bd707d4161485f90be1f826f4c4bf037d35266a4810c9bcf0b9c1a84a6d81ba34045368de583e2066a6edc121020113fe0fa84fe9207376c40b48e38ba2240c4714de3980636d2590c5571b8614da58ac02d00b51b8e5908b150dc631226f0c165036d377e0b28d5c90bf20b40de885e9bb7259c0de88b69bb3087410f80269b87088c6ec4b219b862c826ecc225004d14360f9819a875b14341d64dd78182091410e80269b8706c40d18b1a9a0315646804da991363574420469980fa1a62123c0c5048d2c8663486e3164102b605580ad0a6d250e3e38189128533ce2a18916824f108c2be40198032134c15b807d0852079c242837a8033119426984c9098a0e04033853b06a2006415b84d313f20afc14f80970ace080c0f281270af90afe15f80969977134c2b38423198d27e615b8073040e0792005c00b0032013c02a831306810d2e65d89f906963302662c3ed08b11c86390822e993715fc4464c4f8a8a2472625c54711192e560b581690f012e4e2118450968f19d42b04a99872a24da492c4231b0d21ce21184588ffb1574369c423032118e6046843a8ba30e541cc88de8abb15746e1893f0b021742318c3f311b517462ae85d11b86256a2aec5d11ae21b4c31c842708be18c42ae8221041e14d43fe88071102) (q (ReplayFast.packedGroup 6 0x295629d853f02aa0602253ce17094e009406b4a4588960e3a51fc3c9001128f602683129463010c06942df808e14ec29e82de945b0d744fb84bf1443186c30983469433012c06942df85be3a2a4fbc35d07192746031880103cd24f61c78d8900b523b600480798a7214f429f807911da0fbc1f9883e91db01e429c853f11da3a3a03cc53b0a7201e474783f1127a05a43e340798a7614e429e83ef07e601e24d1c3c9078a280a497c9f715d627441e3800891db0fc442948e99a56079a46fc533162d02c6058810e86cf0d9c36b48d9868a01ac5c5486d88c22eda379c5470de504ce06782b5084e04ca37cc06b17011bd603386848de31bc41f883f50df11bc637883f30de921461c983f1075d207e26d881e909f019c031806500d62e0c5aa8345020e1b82411ca551721207e212830b06f1206e1828b6e9003003400e818089830d1426084188fbb018c32c47b3925e131a3c7c0630f1e079214ac295171d1e665af8bf102322e6a3c7c063001a007426e818103bd04b609681cc8efb04645b046978122023c0338696853f0194152829e8ecf01941538a7a8e8b02fc06d83ff01f91cb6212830b0e5a28c239ec1ed012d1cd603387248e6713741888bd48b730aa46f885b783ce130e04d808084b711a40b78a30845b08b42db82730e8908b600484c3045a096c13b827b0b7202dc3df8273016a15cc2ba873d0e6a1cca3abc57505a5096e139857505a609cc29c853d04b6237c3a2c73d030d096e26180b7045a002405a85730aea14e43ab825b0ece09d439a87448ecf15cc2ba85390e6e1cd609a8735080a29923abc4c3045a09cc00480b50ae614ec2ba853f0e7a3a1c09a88d90a7228ac5328a630826113c486473d816a037420280fa8e6b14ec29f88d88b772a9c1978aa8898714e429f84c3108e16ec306c5731b0d130e26185b98aea09cc16944c3898615cc22a85ba898709cc00480b50b72130c08083d301ed130e1398575059a07b404e804f0a3a15c429f860d01ba03ac740897f0e9a0dfc58084c315ee2a7c25f882304f21e3a306c273016a03ec20185bb8a7214fc6ba45b98a7e212212bc257107d16761a684c28b2735f457443258a4215d42b880631b5a07940d0425b90f209d43de425785de20d20c3c5390a7a14fc0c38db1107d061e29e87990a7a14fc40d82790f0d052e2908575003a00340318dad0c1a0682052c32507d101e647881690f6900261f6857308b2052c2dd83ed016a002407c85390a7e01e406e8bb9108501e61f680b5001203e4740853f0b76052c0c3859d0a7a0eac02885730a7615d40528e8904ae096c09a86e900f21e2c42181b1064a0c847048313154d02962dd814b014a0fd42dc40a587da14fc29c814b001202d407c81010b76061c2ce8853108e1e4c2c980db034e06c4052844b146628b4101819f09121cf2052ca4515620294163873514411cf62258a3f1b221f0418d459d8a7614e429f859d07ea21643c981670fc1167629d853f092b1e2c42781670fb9061e0a580b507da0024080853b0a7214fc141818702fa25e4515802d1cf6016c53185a10896181c6b58852830f0fb42b9845907da02d400480f90202052c2dd8187092a16742dcc53f10a9167608983ed016a03e41d583f50b3a303c4d1459d8a7e14e43c981130a76164c2ce8a5f111601140c08aa702aa16e22cec53f0a721e4c089853b008e1134515888b030228cc0aa81ab1459164e4ba844b132912561d585390a7e125439e83f50e7d125674080b50ae615d409a8e610dd201cc03c859d15c9061e05a83ed001216ec1d580f90ae615d412b81870269095e29f814b07da02d400480f90b7614e412d881f10a6151c29d884f062a3a04080805101aa09cc2ba8e791cfe0c941948e0910a20b3c0c4845d057212542c9825684b714e429f8e8d07be2ee20c3c53b0a7a398437480790eae2b920a5c5bb07560fb405a800901f204042b9853b0aea14f405b88e91d02061c09a8e6115ca39ec12d814b0dd201cc03c859d0eaf0f7c3ab82dd06251d5e570813d147916e60d58a788b3b01441f6853b0a3215d429f851f07c6167452f898d15b207540c082cf154e05543a68a790bda2b8a2cec53b0aea14f42b8853f062600940c0886d058e07820a5c53b0a7e05f44bc8a2b14be298c197844b14c2052c2dc859c84b70fb407c8e61015e040412d87358a4215d414d8d0c84b705842ba8571058e096c0f0853b1d1a09763be880102ca1f1212dc2c702c214742ba85390ae21a540f084c90aba0b0c0fa850918a5061e47487b307da00242dd88ed030e39ec05b825b0a7e1d5c0b48e7e84b714e421e83f50eae05a439b41878a7202dc0c383f50ef1061e05b83ed04b6061c73d873484b714e473d876a830f0fb405a80f90422040429f8e81016e014406a82730a76147428c85750a3e151c2f0825b04ba0ae40c38189059e39ec436876702fa0ca46338e7d1c1123b62dd83ed0ae63a1c1fa84591cf123a605a83ed0012236e14181008f671ecc2dd48d983aa05f2436ca2b027629723d9c5390f660fd444747f18a2608ba3d9c3ed0ae6116444045ed83562e322ddc3ed016a002407c853902023a442dd85ed0a7a324a3bdc44b14551946328853b0a7a1fc43bd46518a7614f43d945ed80a20354139851d0a3215d429c853d0a7e147c37a88ed11b2) (ReplayFast.packedGroup 6 0x12940ad84a5070a1afa000cb310002007c59684a50b19007e21a8b03003e06b45758b32803f2cc4000805500ba007c59d80670406025a00fcb2f1662007c02e800100aa0d0c2ee8b3503da025c3558499093e132c5a184bf0d590176598828500032cbc59c801f0002017459643d98c9a2cca000cb39003e0f6459d89eb0c12184c0008053161e07ac3448c371b4a132c3618b4300ca12fc6c28b2702121b821ecc00100ce36945968b39003e017621a8b0313c61b7a000cb3912ee00045968b2900ba2d0c1c3813d1681017621a8b0313c610d45c68b02800300042bd857711d212845a1800104122cf427483d88003007c04a84351606162c1068b430a022cf4510805d00022c1459689b9165600bc02c85970b4234b430389eb071e2cec1bf8444944310d45818a21165a26e45174a21886a2c0c4f1c1ad144126e669589bd0956393a4bbc095086a2c0c4d0899f1372278c106850712ee28ec59981b3035a2cac596817d095634aa4f1c4351606278c0eb8a2f965606cc510ca2f1665278e4d0899f198d26e600f8b39086a2c0c4f18381167626e44f549e393c62cec1bf83d893c72ce400f843516062cf4000805d16862c1459689a1133e0d0c4f583890c161844274861d0b4214042838059071a15f4014802f13e22cac24281d30639007e4f18b2d003e14141028b43167a123459c805506660cbc59f8b37050a025c59780671442112c594428587060f6200fc01f041a080e0f68bd4803f12241018285167201545578b410706025c032801f164e035c1ef813f16490a1659e828507b1278e244858c93a700bc5c046cf9a06066a2dfcb55164910d65f88b3d086a2ca436a89a1133e04f409d813716822cd459383df07c22ce42df8b3b06fe274c1a88d0d05321b3a21acb29066e2ce459e85bf16762ca409e813716822c9c1bf89e30869001e59c8b2d000e2b465a1838707b32abc5a0415b82b62f4a16ec58d070626844cf8b3105ba035c1ef83d9164a066c286c1f1028a2cd216ec02505aa0b741728b37167614345978b43135b140c516458d8b1a2d7232bc9ad168116365c88b28840306ac2c6415d966e00c40d58ad10cae2cec2d0859f0bb606ac1be815d16820f7c6688b3515a208021a9c353144a2d5c59a826519a305145924cb188ca121a61bc1f309421afa4efc04f13bd1b5636a8bf196c22c92568c5010a061d3c5a146d5815e1b5254fc3df1791057621f815c879f2c0c21f832f166e38342d0815d8c0e0e2c1ad83ea82b72fc44d0899f07b22d040ad815d079e2cfc21f8b43165e0cbc59b8cb114432cec54f8ad1097e0b645104bf1804a035c1be8bc907062cec5a18b4106660cbc59f8b3713e210fc16c838b0c36184c1a384bf165d2f562ee8b3495ef06ac02c4ad1953e0e2a274c37f050a2cec4f5860f0c022cbc25f84e8850b122457b8b0315a22cb40f58d2b16ba1afc0cd820d16562cbc1c3837f029a0abc0e1802f16862cec47484bf09ba06fc25c85cd050a35446c98b3295a312242468ad116852bde5948af70b7e2cec1bf8da5148a2cb40f7848d16852f4e252819a97930e1406b4bb7856633ea5d9c4a10a190d4e1a98b2c972304e409d8b2504d62cd25c0cd2300b12d8609c8b2896bf018404f4b5587be2d0257bc06716762cf419b85bf16712ba6244850509f92916027809d012d278e60789e30556348246dc05711b526e63e0805e8317062c30fcd2300bd18661718bd28b7f187c59885bf0c3a04f409c813716822c9459389b9148a18624dcc5031686303c6908b4d0556278a30fc2db009e027419e89f10c3e2d0409d8139026e2cd45928b2701d6019459f874d11862d0c30e860b1b460c641e1848d15ca09ac596461f867a27c4223838b0c3a182c30f45bf8c16368c1e185bf027604e409b8b35164a2c9c57280e9049209ac5998b2d0352196e68f8b2e8c43022c04684fc8c3f368c1e583c5164a18660758b3e8bfb2cc40d8850303fa0714597443188620e3a2eec13b165117660038b2d02aa17f430c86210bba196c305838f0862122468281f1166a051459285d9033a099459945d9836a0802218c9eb06362cec21889b9168113961bf8e7086a72cf4003c48d0a0617b4581800703522ccc07a8b3f1652291430e861f0c16180418c831b09ca0b5416d83c509762cec5a0837f13a60d4a003c0070bb22ba2003c48d0c1616fc18c800716092abe09e8b2893a704e409b8b25164e02bc6078d0d05562b4a4dcc9b90cb617f430586190632028416b835b0dae2cda4dcc50309ca12ec4dc83190c1618741c7843d0d2926e616a8cc08dab2c9c09b8b28888b11145a0464d965204dc09e813b164e2d0459a8ae501d20f0c1ef8b03167219343058d51155d193657283db07c226844cf85d90c9a1b54596464d95ca0f7c5978b3901d22c0c1e183db07c2019402889a1133e19345a181f50e9a0b0c1638299166214dc0d582010a0226e2326c64d19a2000c4e9464d82a619340d58aeb966228be594813b058e2cd224eca2f1ac5101e24e84068d1b112c21f8c3687bb35d405b8d5687ab2d6434643cf87aa0f3c29b43d987b20f746814ae1978a10fc5e44ad9902e201c1fa87f4958b205c2c08806953f2a7c5d9836116792a7e1b1835d1675195e32b89f6947f29944f08a61147e270a53dc98d05be2642253c385094d))) (q (ReplayFast.packedGroup 6 0x3794168445b855e0b4a125cd2b01c6092a1dac3b519790a1e143855308b50dbe1b789fc9297054c1c08e1a91bb23744a5891b07de23ea596c13f027205145fd4b2b96562f2c09b8bc0965704fc09c8c0085470aa432f426784ce0a8a594cdbf128d02c614c80b0964f33fc2b0466d8a7a19b2056c2a5053500f6027803d01592c964f187951647059c0b487e2961f21241f8884081b3343406c4b058aee1162581cd7303752bae2bd8190955f103c0c740ab880a037407d8aaf00420e8c055835514d92ba61c0835095a3008c00980d2955f037407d8e47007a034a3a5c82f0e9602dc44d489787362a3a415c5330d7d09ae109826a8e93225c3a480b710552a965b3823491a7160c4694a958b02243a543c54d111d29fe05f80cb004d0d562aa835494e3133471e4a5385622ff2205c41f081522b620788ac897f108425f40d1856603420e3cd2f038d04461048110945f0ffc7334a29882639ea510c3fb14a5285e2ad8b22937313644dc49e7899a279a4f8c04f1c15278e1158d6693730abc6f649a78842064212cc27704b12686602817c933f012467b410983aa0422091c0a90246042a4bfc527169d198e21084db0cc525de0f8819e8da311741f886d091d313640ec465989b2082432c8dec8da31b4466a48db825607420dcc189037122b60658307077921ee0ca815e8817102c1dd47f188ba3742394c2ef0da231fa390c53d15291b4636886268e2b108422c41c5855e0712385c47b0bee1b3a384c937020e1dda271c96312d2138c4b34701850239140648cfa8df705940b388568dc310941dc46d588c6363a367c2130469175e1c985d715651afe136826f03e21b3a356c2ad0516090429485648d5711746b040f7948203da110c2bd044228a21a9c4cf196105ee06e8d1106a6370c0bd4667842e199a34ccdf71c71181601a82f30c0a01ba348c16b0c8633f4344c7f108f51a161438d388cff337402e46598cb205f232ec31f0d09196e2bf87d68caf156c629464d8a420a0c680462f84261c8230cc4a11c9918561268bda8bfb0a2412945ed85120dda1fbc3f70c5e34b418b45dd87d60d022ecc2ef1b99173621984568b7f0acc14487008b2728740ba818a8b1b02a4085436198820d845b64081808602022c5c1691b15148e2c088c88a1b1b0c45341c18aee15ec0e08a7f048913f629f8dd91a9214da1aac40506a913a626481e707021b6225fc5190a461c521ebc16907ae08da255c021001e05fa24cc4d30552079a16ec58105ba1582246c4d7194511f62b38a86888b13ac714443589de22b2218caa50b890f7e1568a7087b30ab471c80491c210f4615b812e85bb143c285892705ba24ac1e8884d0f8605a413d869087af17dc23e43d18a821514482854710f6150c49882dd0e121c2c1e7c0dd08060a5c0ca8e39079e0e8419583e8879f0a041a48353809200fc07e4349804e02f470a42dd8a8624c42558184852f08641408d00850b09ec3e1426b82d21a82133c7290535098e15282cc8497155c13642038af60b32100c2211bf507f629d86fa838b08241654119842605ac14b81bd16ee046411a41c185fe0c441db8dd6831f0c044d3418b89ba121a0aec2b5142d056e1f88c7e82a7134c26440d182e60344122414989be1a62084c09b008a020c654888a80bb0ac41674055855a3842029c2d91969007e27a84fd07021322003c21b1c6500065f8800101ba2ca421a86d5027a193432b4001800e007c59c86d501c2092421a8b030bba2cd41358263165a2ccc0d6805f0b2e34cc0c78001011a022c2468ae91685007e199801e800f001c598401f886a2c0c36a88db01c1001e21a800103ee027a000c007167210d45818001003e2cb40d58053164a051459a813f164e019402a814716821d345a18b3d0b260172029c0530002007c5968435160606ac36a80e1049201742cb8d330cb5017621a8b030002007c59681ab00bd014e0038b390652014c59a8b3d000e2ce421a8b030002007c59681ab00ba2c940a38b4107a22cfc02f832f02b9017659e80071672007c5968001086a2c0c1eb83df167e2d0421f83cf04022cec30e838b065e27c2029c007167205140a485be800f2cf4597801f165a10d4581800103561b7c24485ed16860c54003815300a62cd40fa8b61164a25fc0328067164e2cec16d84ff040212ec2e68615038204241a44053803e2cb40a984351606000400f8b2d0356062c0a28b25003e2cb4124824b07b1007e00f81f31686000459e8b2f011e10d458181c51656017402982851671014e21a8b0302b61224029859300b1014e5ab815500a610d458186d5005200c40138b3705f60c740c08353176d056e281815b03f9017621a8b030002007c59781c51656055459e808f00a61b544d0899f036a2ccc1428b3904ce080c251805c850b129455782dd1681099e21a8b03000206d4599801f062a0d04076850d1649071601781b1038a197402c420380a610d458186d51342267c0d881b516562ccc0aa8b5704ce017602684850cfe186200fcb3d000210d4581801f1672017424484a11686140c0ad81fd03622cac2ec84e683fb10d458180590052000c018802f06322cdc595860f090a05542ed817f038607f20adc5030b2e168469686070861017600081f7086a2c0c6828b2b005e06c402c859f0bb617f456886be803f) (q (ReplayFast.packedGroup 6 0x15fc4ac49e5872602dc55283ae93bf0ca451742818566086470982810b5a09023a6c2a91c390e861d0874c93b709cc381489787f2225a4c3c25d1ade261a279c3ed10e504c603e8429026113c627884f3012d10760de841c939301140c049ad84161422474c2110ddd17e629e8e26883b0d141cc81070bf210720e8c8e90a7a109c0e8495d92ba33320e8c2ab03a10efe1cd874c873f0acc1df823b073e0e740b9816d004d267e2138b7e92bb042c2c684ab000d240604d8084888f13846e8400b8016111a1c4c00b071122760058b3c8f33002c4cf475d801629fa0bdc00b02f51c0600587008cbb002c32e43cf80160f3a2c9c00b0b250d26005834888db002c236474d80162c720e0c00b038119fe005867e886b002c21a473d80161cf2397c00b16411cae0058a1c8e23002c6d746f180163822370c00b1c951b460058e44857f002c15f46558016376231fc00b1bad18560058dc28bdf002c31f4229801608a227cc00b09f11756005874c8b83002c66e45ad801616b22dec00b1955025e0058096804f002c013454f8016327229bc64f1ba1139e21182ab012611f43fe44e5863e386a24dca77168d02ce5cf80b30c9512561a28654874b36340a9436182d61bba1acc537063f002c18f431b8016018c5188027193a0c6617e86e085cf134414ac4211475099e26b866c84bb0ac4169424d816a015211dc23b04890576067815d0a6a398a125c1a312f9074623e855c80a32ebc58581a71751013e03581d08017013c39785810e22002c395404f851e0144027841701fd08ee29a83be801739444d384130966002a10ec0c506ed06a60d48b128403153c2b241d385de1b4208cc6410c9635342ea85e9023101b6207806c83330ab42f7406d953614d415680cd051233ec2e083bd13be0664036833d01f9066654d853505120ab40cc88ad1c8a0be45a04199843a2a6a0cbc25d0929045614a8799023604545a84143883e0e92084c57308a102ce2ea81cc80e3397402a403d80e2051c01e4053895e314a01ec24d01de0554597805306b60934273807101aa0cf401f8a5502aa128c256849b0302031411d89c1016604e402781091392019c59e803d195a10dc526403d80ce14dc173803c82130d7c1ae8b6881670d6c09c8a47187e310c29b836106fe379a029c05301660424599824c8213014c1268071007e05540848de5165a02a4100810f84ce3432084c0d502aa12b42508181018a163459540b380c201c406a833d007e29540aa804f1a5626f40f584b1095a12bc250820d0302070c0e981d5149e0c641b98b490211014e19b824d01de139c038833d007e29540aa804f032e12c425184ad095e126c18e8181017a031411d823f00a602cc4de824b057a043c2de81c301aa2cf40a189e5086e1c545a440b3847e03540aa831b03323454047809516c62cf421d80b302850c6e062848901aa0d6469a83190b1a139430a831b13d619941e48c988c2b04fc6148c2505b2185460c8c29135a3092272c60b0c3a04fc050861480a709340aa803f032e12b40c0823b018a02f418e849b09460cdc2738071067a295424484e11c52042c0a1813f185e30746158c2714460f2429b831b09ca1824616861300a5065e1268155032d185609c8bf68b7b1b0439844e781e20932221c50309cd09360aa8443049913f625a8c52888f32741df4443807e05542568e150886055401f84ad0302289427e40b381663432221c07101aa25721acc55706b10e2653f83bc86b30864140826c849b37945ab8b0d1c6d01c60aa807116ae2c347298071049a0a0c5ab424d92ba055403881979bca2c34598407180c20cfc19b833d007e05540278489094612c425684a1063a060415986151686065c70a80bd019a01c421683e5136609341ac8be914022f8c5ef83190cca2f9c305835d0c3a0e2a1acc94f085a0a0410c826d0d461bc438084430eba240415e8d0d113a025c083838913b60d62221c3f111dd0936216824d08862b82126c44717d101c65a1861502aa00fc256818109463854066831d0942126c25884af067e0cdc19e8a55009e01c4126806303aa2cf421b8b36849b055401f84ad063a06045a18281056609340eb82d28633019c18c424d9686055401f84ad03020c74159833d009e09341b9837b00ce15b418cc3590e0109360aa803f14aa0cf419b833f094612bc25884ad0936128418e81810c2a2d0c03882b3009e0934033870106b2159c5c38a04849b2d0c30a833d049a04262508155007e065c2588061095e0cdc0278319167a37e404b407184321a8c15981c3136632b429b85bd00e2075c0848e29197213941268b49994a2cfe2bf88d486331b0437640718566070c0388063180a1162038ccad087a1a8c244804f0e020b541ac8715138209340388bc5026e2ef2038cb3f07161874305831917b22d240388be0888f111c5e34b43807e055425681811a2a26f418e82b305120b2a5a0cc9d1c852cf61aa83a118212cde5f68beb17ae2cdc5f7461582aa00fc25681811732038c70a84fd937a2cf21acc2e706b102ce01180b309f90936126861516960d8c5f24b3f8b4e16a4305860706320e2c5f1844b1785050e06a81390286051c5ff47b987e20fd43dc4b3d85120b4259dc43b13652ce61c3843a966f140c46e4b358a060e3a599cd15166303bc1684b2f961a) (ReplayFast.packedGroup 6 0x156c43984ad11d6151c1fa8947124625041ca818908c22ca4503418b8a2e13a45a084dd0a7620946f785470ac219cc2f5818b149e2e4a0c5c52b021a062c15c833d04b216ac4bd82c70b1d13a628b8b4109ba0adc23284e906a52d065a08b938966195a5a0c51717d212cc4128d091aee19ec2ef83ed19ca2e4c2bf842d11aa23f44b28b41126d2fa628b84b30cae2f9626785670a76293a412c4b317d9145e41287a3104a145c5ed8be8904b145c13c8bdb04ee1e5235ac0b70d6a302c2b04517896615fc4468beb14ee2f6c2bf8863104a15fc4b2857f0eee151c72485e9042212b44b0893708c20e5428b4a99872a19da412cbdb15321e7e2bf8be50f3e09e44124b47867a0ce40808b4714312a662bf888d0afe0d4c1768beb17da2a6453b4677816e19dc7244a998eee02dc72485e70c522a641d84bed97b62f425f5c4b317d5236e46d85e48cf7151c33d8d76903309e440c4beb9ca2195a5f3cbe704f22fa613d882897cf1e5413b87a297cb1e7c3c84be3816e1d1a5f0c85504ee22025efc5b9008e12625edce3917b32f545ebc21b0bf92f5614482ad05a62f4e6b7819883a71f3c3db87ad03a61efa5a8c57f11fa126c59f495d91ea23cc4ae87b6941715fc45a43598ace0d624aec6ff0fe9254e0838b50922b011403f48f18e6e1eac0358780918b15fc46248a5919624a41a28952913302f4064802688eb086c153895c87bf330c23a42b5914a22641f7889e843f0ad46e080c505120f7c10f82d301b2075602281d48e4b282c1a18724900b1fcc3fc83ef10091a7e1c983ef0d3d221e0ce8b571cd514de22f8e250a6d1ec664088f08f530c0c1a94241851209023b5c76b10f21524443476b8a96153448a43bb87761f1c3de83ef0f691d7e2c087c50f52126c3d847598ed61d641f7875e91a712ac18f48c791a6231a590cd4d16412aae55589528543086c0038bcb0542048424c4bcb8b72010c24c4bc7886a13125e2c91907e223e2249c45d09252d865b08370975313445d44bc389ae2f061808e3e96970bbc60b8d60955722a40de880c892311742488aab08f523de47b8b4b11312efe5208134972f2e5c4a24bbd85ca13222dbc5b703c11b9635e81bd0dc92ebe37a8435063d05062b381409753159c3364b9d97ea1cc2566c93911ae256c56688fe9733148c46b4b97926210bc48b4b91929e24e4217891e959f0fe45674b09869e1c9218ec31d052d2c1e14482d2872f2a6c3eb432d826e04e41968d43072d14be6848816874310cc2e0423b8a5e0e8401341a3960e068c58441c1838208ea5c5c3b90aee121a0f8c1f11cb52e0e71c85b105852e066ce810d1a5e34646874b7f8ece06825bbc88b05a50a463b3829096db107c6634b6b8f721f5a00fc01f09890c7e26284c700ce0c7a145c2ad05160b4a5b4c1ab0b3506d61448b68835b06d40d981ad188d2da615682d296cf160c4404b6582ce02ca5a5c1bd0fe5025604a82c28e5b019c1b9425b85a635bc166400b8e5a207c185842509b637cc1bd80450016096c03f808d1586335a1a5c34b1ad91cbe5b5846d0e5d274605b8236908714441d8483b80c6079a41cc4d913a11fee1ca8d5e8cc71fd41f887fa8c7f23cc1f88912862315ec2bc8e1e847737cc11d83110c7d0df626d8413095a0c0c3318cb906fa356c1a044f7908620e41f9883a8613031c1548dad16961d72120c1750c5a0acc27b824105f60c2432a430d903e096c1868e6896c30df41a04b5585522d2a5a7c1610d412d2e11386b78b1a333224ac2ef092903060ba830501810e9e1d386b6950f05a46ac4667845e143c2b0459396ba39342844127872a199a068c53f024d030615980c10b26062c29980d0935b135c4d645558a8a2a1a1dacd7912b50576099815c85cf159c17343a585520e92170c2e1076913a627484c4879f15541e743498692060246fc27b0b151d560fa88de8e7b018c39e46e18ece1b822dcc4d30b71164e31685928e2336ac38847538eaa0fd41f9875296570b8c025c04b06252b5e2ad8c5707e224721e8c0c7084e0f420aec0cf02ba398c0bc8b2a83ab075456b4b49923a0e6449b478b8f160fd43c3484387ea0fc442148758a8a151c43a4b478202029c07f41d18ad207425a2c3fb14852d0e67588511209220e2a385431105239e47383f51b6d241e1058b5e8efb2d945ce877d17e50f0648383c090ef150c43b4b41872a2e5a59ec8f507ea251259bc21b12b902c60588a8b04852cce44083f510e12cc6045808d058619fa597c51108fd21de2a2854710ed03f607e81e0965b0afc1674b2b82e2153a590c217037a338a58ec4df0cd92c4e1a28b8a8e131c2445a43bf8a7a0efa585c1bd00d62e0a570c40d0e292b6e2ad8c94954b16044404a9b8b021f22024c045009204d253fc5e9177d29de2ad8c56949f108c66c4a4d8432033470747b98afe1f521ddc7b90775049e15a812691df153c3ae8b44814b101405248e791de0fcc470475598fa1d5207ecd0f03c9010602080fc8e0305c4380465988c21302273c56909cd004e012801302fd18c63b8880f00d623320e3c2af0cb1005600a81c6878318c447343bb8f5e0fcc3d842fd884a0c341dd83b905fa1d72186c425073a153c3ae830d0781291e0f089c903c928ee5fc83ba944709fc56d4a1d8de20b3a131c2bd04c5281631c89b29403))))) (q (q (q (ReplayFast.packedGroup 6 0x38e4032827312f61c0c20989b30c721e5404287e3161e2c8c0d08b788bbb27044fe83408b732f4c583446f8f3a11ba24cc8190f0911be3c6827910411156032827317ce16c45ea43f98d6609ec366421f9b8e087a1d6c275150d0e060d586de863711bc4124319873a0c62178c04306350b6616c8a2c82b7148c0ad8a9a80cb01941c041c582d2156c31782130d4235c20adc55b0b02314c6b88e73038a2202032c3f9133e0fe403282f10afe056c3ea42f185e20fe424c845500ca056c59f85b914150bc61fc849905e217743d687b70fa635a432486290759177624c82f108aa019408885dc87f31264178845500ca0fe433b86970f4e1ee439c82af09b226e439089c11cae041c3e1469788aa0194178849907f219dc2ad81690222282c10986a1150519de20f853d14361ee420f853d143617762ad857f150639cc361888c87f31264178845500ca1a5c0b486770bba0fe42e282130d4223e234bc7ad0e721edc3e980b71ad2176453f864a8bbb19dc2ee81690ab619ee2e28c568cef1d4445d88d1016e117c46f45dd82d2171447c8e73038a21c22e2c22b05de120432585e91ab217145f182368a47148c54d85dd0c5d0bc617883818ab60e04629462f8b02229a2eec55b02d218bc1778c9485e3126422a806507ea0bc40888a0b167e1ee42dcc55b02d218bc1778c5687f308ac3d3874b113605a4177872685e3019417883f88933062c500838182220192178c2f1197614741c0415382a6252c1a841c585060af40e243f99be216e45ef8bcb093200ec1fc445588aa0194157828903322c1c0f68b828703134c5298df10932252c39e838088ab115403243f58a7a0fd222ac55b02222f321d2c08b13750e061d2874d07021bc21fcc4130202177416383a487eb159c2698b6c82b7108c17884d91426115452985d5142101961fc83f500ca278c0ad85810cee192c2f48d5d0a1919de2c0855b18a6278c55c850f895e25121fcc0651c72156c6ba815b8316019471c83f51ca2056a1eac85d0afe12bc431415b82b6278c1fc83d5167e13cc32585e91aba36cc44a44f3957212bc46743d587f2056c4f183d515b61604177862f1b66229a1eac3f902b6278c33b86910cea0f5432585e9045e143c27985608cef1fd4177862f1b661fb21fcc15b07f222ec3a886b507e225ec45f43f993c60fe42e285e50c7a0f5624083d505de1eda2e2cd5d046e1b0c3a543d5849e0bbc1ea895c87f31fd439d82ef016e1c9a0adc79510821f8c41b82ef0b02093c42a86490c52056c424897b075b13cc17783ad09350fd60c583f50ab61b4c1da43f58316019471c83f50ab60ed4318880f1c72216c3e6816507f214461418b7487f30fe404243f58ee2216c47986b512f618fa0cbc53d0736156406e8a2f115a1afc190861480cb2f640cb8a9b031601940cb8d790b02156c42a888118a639cc5d28948853f05a43ef419797b20a7c0c58e510f6e1e0c3e687ad0f461e5417781970bee1c3214fce510da62f64032818b03760a7c1ea82ef095e2cfa1eac55b095e315a14fc18b03760a7c59184810c9617a4257855b0afe2f346e5888c853f1cec3f487ef0fc61fd405b82ef11be144433b41bb8afe12bc4ac40f985de1202032c0f900ca062c0368d790373156c2c08aa51aea25144f188e883431d040358836822b2eac7378b7481f33944032cbd900ca062c07c80651112062c08a875e832f1e0c3e68dcb0f290456032855b0b022a946ba867b100d03e61fa8d7901f21e2c59e89e3157103e659e8b2315710196369818b00ca15fc446881510c61f544ac89610df623a2032c18b022a065c0c8857713660fb4032863f0cc62c3c0e981670d22171421d8387070614241a0805703ee06ea032c9b3086603e448085c100ca003400d81a1053e034c16383d50d3903e64d98433032215ec2bb8509059e13fc0fa82c301f2019434b4197822a062c0cb81910aee26cc209870516760e1c1c18509068207dc02b81b88e0b074c3e641b99112158433c85c703761f640dc8b2312a11a5e3aa8696832f100c08a8191136615dc2bd8433032e170407c82cf1bd614220cbc065001a006c03180d310461a7207cc9b3086606442bb84030b82065c2848061013e0d047378321153e03e20cbc2a50b822cb208acbd9022a062c1768889032e156c2b086750e0a0ed208ac18b04aa0bb4369819114320f34701818b15322b644f1811509021dcc3ad87630e8e190422e87fa95b31d043f1879502ce0452382c6430e0a12044f1885c95332214495877111e62a6442d4197832e0fd62ad864b0bd22ccc56c8d751b960ed20cbc19707ea25720cbc197090224fa5a0ca2f094a3402415c53b07360ffc06e830510562e2a594c0430b6d0e261cd83ff0711062e0c5887b8da62e4a415c5310a5620aa0c5cb931ca2062c43d84b317b625ec56bc57f15ad281e502820c90f739445ed84b311d621ea4bdc283015525066708d3081ef109c1588283018e04bc09a8d2101ed21ee2ad887a91d7156c5e6827b0f7121ee2bf8bcd18ae1ad43bb43f9883e115422c83f90c712096111887a8f3f3944629467387360ffc2ac80dd1b89163e0788bbe8a2f0ac469844e98506391a0c5cbdb031612cc3cf418b831612cc64d418b89661ee42ad85170966062c4cf8c52831715fc27484b303160fb428b88250422) (q (ReplayFast.packedGroup 6 0x253c40b8477116e02cc6b884cd086a131c1bf834d159a110406440f78e0603da020c29f035e003413987030082253a193cd5b16c101065ca8d570082324c05b86c3095e0c9a020cb9508ee05f4020840f172210dc0648c62853f06bc62941b3882e33e20d7c5530d1d06b61d387d4835306a414f877e8353059c0b58790834b06940d681a9162106960d781a503662c621d3c5830f910dde083884a864f22dc1938962869f089470243498af20b4a08cc81712ce1de44328119116d0bae2688bbd069e0baa195cddd076104660b58118864f1174385407b856201ea191c853177220fa15fc8d705de23fa140c42506e103263468c60801b11dc0648281001a00740bf8e3907f10a06064847704e60a0402a8e39055a0f6403680b5017a058400983491c9e05643618297057e066416989a708260b040fb8459140e15dc5028baf0abe0c9c19187f4864f2d0c313863d09020bbc2794323913602cc47c42bf8502032423b8e391c9e0a5c02a806d0d861a8c2af8161016a156c2c0892718a632543b688a7020e0e5467586270c4618f46728ab9083612bc5cb4281850211dc064862f02fa269c04242818da618ba07bc6c31b9e03da0ebc0dd06aa22740ca897e832f137c0eb80848287018c0f240ff807a391a064c2bf04e6032406e8403028638e414b803d01fd050e15f80c908060abc2ad847704e60b4c439820912f6277c25c40c9857e156c23b8273028616fc360809f8b7e12e42ab8413134e0acc1698bb7017a03340648e35043214fc140846d08b21bc4191856d13662cac1c3809f007a12a20a1c2bf0ab611dc13982af05a6082425c8557134e1b4c209808516b6071c4008e5108b21bc45a3856d0ae6050c4f8809e808303741ff8a2f032e2d0419582230c2a0e243ae8040832f065c2b6871e857f276c32b4247867a04020adc15b043d07160938075043e11dc093815b00e905ce19984a882b70ac40628289048e01ec37489a880eb2f9c03a40c38a9e0d6204fc4b9064e0d02046c1c70f3101d6093815b00ea156c0b98c530412154203ac173024e01d42ae855b153607146ba407b818601ea03ac55b02e6314c0ad8127074e134466d86f505620ddc15f808d00ea082c04f85ef01de2b4a15fc6f509a20afc21a859c86ef01741058376874f049c0ad84d119b61bd459881d286ef134466d86f5086a167433f41738da6049a0adc15b0ab6314c0b983ed10e6049a0b9c15b0ab605cc62941c7804a30ca0b9c47702da056c0b9857f0b8a312c1fa8b5082e72f440adc12708ee056c29e842700ca05b45ad8a1b1a1a0f420adc17306ee071c0ad8d3a838f05cc104812700ba11dc1588839038e01cc50885d50d5d0dde23b8127056205cc41c820900ca01741bb83a7142213b415f85231a750e9e26c89f886ef2d6c2b382b1107208242118093009214744f78a71004a0d4432e417388ee05b60be8064824f049c0b689a702e609e454d417382e605b2161c2a706ed06864d38c52824f05b4093854702e7269c552412782da0b0c26f81a1055a156c33d858118a62a943e489270412284427084af128a117429b87f11ae2193c5d48173192a049c4534173942213b426a817316c50b0e0d084770cf60b0c2c0876d154a201c3e484751842249c4538b210c810b0e33d816d0ab616046b88c53154a12bc40387c9128a13440b3845d0dfe06242188641036e17ec0fb8d530fe106860d082c3074e16045528e730f910e9e69d82c382da2b8433d81a10ab60e9c64a869705861db21d3c67b1a750b0e108854708be392435a85e50bbe18f41d38590837315fc3a141a182da156c0dc84df03421094161877509de365c54144ef8a7a22cc66385f5020e24d2161c1a1037205b41578ba8834306e427781a1139a05b421088f90eea331435a41a18d0e05b416186970ab6160464a81a1124e0e5425787c90dd62cf234bc74716661ad443844ef837221845e8816d0ab635d4161c4d5055e108423e8a110a42147427783d50586284a0dcc1b90d0f19ec32b41b9837219ee4d3816c837312bc0dc4455855e137c1048e2287ab38844a5817395f20afa0b6c47702da1a1c59f416d87aa1a5c0b682790cf61ee20b6c16d00da0f520b6c57f07aa0ab42ad808502c211540b681730b7e1b043bb8c5705122c1c17786d11116120449b80230c920e5431483b102162d6222ac45507a91a5e3438c9a86ef0ddc10d86b68d0f0f5433dc5bf08ab11d45ea44458b0223121eac3d5088a2cfa1eac44508aa0f5208cc119173d0f5633d83d5088a02140b0886b04221a84468467b810a19ec2758a1102f919ee222845507aa1114042816110d6084437788ce888b2f9c042855b07aa111462981610b022a9410884478dde143a222c085088a05f41fa84470b8b15fc2ad87b9111a39cc541444782fa0fd4157841f04121364390852d17021a1a222c08502c2156c0be867b0b8a21c43db82111ce61bbc47c844511e90f561ea808502c2156c22e8ab90c8217ec0be8bcd041213642848829088e1e5233bc42d1365126659481e687630bbc1d84455893209ec13b8796810b019404284551c7218be69d827b1535074e2668bc68343156c2c08d57192a2f8435a408580ca115471c88eb00ca062c728808504f61f3422a80651ca2021413d8e3912f612bc0e9408588aa38e40c5885b08aa) (ReplayFast.packedGroup 6 0xc5c58d802b065a31cc02d85990b4a079c63685510a95079e18b8b1b0056016c2cc85a518e60d8c341892d03cd0c5e04c8b7b18760c5c089811b022e04b45d8431781322dec639831718da0d8c0a48c751876112c34185a90c0e0e2a18bc317066231ba18bc09916f6052463a832d18e60cec636855118e630ec04c8b7b029231d4461861d0c36182c2d2892d1762113c00183170792038c5e7444f81322dec2a58c3a867730ec04c8b7b18e60d8c461861d0c16180c7178e2d179e038c5d84149865a0ccc637852316f6113c19d8c6d18e60d8c61d809d18d2121c63c81490141121e6398363169a18e421e83c3071632cc45c433b8676113a0a4c61b0b4a0522227c32d0a4630ec5bd8b1b18e6121c30e854718da113c1c5855186b60d7c2a7c6d718e1113e2278c728a9724b40f3806e8a8f0d8c37e43d387a614ae09c8bce8a470cb419984fd067231b227ecc3b013631a404c8b1b18e631bc01886f700b612242cb85a10c0e13f4280850318f21d3c28dc13b18d513f66398d2d11720f0c4fb838f18e210f431b44f3826e3032278c13d187511be639838f166a140463c849f0c410cb661d830f827a31da0f3c131176103ae0758bce829324b40788bb08263044c08b812d8b1a3032054c12d1ab901d6006807508dd005608680151a2a289400685aa80f714ac187856f00f6137409881e715de0cf405441318ada1374242837b00f6222c694856f1a9602a407482d281530cb428d407b80f61214387407b82920adc26e86e9026202a403d872b17b905260338148873f35942ef8ce50e4903f614980fc819f109c067839e89df07e46bb816511b513b623f86291085131e13f870289872e1c35742bb857613c2258c54b111d07ce25081f31a09121e6a88e54857f02dc15f444184f62072218c27504f2211a13bc7bd04ee1e221eac3d51cbd0f465ca83d087ab0f443f28b950fc10f463e587e510190a8e232830f161208a41ea422783f206246f08d7682231334152820902220a8c5238b5b038e01140ac82270cba252c1ea8350871b1d4c3ac42e386c616a430385a70c06182c16b8665071a0bd4244850108ee12e2053c0a705c61e620d2c1a50dc50ba617488ae87670e4c550415d860a05721bec1670f410dd60b58932847f14ec11f434f9ba639d424b42e186ba0e2a14fc393169509462a783bc847f136c65141b38e2a39ba0bdc4cf07f103fe1d982e1068102f61c38250808339643bc400d801a086413985fd07a2104c02080ff052d01061e8804101222cea04fc6e50e45003604f84b30019027e020809f06ea23ac398409f98a612d4006c041001a1b24354827b03661c5a020c09f008209cc0eb409f817a12bc05e84ad008209cc05e84b1001a0ed425882ad013e0df205ec0410d4602f4259804103660a7c1a7823f017a09cc0bd8c5306fb066416982c1140d0d3e71c8040853f01041398219147105ee1598175131502f6020800d04e60f641568055036601b405e829f134e0b4c0cc841303da116426182bd016215dc50289b3012e17541bf831f097216fc0bd863112aa24ac466863f162505ee3b788a912522294555810718350466206837d17410106139817b008210c4209845707060d3c15782d3040e269c36985dd059a1b0c15c87031ca20dd4220816111d62f343bc88b70232315a1a7c04106ea00341a7446d8e06314a220c4dd03cd01060bd82730e0613f40204431855e1bc4169440d89ba11a40b7848686fb14c4399854e80830104139870302f50d3e218895a85ff15641a7420d883e1034477854f05fe0ee20bdc3d101ee05ec1e882730da6269c042817d09661b4c4d3820c82f70f443698441095a1104139837d0ab205ec4bd437d888212cc1e8827306fa083620980c908da131c10682c115d60b32263c413128111b60458a0716bd0df61e8837d088103de201887301ed11061e8817d001a09cc1ba8859101a1f2c0b286d3134e104c131876f0192232c454806b1a4e254c49440c99ab603221e8c3d109660a7a218c7cd04f6216a1fcc465003d05ee41583ff02f50f460d98c52853f06cc00683b484fb140462941af8ee2216c05b88f28083003449f858312b10036020800d035e1cc2020c04108ee0a7c13e8e39079f0f3c6fb427d80820a7c0d7822b001a11dc139824904fa17cc04f82ad160e06640f6843d140e14042c243738a0e12e214fc04104e6075c14f82730e060104351800d035e38e423b83d9053e09cc156805516ee241c0bf815900da02d429f87d7102e32545c888e312720dcc21588d708fa11e46b8437389ae2f1c6b88c211b9a19041768ce5188a0dca0ebc3d903ae1a621d3c34903c901060d78041001a1cc2064ce6f0201010602086d3035e0034064873f00821e4c23b82730d86269c41683a71ca21c0c12b817d0fc2349c5a3884b02ce041c60443a7835e03245e642bf994e1202064c0410d8606bc006827301920abc3818e51059a22dc3eb8c57057205a408c86d30ef1046605b86cf0bbe35346b181071271032602081af001a09cc36980c901ef39444bd40c981921b0c0c889b30aee15ec16982cd0c7208142ea809706fe131c08c40c9972a1b0c45b87d7102e1de47288c57016e1b3c2f2863d049e269c15f4041835e35d414f81af001a11dc13980410a2e1c0c361820b0b8205f407b8b9503ee))) (q (ReplayFast.packedGroup 6 0x108410189c112ee1df2133c4b70aca14a405a8a3919f220a4293888d04ce1d1c05b887108162d9a133c0b5031f0ac42b285291a8a33e466f82d301f607b45728b16818f175416740b38166394403f40b3818e18fc03f80b3031e0fc41f681c5001a1b0c4398bc5134e02140b08b9f0c9617a46d440b3978a01fc13381c50d860fb443989a7010a05840da81f7031e0fc444d8ad7016608243314267818e18fa0c7c0c70c7e01fc0c789a707da21cc0428161038a015405a891911c222fc19583951209063e48c80c70c7e01fc1f681c5001a1b0c43988a1161e084c4d38368825306d40cc81ed140d031e2598ad680ff239c06381c5025235e2005c4250632002c18584db019601fa094ca9507e615fc259894c818f15fc2c0818f07da031c4a685f10a5a0c0418c842515aa135c1338bc3158612bc5b081291805031e2ad8d710d86160419382e1001a063c05a80c7010a058411b85e50c7a2e7c2bf88a7053212cc3b2813b12410a663b4813b1245063e36183ed031e0a642c088a706de0cc4193858901090cc6193858105c2084c2bf855b12161da44a3892310062abc20e833086df16042bf894d06db0a0c3814369969e021214cc3ed053228521b3c1650fed0a6621382b105310c9e03688e6834712bc193405180a2068c0d881ab174d0d8e0c4833486bf013433e434b838a21fa07ec4651c360fe431080fc82672e7c43040cf8266033a1a3c00d088221e219dc45d075a05a43224335910e000a113c275044d0466182811883a71bd40e94331888a231a196c53d16d9006e144801a8263150c098422185060882191c62d16fd0c5e43b876a830f00340c3430f89ae0d2a179c94310fd0b8661c8d3b096e214a16cc4f5192104ee08385b30276127216ac1f902ca2c0c6cf42999bfa04ba134c27500062d744bb82d0836f0b3c16681f704e606da10ac2370d9e003443441fd8d8607120eacd1503c1058e0068be682a303d422941499672142209fc545164d04c62a4891e8087041c1cf400780860114003412d8a761b52092cb250f9a203c0b2885a82430f5452c411b9386002453240f18aea0b3a075c00d111d02ee31a872481731ea40c5407f86f601fc4338280815f038407d40a7992a12dc62a40a38f12059c3ed40938842108c04240898f021f443d283d5141e1e4a023c8530f8e09d443f403788b2314a01ac5430961006e011801b0042195444c8a3880670abc0fe4003800630ea002c38709fd000e09e851b012631d463b800518e2000c5d8808918e600cc2258b7b00c6175463c8037163600b401a805b127a31b42cb85a10a06011c25e860718d2029c04181d503863194624809b82a237a201bc03316f6024c63a8c7318ee00146388003176200dc637833d18da0d74051835d1c5900de04480630baa31e40028c710706025c0f68c6518d2140c16c8036812731dc20983d3086d001661d800506fe0c3a037c00f0215001661d8005065a0f4c21d832c807727040498a40806f0cc46364005987613cc04d800516f6303c6ed800516f613c463b8c0f1876049469080af06fe1b64636808900ce31cc63a803b00de0d6c1b6803719821c442ea831e806f000c5d883ab006e0b5417980a38c061874461406f800a2dec01d8c7518e613c463b8c3b089602bc1bf86d918da000c5d883ab00ce290472083eb1b6a0b5463784e507ee0f0c59c400580062ec40028c3a8067000c5d88005823600cc19e800480672c6c61d8c7300de00166398c6d0d06169c2d789731636000c5d88033024231d400283a9014602e407886830b4e180c30585a306c60b5c45c866505ea161c2a48163042a2a82051c0031762028c07540058d06169c2d780330292001405d41218d06169c2d783ab0ce200140a440f1866a31ba01ace0d1b120b82001c00318da00d45e78c7301c603c458d4035806a04fc09640038676000c134812118e20d9c22b412182422c6c071809a824300d4044826906de2dec72a85a10c0e31cc001843d024204c41c54269867611640014121806a31cc0448081000610f405340f1806a000c21e83171c1a36241c54035806a2dec09084f31875029e1ad838a806b044c01a8c6d014e2c6c61d8c7300df01bc18740a7800603c44394035814e2f3c0898299006a25c413441e789ee0c8a001cc73067631d40f3800282630d7c5bd40039876000c071852a800731cc61d84f118ee0f246368b1b07b6000c5bd813100dd000e044806301020d6c1b48c710716187430d8d510c26016c00183470d4a175428d43db963631cc61d84f118ee0f24636811300de2dec09084f280df00ac72a85990b4a01bc65f835b0a9d0f261968c3b05da0cec09c8bcf01c60d041c18cc88677039c04d431781120d6c1b1808116f50a661b18c7284d3038c58d41e7889630ea046c801011905261b186048137029c5e740898136022461d80a7179e09a409b8c0d0532345a053c1391875026e28d8c3a811330ec28d83c903ce2dec19d8c6d008e052463a8317163630ec639844b013631a41968a7314ea022402d893d0b421404281860718f20e2c3a7835b19da101a044c3c9067631b461d831716360cb40448a7314ea00b40178bb1189204e45e783e107b6029a1e4c63906590cee0a48c75062e2c6c0f38b7b187631cc225809b18d20cb427e8e0d0b42181c23741e79876) (q (ReplayFast.packedGroup 6 0x142c322408f838a35e2040c2c1012d01ce033808f01221eca013c377105900961fd8909044a0abc1cd8cf1004e225c5b78b451c8615dc012810102be050c0398389081a2d542bb82af010226841d28d0e81030abc0f483a5010101ce2bb82af064202640e381e900e617720afc3fb004e225c07d820918a504061f58b870682038c1f24025804e2424012815f09660e6c72182af16de15dc1048a46804b0094080415f804e0abc1cd88ad16de390c0c0857719e224241c4815f095a03f20afc0270736390c0e3815e8303007439a822282bf009c119410189a611cc113402780da009c17c8305073622b4678890909a60abc2db80db89a606040ac8226804f0fec01380fb01b6107c08040db855e089401380db02be1b142198a1c82bf009c1fd80fb0203284c62940db82020b32013ccf11212089401381df07f60cbc01380db019a33c44848085060a0894157815f003a023c04888391b5a13ec29980fb14121ac463389630db61c5c19d86ca82bf02fc1db83fb05f20c141cd88ad19e2090c4848225055e1d7411483bf0b6e057c50f85c906e60d220afc71d12ee057a06dc39b115a33c448482af045e33d2013c2f9060a0e6c4568cf112120894157833d01b6099c1628cf50872091c04880950e8a009a133c0db060a0e6c4568cf1044a099c04a8e510871099e0668b550301036e1fd832f05f233c44848225055e0e6c1f283e30a52036c07283091a2e35bc4fe83a681b7036c17c8305073622b46788909044a0abc67a82671a2e35bc4fe806d1341099e6d68027835a009a123cccb13fa01b416389a083bf345c6b789fd03bd090e1fd8909044a0abc1cd856b0ada2dbc51d8cf10b6e159c6ce810d0ad235bc5c042258b2a28bc1c183ff01ba090c0968225011a15641cd853d06aa0c841ef856d1579090e517832f046724241ff8cf1055e0e6c52183b9019608be2bb85b6825b04b41cd855914420c141fd8ba101ca3712096c225045e1ae4234839b025908be2b6881a844b086407b8672844715dc0c0883a811b02341118225045e08cc033802705ca28ba119c08d09a614cc264422f819628bc1978a2f0666290a113c4c515d2132206fc22f05c1023604685670d72119423984d30ab20abc1cd853d168a037c1838e1510760d62046c559044e159c35c80bf08e2119423984d30ace0abc1cd853d011a20ec3ae4227855e293206fc40501bd066e26b8c5281bf0e8c06f82c9044e0b04010819b05060bfa113c2251b7104b60968a6c8133119c679407380e6026421583fb0681085e2aa891e84070b8c4d2420182aa27220d6c10b19a5063e5ae81e081f70a3c07d412382d20bbc11985e50bce18f427640a38246028c422412382d20d9a080cdab039103ee25b818f0246063c3568161096a040407d8d45035a1f3455c86490c5201b411341ad842e063c3568161096a0ab42b285290486080467c8291035a040407d85250a4e3514123893f121e220422e8ab90c8217ec03685ad014e374c1c989491696080c46442478b0606b210bc18f042e0a2a113c7bf0f922acc3db421799f2063c10b8d450ec1085e6d382ad00c21b8412d420385ee0baa0c7c18f187204040c784b510b611746a2884901f639444d38841053e20da0d6c18f044e080c2b28529035a0a3416141ad835a063c61c41ad820211740d6818f01f63944185883d053e20ca101c18f19f2085c3568c3919ce080c6b78d3e842f063c10b8227844e091c25a8856848f048c25a893a844f12d457a4217831e085c0368862842f040422e8565035a03ec2a08cf9044e040422e81ad031e03ec10b883d05c20e4c1858b4b1065085e08081610aca06b42a08cf9024621f462a88a70726085c5504227911a22d447e82170bad06b66a2891c82470ab42b28529048633e416682d319ce35bc0918ccc831f04041008cf9031e12dc113818f0359089e13487d4835b33e425b888c831f063c6a28cf9067a1d820c7c5650a4e33e40c784b5110a1e8c0b48b6710e62a3c3a38871057e0bbc4d3886a831f160c280810101f6159429282011a8a33e425a818f044e06b42938a8f048d089e1088189044e000c30c82670af20abc1a78e2b098a2022123c2110f7e1edc3e6839308ba2d2c1b087ad097e1e0a0c7c4b50a0208ac2b285250a52149c1008d4519f209d41238a8f134e115c2168ce70af634fc10181ed1ade281c6d6818f0fa60b2c3d687cd08f21f0a123c2750f9104060808201128a160c25b8960831f04444a58e1b0cde3882080ce51096a040407d82011a8a245c47a895107260c2c467829902d21f3a080c201020223d4036818e809f07e402741018402351448b818f040203ec25b84b50d5a0584080824685330bbc6e483b0848f0e4c4a88945048e192431483b1134e233a123c481173e0bbc4af82e7119d063e100885c81f703ec2b28529016a28e4100885d048e03ec05a8201031e0a62185c42119cd0a663b980b711e904062c1896081f704042b28529016a351467c8247014e03ec6738ae50af6080c666829885971edc13a8840848f159429380b5048e0ef214cccf91a49099e4bb8b5d0595040608080b704ce02d414c818f0e710a661008cf904d1040625b85650a5202d451c8c390aca14a405a8a391a8a099c1008cf910e61d0408080fb15ca0a643ca4269831209a214cc18919ce) (ReplayFast.packedGroup 6 0x14fc0aa8a4702f900de018802f14bd007601b800d050628dc00e8575059a1b0c36e813913d900de00e80370a72067c2578a2918a5007605680530ae614ec29f821f041214140c8817d014a0ccc00e800d0506023a00ec53b0a7e014c10f8209003a14e418b8057018a03041178075030e1e4c3e5839312c60f541088aa0811f26140018ac1159229640d38b8c80af014c2b9853b043e06440528209011e015a052c53b0a7e087c104817d003a14e429e8113014a01e405e8a6314a228ac0e2844b05e502b6029801d0ae614ec29c853d0a7e0cfc0c8821f041205f4089811b015a031403a83bb07aa299208dc53b0a7e014c10f820902fa0cfc19b80e901de049451f40ad8a7614f40568ac7038a0f02089c00d05062b1c03c8a58808f14ec29c853d0a7e031403a804707762eea029c5730322014a06ec9890dee2b2a05ec3c10f61014e29c8052806f15cc29d851d0a3214e410281eb03de087c0b9803680f314ec29c853d0a7e079c1dd807902d20f0448840578a7614e429f817d07aa02b451580ed1d29007600e853b0a72031429f80750fad007602b80dd017a015c00e85190a4209bc1638270817b015c00e84a50a3e01ca056c53b0a7214fc0be8120813b046c52c4057813a14ec0898057029614ec29c853f10ca1f5c4ad8169015a29644de801d0a3a146428f80bc815b14e429d895b0a7e21943eb816900ae081c00e851d0a4215c4163811b137a02b473b88b704d60aec4b3411b8786147c1aa840501ca046a02bc09d003a14e429f81df03f621944b487d7111e205c1088dcb05aa179402b863d0652101470c824e83f714ec29c895a83bf14ec089409d895e0072039c4051cc9007629c853b097214ec29f820902fa01cc00e85730a7210140c8809d07aa29445318a650ef60bca04ec5730322071404e40a58a7614fc0be812514c9027629d8539076901ce326801d803a1014039401d83d6146428f8b0d013a00740cf80dd1a0e0294040407383d613a40cf401980e60aa400c81de839701cc15481de832f01ac2774183839607ea033c06712d505b667e80df8b02037a0abc2e11aba229a055c78f1002065c41d4097904e06243c9407b818a19a2019c42100f600ca03fc4b317a100fe2ad803f18a600fc14186c10afe0034728807f189e2b5c2b0407f83ae03da01fc36d012e01fc201807f012e12cc14187151c8e21cc042803d007e0a5c68081570305025e2c0855b012e201c080809989660ed204bc07f0b02089410487130506075c28b80aa80ff1b0c04b8581001a05b448785450ac201fc4738567099a01b42fc84b305c21db449f82130132201c1578b1d095e249c042894507320584550416d86da00340b68561095e285a0b6c0b3099a0fb4259800d0e2a05b403283d9036a141446940978b0215fc00688a7116a025c417823b0ac2150c25788b0847709fc37381d70485025e2c088a70afe22d425988ab012e08ec121c8a107e2394444d423b8456160407b88a6812f025c0b487a684670b0416841b79c7609120c7c23b08c605fa091c2ef02d2031409185130a2a11fc60983b082b72d5c0c740c5818a06dc0ad827902be219210fc15f097108760948c5282b70ab4007815b0436371c6c0415b82b600346b781b482b706640af815a817b101437880bd1aa9056e0ad81b717990706259821c82b7070413982ad001a096c0e084b30bda086c0ad82ad0d6d08760ad82ad001a16fc0da8199166e35ba0e0c0c5036e09e425b8864837339446ba40c5818a12cc006815f01d6049e0e288848227071450040c5818a08cc10f8113001a1d1a062c15f01d608cc006811303720ab413980c5153a08742148c3d025d044e0af8c5304660ab4006815f01d6044c0938273134e0b34169808503da2214209800f064609042de81291b4e0c842568a45038108ce0db800d0466057c4134233836e2f442598074836f09ec0af827501d5013e0b2804e8037104407d400f801e006a0d9c2b9036d06160c2815f12710616119884d0afe16040c28937124e24ac0e2800d04fe38e402a83d902c21b0c45182510c7a19e416e83ed036616fc3ff41b390e61d8c0e1801302fe056412381b30485091e26682e7044d090e49a830f037a1be44604233850a090c3ff82330ec60614495810102d615fc49b8247046e179431e8251957212bc4984247816e394447242338466090c3ff86d30201090e119857f126e0db40e24233925606162598184845f01d43d041c1897212141a0415d801a21a441682750f490306060843104ed030600683470f35027e060815d03821d9c40f86bd0d361cd438386ed013e213a0e0c0cd060a07040b88179081e09420e0c311038108a637f8ba512c5001e0038086844720d439f806b0fc1077e15180fc8303105407d415f882e03ea080c101027f00340e24101820207140c08a230ab6057c09f8d74830302643b6415f8ab616042878c52827f156c0b586ef0b020844109850d069504060e286c30202239c0af81c5001a156c2c08d75114e243c0b5813e82bf071404c86a30ed904060e18477038a04040a1ce3907b20c72080c1c50d8600342ad8d3b02d6160462988a70426111a04cc5810f92059c3898113024e00340fe88a7013225142a186ff0c9618f42f486791aba1584170827f03ae0c9a04cc55b00a5025e00685610cce)))) (q (q (ReplayFast.packedGroup 6 0x11c0048501080a016c3ab40478a32147c3494039806e0024014850100b200e44fd8a0313fe0ce44f98e0d0b42181c6bd89dc8073007401c805900520024280857308a22bec02d8ac7001a011a02dc0e51496275c1c78d891629016601b800912de265c00e803981da1d5a01bc0d50a32147c3498029003a15c4284853b0a7e00dc0be81c703e6070c0298039028e14e429f80c10012007401485010a7614f457e8999156e2bb454681ab070238c43dd87bd0f5e123c24d4039803a00a42b885090a7e14ec01b81c700a605f40e181f30012140429c853d028e2bf44cc8ab715da2a340d583811c62016424580390e521ed202cc53b0a7a14fc03a85450ac219d432187b70d561f32029c3850d0100de014801d0ae2142429d85750a7e00dc0298057094e07840928a6707962982029c0530a721f5a029c039136600742b88575020207843c140398a761f3201bc7bf003a15c42ba81e1007214ec29f80a2801315cc28c851f07da114401b80d507ce01e40048039828e299a004c3ed0a32147c01b80d507ce14f42b984510a7200a400e83bb018a12bc29f81e70a7602f42b88509038e2f241a083c705da245c004845d07ad00de01b857307da1144014801d0ae2142429d853f13f62bf402989d500120f0c1e28ae7095e0e1406b88ed038e298a01bc3ed0072266401b896f00b2014c4b6405980120eac1e2898d065e263a029c01d01ca1d5a01cc02900a600e430e8d511c1a017c6c88e55162a031402c813d137e03944ee40598a7614f429f8abf14b226c45a3817d038e01f451e4053940600742578757003a2adc280857101ca0a0c4ec8593005a2da45464039887e00a4280838e806f14f408480a680630fc400440298052007401b8489006200e44c08a9314de187c51a4039806200dc2448029003a14ec2ba85710a7e00e40be8a47029a014c02c8a850c3e063202cc53f0ae200742ba853b02fa291c0a6801103ca071c5ad848900be165c699818d00b1014e29f8571003a15d429d803902fa291c0a681e500621f5401b8489005226544be8503031a266c2e1849f0c22026a018c037091200a400e853b0aea15c429f80c500ae05f40f2803100b626544c2808f013a263c24f83290666266c4cb850300a502761768315068203b44b7813912e9023e29f853b038e14f44c68e8906720b7c51e898f132e26441ad89eb0c161874461897480b714fc2b8801d0aea14ec0be8a47029a00440f281c716b606ac542805994d6070c244853b0a7214f402c8a791c1a165c2d084bd1a5a181c0df8665097629f424f832906662a44544850301422cd405988fb12ae1a7c48d40598a7614f429f832f05be28f453e8a8100fa27ac069861100b2271a018c53f0ae200742ba853b0052015c0be8a47002207940e38b5b006e122429e8981152629bc0188aa70b760b7c51e8aad00fa27ac0698611139601662d08b148063122400e803100b21bdc55440598a7614fc5ad8489003a0ca402d85971a66064c12480e113d204e451940398052015c3ea8037091200742ba857100b2023c4ca897d0a06053c4cd85c30072127c30881e90137263c4f5866514f5023e01b802900ae1f5402c8489003a15d42b8808f150a140c5488039093e07a453e8d7f0b2e34b44f5866515020b7c53c408f806e00a402b87d500b200bc244814f1a66165c57b4059891200a44bc8a5114c60e042818a61093e29a202bc05700b225e40d58a5080b306c41254057803a260452b81a714dd00e601b84890a7614e401c8029003a14fc3ea805714ae15fc1ea40578912140c026897914a229a41c0849f14c1013629d853f024900e6014801d132a2a145588a630356274c0a740378a7614e425c40298a7614e425c80290a7614fc252803902fa00dc4ca89790942266c28188630faa06a40b2880a806f129401c8029006e128429c853b0a7e05f42448339009a015c2818a69160206c401783d500b22bc41f8825e80b314f429f86510f0d015e3ea80c50362299404e80538ae614e429e819111b901365738a63036200bc02b85970b3e34b42ed89eb03062bcc16f89b4806f14ec29f84a5007205f40148489094200dc02c8ae6806f00dc244804d15e22b8c53486650f82015a026c5030faa06c45308a5f0cca183c30084428073070c0148489003a15d42b8804d0942266c01c89950a06263c4c6866503fe183a026c029009a2b9c2508af10a061f540d8805314c1013625081c30052122429d853f009a01640478ae30062199430486110b4a16844d28057136e0804534408f8052122428187d5018a023c37b8abe811f00742ba8571011e0754167408f84c2099404786f713e5023e0a280dc80b31bdc56e404d803a15d42b88039809a0782014c01d0aea15c455884a5155200a40f0801d091226042528aa909422aec558808f135e00a452b853b0a7214fc1ea807500ca0d6c01c86f7154e0b7c55689eb0c122a4c2e5809a807300744c0802f1552122401c8339154e0b5c33286090c2217fc2d082f502ce016201cc01d13022aa429f853b06820b7c55682db007215fc37d408f803a2ac40148a570a7615d42b8853f00d207a40924029803a14ec29c853f009a2954100817d154e00a44d781c3040501360268a5480af06c402c4039805e12244fa4037806e263401c897880a7007429d85750ae2) (q (ReplayFast.packedGroup 6 0x1de259828900ee04a2032c17917b5018e0b180c501361604032806302521f2204dc1c102c501962c08065018a023e25987b880ef12cc156800f0da206640da84f9064207b46d38a45011d01960318163055a00340628273005e1f14202887308ea096a031c163048203143e6802f827e00bc03681c5007e19d4321806300ca02140b0847b0a2633f4017809d00ee0fd406f4077838a00fc33a864300c60194042816100ed01960e2803f0cea190c017809b00c6027415b8427014602b405e848105da033c099871b016a01940ee8134817b058403240ad813a026c29681d9005d0196031806481470e74298815281370714017806d00c600bc032803f0cea190c0b0848105da2e8423d851302d901de67e809a805f071403b802f007e19d432180630ab6028c07c8161010a02963698c52814700bc0318b3e80ef29dc017c06300ca00fc33a8cfd02c200bc03b81fd1b5101de04e820900e100be0b0809d055e00fc33a86250c8601dc02a84af016a21440178ab9122d01de031803f0cea381c1778cfd0c8607f42578ab9112235744184063814a02b404e80a300ee018c26f8209086a1422056c0a5038a00fc33c809d0ab6269c22a8d708147028c052c55b0341028e04e84df055e1a9a04ec1c5007e19d467e800d08ee02940fe87ed013a04946ae87e2813b027405180a5102613340e2803f0cea190c23b8e3907b2058446984eb15722042052c0a3013a071401f86750c8611dc08080a51c720f640b0801302fe2ae40ac8247095e257a052c1c50146003401f86750d2202743218477024a218455c8ba510b9028e0e2803f0cea190c23b8b9f0143058471c8124813b34240e2800d007e19d434881010c4a190c2bf88631c7201543ea8161016a30844b282e711aa01b401488fc81371a24099408f88020d02040cd870c7d014e04080c500a62daa040c273001a261a03ec249018a0d8c4b1407989ae006a03ac2b1008d01ce2b4803100e500762b4803100ea15a4018894f11fe01e44ad801d07de247c110888f1ce61f5a03cc569006236ea00ec5690062007403ac86500e70a24236401d91fe007405a80b70dd21de200ec8ff003a19243148ceb0309007667784bb003900c626f8421006101a60b58236800b00141af4067800a063a01dc00500750186002814080bf00140f8405b800a1cba02cc005149d015e002867c80a70014273404d800a1232023c00508f900f60028e6c806f00146fa4031800a331a013c0050d75006e002857c8017006c728819b1ca2002c0138b93038a0ed2013c031155e03346e780b51ca20614484803705c21cfc4168847004e283431d85b5023e01a45e18c52806f00f41808aaf006e0a041a18031019a109420783b9072202d40c283d1008e106431a85e3046e1b3c0ae40479ca224245c8403d9ca236ea01cc865042622da01bc301084a103c1dc852d055e19b2018cae1033600146ca401d973e259a005c00b09a22f0455780cb081e0c642128301077202fc6d08909063e00746ad805301fd0076002800b09a22abc05f80cb060210941b8834d1782103c1dc853100ce149c29a80c3121201dc00e8b6101de038c040826c803b001429681db0635002e20783011b42002c00e803102fa2abc01b831b063202fc3ae82f10e5900de0188037081e0c046d0800b050e12e201bc3011b42103c21289091786135c0d14031881e0c046d0800b084a2abc48484df00622d840778703043d00c60028301081e109426f837905fa0ee429a85310a5a149c0ca82e906e1002e186800a805f09fc10487dd03ad00b60e380da805705dc0b784dd065a2dcc106402985de2cbc1d8401d819a2aba004c5690966034423a4005805a00ac1f68029000a00742b9853b0a3a146429c85710a3e0024077850908b20cdc25c83e9095201e401e8a3e805b007400280e90ead00ae014801d0ae21424014802b1602007455a80050a76147428c85750a7215c429f833715f6140c43184b90faa12a401e8a6502ca05a40f0880a8053001400480e901ea00b401489ff028e2bfa014c009000a03d407780e9005a0cdc497851f0a321a4c2b98453005214e474689a3121900a6014802d805a0a0c004402d800a018400e8575064a031a015c02b001100a60048005005200b407a802e805b002400280f5016a00a40168031149204f457f40318a7a0eac053402f806e14f400285190a3e275c074869311cd00b629e802d014e00bc01889ce806f03bc002402f867a0012016c005067a2b7a015c0f5000900a600480050ae60542004c01d0ead0016014801d0ae2142401580050a4207d458b851f001200dc039402b803a03c2002c00500130024014801d0ae20522002c009000a183434a4005801200a428e84af0ae2132402380050056016400e85750ae225e40f0804c805715d4014851d095e00242b884c9008e001400e805903c200ac0268a56805715d4290829b007200b4015802f13561b1c4e140398072015c01485010b350166290853b0a7e2d6c0874047805200742b88508807300a400e85750ae2142425781f30b260784006804d14b2099413089e1028a297201bc3330ae6116400e80290ae214245a68009801200dc01c83c3008e25bc4cb8059130a08b4073896c80b3011c01b896f001203b44cb404780720024023840515f5011e00e80290072) (ReplayFast.packedGroup 6 0x8ba04ac0c50b1501ce0628d9e808b1c0471a403980162f32016cd1d01b100966538dff08fe18ac2898d1a803b023c040805702460192005c00b002a0abc02384d5041212cc32f81e3008a16fc016804506d62d6c32e400b8412009426c850901da0e1c509845b183e002c13f80730129002e01280ed041213642848385070e12cc074845509c2002c25780db08be0abc0c2801d18460e5c06185370135007609880c70ba6007401c40ed895e082426c8509097613fc5094025942212bc104845b05060a2425980e909c20abc26c80db1c4a193c01a8493012e00940c284950101030e0128395096603a425780db0dd601c2012c0f5004a39440c284b301d2117c0618093121e22041cc854d042219ac1d640c381ea0094076835b018503d61b68099096603a400b833b01e312bc06d40ed81da002c7288b9881db22ec4d380a6818710f45cc84b301d2117c076800d087a12ec10484d9030a378c0618437068a0a0c64b40ed830a10f406180ed068a2e62076c0e100f601c41cc8211133903ae05f82d88007000c741407d800601f2074c00312b50076001801c8073000c01c409f8006027a04bc003012d039e001880481cb000c11140e3800608a2070c003042d037e001821481bb000c07540898006022206dc00312c5035600188f081a7000c42f40d180060df2067c00304ad032e00182b4818f000c47140c380062e42060c00311ed02fe00184e2817b000c48140bb8006174205cc003196d02ce00186ca815f000c39840ad800621e2055c003113d028e00188bc813b000c39b409b8006209a04cc00310dd024e00187c6811f000c3eb408d80061fca042c003102d020e00189688103000c46b407f800622da03dc003123d01de001894e80e3000c4474065800623fa031c0031125018600187ea80af000c432404980061f9a021c0030f4900fe0018778805f000c3d5402b80061fe2011c0030fc1005e00187b4802b000c4b3400988420182001c57f002a00240018567005e256426680591af1005643d8008801f06744bb801680130024259800300121cd4015802309a6003c031855b0cae04640e5857f18ae22d43bb804303090026004802b0006008c269856700c600bc6bc8771065a23cc31f86b4801300fc011802f00c60124015800900060abc0558015022208c409385df0bd6003c441808f12a231ec03d4049805e00240118025035d00fe0018023011a00244bd402b801200bc42d800900fd008e01780090056008c42d402b801215fc01184b310c5008e004802302fa02144d3809b0047002400184cf08ca02e468880230016089a011c4b30046023c68581650afe0024031802b0bc6000c2bf855b030a315c38480ba805735743a48236804712cc00786c3054a023c68581650afe018c44689611a8208440c485e50bc209642e381b28013000c015800f0012008c2678465055a09fc00f82c1059900ae00a80238012131c01140278966004a011c003099a008c04280090ace12cc00982270a6214941ec80568047000c2b384d1052a008c017855b0131008e00184d10ace0a5432b400980122f6c0b880650482000c39a807717260026007808f00c600bc00482b3110a25440c48289066900260178d79005e000c5ea8a01099a002200dc421004d00560178a00801f00bc25681ba8007000c2ad8c530966003a001c9a7001e062c0b084b3030a000c120801500562f4400784b30ab615fc5418c57111a0e5437984ad08c2333a00ac00f000609040c2818b02c212cc01f86750ca600542568b3f0036218c430856310b9006e0c2803f0cea18cc67e80631aba15fc4b28b49116a344c6504015801e062c0018161001e04b401f867519fa090425980630ab61b4c2bf8bcd18ae27443bb4003801e12cc2ad8003004614ba001c0030846003c0c582b10092130c0388483004e006c08680151a2e020a038c2b10846163c4394023811e003c259818b000600fc33a8cfd0b9e0584031855b0afe2a0c6d988b51bbe073443181f700e1000e007818b02c212cc2ad8003007e19d42bf8b3f1a122a0c2e7877700d6073c0de86c31169000e0c2800f0316353c259808f00c6156c684857f167e2a0c3bb888d068a01ac0408ccf16ae06240018b7d06ae008c688810b055a08e45a98ccd0e110206256800f805e02743b880a3005e203c4aa800f01020274031855b030a024c0428d4f119a05f4009806b068a0d5c5c2823d058a0ed2049c00b001d0206059800f014602740058085002600bc0058581010a353c0c2835712aa203c49f88cd08122362007c081005e0274051800f0ee2203c4aa809b030a361c2108093119a353c009834506ae11d458588aa810300bc04e8063014602b43b8809b02fa216c04980810d6902b601788f2801f027400780b3007e19d43128063005e1dc447989130d6a2144126885a801f027403180b3005e21d42b086750c4a1dc447989130d6a214442d80b51af20a240078413015d028e04e8063005e1dc404d80ad11e6028c05989130d6a151442d85610cea189442880b50826384c144800f015d028e04d80bd055e00bc38c80a301ed02f604e809b005e221405688f312aa269c0c288cd068a02f442d85bf140102f61ca802f0ee2018c72486770cc102b6728809a81470f3c71a409d8da6026e2ad802f0769023e017808f0f99))) (q (ReplayFast.packedGroup 6 0x8e00d8007018a004c041800b00462b1464a8b991aae0f7403581148047020c259808300362e6464a80290562001c062800b01d2048c17780b505a6316410582550059006e0038013010612cc07a801b124a009c00d80070026020c25980f5018a002c2018715019203945ba401b800e03140098083096603d452d80b7175603a4015801b002a133402c8ad1134e033c0258c588037008c0098007010612cc07a80c5016e00ac4248393001603a425d832b106e135c00d80d318a100ae0098083096603d4013c4b301d2031405b82370bca18f464680f08047001c00980830966031405b800b01d2210404680690bca18f40118c210029008e25980e90016023405b80c500d2179431e80e2800f020c25983970106002c0098023002e02dc20087950006010c10980e9024a001c0178715072d008e00987950106002c00b87bf072e12cc05b80e9024a00ac01383ed0e2a0614011802e805712cc005878308460974007805300ea07dc02180a90029009e1c98795013a0ebc4f2862b042217a404d82368027020c1448013004e0e5c0058e3904a612cc074820f0056038425782ad01b601f404c80ad009203441d9402780260e5c041828900260ab401384af006d009e01582ad0016003402a8b9d004e011407386a311322ddc1c68d3d02b2241c15e80b103a6032c00a81bd020a3052022c02b00aa02d40058063014e201c049890f008a0e4c0748061075d018e649802b00aa02d40058085011e01ec0228ab301d20186313863d0dfe03c2022c00b173a009c1568044806f01f4038402b89660ab400581430006096a009c289055a020c00584b30056004c0a185b88027020c144802b055a004c12485b8805712cc005821b0b6212ac6c181908027037415685b9134e020c00584b31c72004c1ec805519d2056412380150512028401b80e90626018401580ab014606f41778c8680c3005404184b301d202dc1c9832b010100de25982ad0016005c06280370132098c71c805507b2009c67489b302b2091c0608c8b152e013445d83131b7a321c1ae8c88806f005c15684af00f900ce1ca8184805301cc019855c804b00646294003800600dc039855d0aee361a011c2ef0049001e1778235194e179c31480288007001c1108003003f12cc07480bb01e1000e0018082800b12b407440038d86001c2b482a50006021400280c50cb5001628080710082314c24b85e50256001400a865b092e179431e850109de2dc4031823f01d100162808c5300120204027865a8007001c00280b70b06000a003c00700460a9c10d80b30ad22f5c666806100de019a003c023054e15a40488b6b18a6010425c80c5016e08fc2008063000e000404f85cd003d027e05f84f517ae08f45c44091804612cc23a40238ad20014011874110820a945e68d75096602dc0268185106e03646ff86270c7a185c1b28345018e0052030c0210359001604884b3000a12bc048400580da018406d8005012f03a405d81b881232b3c629806187fa03ea002c2870b2a28bc1c18005013e03dc21c400580c2033400240618d0a08940be80610122109c1108d2680c302442128225084e01841e68e6f168901860488427083e355c048841f012e03a4030816b1ae9025e1128ac480c302442128225030a15ec04b829d001a01842884097801a041c1418c0681230a1c0748cf5016a08940068b6f05da277c06d8e511aea03b456240058ab208941cd821919ea0fec5a2856d000a06da045c0b702760612039c00f099e00da023c4ad01d500de01b856900b2314a01bc4b3001f024402380e90116025c00780330d8615740e884cd030a00dc03b8071042201cc1a189e701b60cec1cb4073932618d41cb85e300e502ce3b380b2812f011c6e38d74801f00cc023855d001e2e94629400f9b8e1b0c07480db0122003c04b80bb80e20cec047400f81d2011c06d8cf1006615742668037030a0e5405d800f024a05f46188405089a313205dc09311021bac170409198a6011e492809108460aac02384b908d61abc21d8d47070e132a048c0330ff9022e019852f0116108c01982ab008e1ff2045c033158900de01b8c9480671b4c0058c52803f12e426784650992007c3d480df06a5007e25c8465099e2f9400c80330606007c65c808b122900ce25c8465099e13241a880191a2212e42678465003e0a4c0da40198972024401982af0da6006407c80bb06a6289c06fc2fb06a102ee25c818500661b4c05b84dd055e03e404082af002a36d405f834509322ed200cc4b902ea00e40b0803309ba0abc36980b7136639440c2801901fa02ec06f40fd82c213741578211046a02ee07e80ba803310b40c284b90da60abc019809101f2137406d86c30032056c00a8db5017e020432c8345072a320c00b8189013102ee05f801501b617943238100812326cc06d80ff002a118404884b9023200cc2168433030a02ec05f84c101010406436808081ff12e426e846513660dfc26440f989ba03f427a40578106021409489a700ae023c0cb808080c714bc035808080c301840358062816f39440c0806501f203fc0c080b700ad03fe3698181007d03e605a80550bda2f5207ac0e902d200e409240ed80d217dc1ba407780ee10bc03d40d9896603a472880ce818f03a401180e30f29030e00681568033133c00c409b801a) (q (ReplayFast.packedGroup 5 0x26002808f00ca0004003808503f238e402a83d902c202d400484e1002203a40bf86c302b201fc5b28015193e003a008c4e100021404256868b017d0026002827f011e031400380010a0200246d38011095a1b0c6578c8f0d1602f2008c007000214040028055016a38e40b08065011e02140fc80e90d8601fc5b2801518a60b9c007c03305320202004c00500aa02d471c816104320f6413f808f018a01940008007010a07e405785011546003c07484ab09721b0c642805b017a0e4414c80090101003e002827f011e03140008007010a07e428084ad008e08cc0bd4005800a2e8c000400780ca001c0408001000a00e4007817501d205842808c53016e00cc14c400f8002003c003850118a601940408005007212b407480b70da600fc01983b10bb2188c315801519ca16d4150807f030a0474083813d0835003e0008501004900261738c52800f000428081a0800b001413e8000800b003c05c80b700fe0a940028081047e0024074801508be0254047400580021404002800f00fe000c00380410022003402b80708023000428080050a5e001c02080b7011e05946ea804e800b003c00080b9016e08ac280801900620074002400f801e031432d8000801f00042808c53000e022c0204007800214040524001800e020c0098001003e35d2003c283000d000604184b30036003c1528569009a002c0018007002600840008ad1009603cc4d98341095e260a000c01b054a020c2b4804d0966003c009800b02fa049407480b70022005c01780d505de00041e68bac8023020c00580130966049405b801b001e0a942b4804d0022000401380e48023020c25980130016001c0be80b70042006c1528569009a003c4808087059e01440088d368043020c05b80130966001c00d82a50ad20134007800b024a00ec077800101ca009c06a401b810612cc009800b000e05f409280b700360ac4211802100f21c5407989c48043006c041842300ea0ac425980130016001c0be8125016e09cc01089c51c0204bc02c8a4102060224283805d00a22c7c01e84a300bd008600d800701e621ca00dc0830966004c0058007024a03a44d3801b15a2012c14180f301de26cc1a081c9160a12bc18a838301b6035c01a83a11aa6124200dc0830026002c259812502fa02dc5cd8d27026e2e3a003c0830966020c0098007001605f2003c013003635d400d80070106002c01081651589008600380c50106296c0118021056210a403c40218106008c00d8007018a004c0058c951aae0f745d5802116ea00a461a81171516301a014c003030a01dc21b8c5e8043356c6cd8d99146226b40d280211765) (ReplayFast.packedGroup 2 0x2be00047288c53095e000c259879f0001000e25c80050006000404b80da800b00340018001001605f409280db050639442078c5d01d21174001800b024a11ec32585e9001a05f43618c5b0892030a001c06d0003001400480070002000c5ea4001800a001c00085010439))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23709 : (runProg 6 (evenMask 217) (s23709,get4 s23709 0) p23709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  intro h3 h15 h63 h64 h76 h80 h84 h85 h96 h100 h104 h109 h116 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s23709 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5292,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1207 u8 8) u23 23) u32 32),Z6220,(R (R (R Z1207 u8 8) u23 23) u32 32),(R (R (R Z1207 u8 8) u23 23) u32 32)⟩,⟨(R u100 Z2273 100),(R Z7306 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3633⟩,⟨⟨Z295,(R (R Z5493 u63 63) u127 127),Z295,Z295⟩,⟨(R u76 Z1423 76),Z6426,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7604,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5789 u109 109),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u100 Z1749 100),Z6698,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2878,(R Z4628 u109 109)⟩,⟨⟨(R Z914 u84 84),Z5986,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6972 u85 85),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1274 121),(R Z6274 u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2388 126),Z7358,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3696⟩,⟨⟨Z387,(R (R Z5558 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1498 u85 85),(R Z6484 u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 Z2646 116),(R Z4132 u84 84)⟩,⟨⟨Z683,(R Z5817 u109 109),Z683,Z683⟩,⟨(R u100 Z1793 100),Z6829,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2953 121),Z4712⟩,⟨⟨Z969,Z6032,Z969,Z969⟩,⟨(R u121 Z2123 121),(R Z7072 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5381 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1336,(R Z6324 u80 80),Z1336,Z1336⟩,⟨(R u64 Z2460 64),(R (R Z7474 u80 80) u104 104),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3775⟩,⟨⟨Z476,(R (R (R Z5731 u63 63) u109 109) u127 127),Z476,Z476⟩,⟨(R u96 Z1584 96),Z6542,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2740 u54 54) u61 61),Z4256⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5844,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6898,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z3018,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z6112 u80 80),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2188,Z7187,Z2188,Z2188⟩,Z3505,(R (R Z5169 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5414 u63 63) u127 127),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1372,Z6374,Z1372,Z1372⟩,⟨(R u57 Z2518 57),(R Z7558 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3825⟩,⟨⟨(R Z545 u79 79),(R (R Z5760 u63 63) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1694 65),Z6618,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2825,Z4408⟩,⟨⟨Z864,(R (R Z5867 u63 63) u127 127),Z864,Z864⟩,⟨Z1931,(R Z6933 u80 80),Z1931,Z1931⟩,(R (R Z3095 u52 52) u58 58),(R Z5031 u109 109)⟩,⟨⟨(R Z1124 u85 85),Z6178,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2234,Z7272,Z2234,Z2234⟩,Z3564,Z5206⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5299,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u96 Z1223 96),(R Z6234 u80 80),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u100 Z2279 100),Z7312,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3644⟩,⟨⟨(R u71 Z318 71),(R (R Z5502 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z6434,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2613,(R Z7646 u85 85),Z2613,Z2613⟩,Z4056⟩,⟨⟨(R u15 Z615 15),Z5798,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u100 Z1754 100),Z6735,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R Z2928 u104 104) u128 128),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨Z926,Z5994,Z926,Z926⟩,⟨(R Z2024 u104 104),Z7000,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3318,(R Z5079 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5326 u63 63) u127 127),Z35,Z35⟩,⟨(R u121 Z1280 121),Z6292,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2394 126),Z7377,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3713⟩,⟨⟨(R u65 Z418 65),Z5575,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),Z6506,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2665,(R Z4168 u84 84)⟩,⟨⟨Z695,(R Z5826 u109 109),Z695,Z695⟩,⟨(R u100 Z1799 100),(R Z6886 u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2957 121),Z4724⟩,⟨⟨Z975,(R Z6044 u80 80),Z975,Z975⟩,⟨Z2145,Z7084,Z2145,Z2145⟩,Z3380,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5389 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,(R Z6334 u80 80),Z1341,Z1341⟩,⟨(R u64 Z2471 64),Z7491,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3782⟩,⟨⟨(R u76 Z480 76),(R (R Z5737 u63 63) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u96 Z1643 96),Z6566,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2770 u85 85),Z4292⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R (R Z5849 u63 63) u127 127),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6910,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R u57 Z3032 57),Z4976⟩,⟨⟨Z1082,Z6120,Z1082,Z1082⟩,⟨Z2198,(R Z7199 u80 80),Z2198,Z2198⟩,Z3517,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z247,Z5429,Z247,Z247⟩,⟨Z1379,Z6398,Z1379,Z1379⟩,⟨(R u121 Z2542 121),Z7578,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3837⟩,⟨⟨(R u76 Z580 76),Z5769,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1704 65),(R Z6636 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2851 u23 23) u39 39) u63 63),(R Z4524 u109 109)⟩,⟨⟨Z879,(R (R Z5872 u63 63) u127 127),Z879,Z879⟩,⟨Z1957,(R Z6938 u80 80),Z1957,Z1957⟩,(R u126 (R u121 Z3157 121) 126),Z5039⟩,⟨⟨Z1128,Z6190,Z1128,Z1128⟩,⟨Z2239,(R Z7283 u104 104),Z2239,Z2239⟩,Z3570,(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5306 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1239 57),(R Z6248 u85 85),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),Z7329,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3651⟩,⟨⟨(R u71 Z326 71),Z5537,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,Z6446,Z1461,Z1461⟩,⟨(R Z2634 u52 52),Z7696,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4084⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5805,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1758,Z6793,Z1758,Z1758⟩,(R u57 Z2945 57),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z6006,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z2083,Z7055,Z2083,Z2083⟩,Z3327,(R Z5085 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5368,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z6304 u80 80) u85 85),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u15 Z2408 15),(R Z7398 u80 80),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3733⟩,⟨⟨(R u65 Z430 65),(R (R Z5580 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6514 u104 104),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R u116 (R u100 Z2700 100) 116),(R Z4184 u84 84)⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u100 Z1848 100),Z6890,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z2961 121),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z982,Z6062,Z982,Z982⟩,⟨(R (R Z2161 u46 46) u58 58),Z7097,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5398,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1352,Z6350,Z1352,Z1352⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7502 u85 85),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3792⟩,⟨⟨Z486,(R (R Z5749 u63 63) u127 127),Z486,Z486⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6580,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,(R u126 Z2806 126),Z4332⟩,⟨⟨(R u1 Z817 1),(R (R Z5856 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u109 109),Z6918,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z3047 121),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6142,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2220,Z7218,Z2220,Z2220⟩,Z3530,(R Z5188 u84 84)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5472 u63 63) u127 127),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1393,Z6408,Z1393,Z1393⟩,⟨(R u121 Z2550 121),Z7591,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3854⟩,⟨⟨(R u76 Z587 76),Z5777,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1730,Z6650,Z1730,Z1730⟩,Z2863,Z4556⟩,⟨⟨Z899,Z5964,Z899,Z899⟩,⟨(R Z1971 u104 104),(R Z6947 u85 85),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z3204 126),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u71 Z1172 71),Z6200,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,(R Z7293 u80 80),Z2245,Z2245⟩,Z3579,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5316,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1265 121),Z6262,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7336 u85 85),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R u71 Z361 71),Z5549,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,(R Z6460 u85 85),Z1485,Z1485⟩,⟨(R u116 Z2642 116),Z7804,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4112⟩,⟨⟨Z657,(R (R Z5813 u63 63) u127 127),Z657,Z657⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z6807,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,(R u121 Z2949 121),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R Z964 u84 84),Z6018,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2095 57),Z7064,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3352,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5373,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1316,(R Z6312 u80 80),Z1316,Z1316⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z7411 u80 80) u85 85),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3739⟩,⟨⟨(R Z461 u12 12),Z5710,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1553,Z6524,Z1553,Z1553⟩,(R u116 (R Z2714 u84 84) 116),(R Z4224 u109 109)⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6894,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z995 u52 52),Z6104,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2183,Z7175,Z2183,Z2183⟩,Z3472,(R Z5158 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z5406,(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1363,Z6362,Z1363,Z1363⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z7523,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3818⟩,⟨⟨(R u76 Z522 76),Z5754,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1666 1),Z6602,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2813 126),Z4360⟩,⟨⟨(R u65 Z847 65),(R (R Z5861 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u109 109),Z6922,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u121 Z3060 121),Z5019⟩,⟨⟨Z1116,Z6158,Z1116,Z1116⟩,⟨Z2226,Z7265,Z2226,Z2226⟩,Z3547,Z5193⟩⟩,⟨⟨⟨Z290,Z5479,Z290,Z290⟩,⟨Z1403,Z6418,Z1403,Z1403⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7596,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3862⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5785 u63 63) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u100 Z1740 100),Z6660,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2874,Z4596⟩,⟨⟨Z910,Z5974,Z910,Z910⟩,⟨Z1975,Z6955,Z1975,Z1975⟩,(R u126 Z3208 126),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z1195,Z6212,Z1195,Z1195⟩,⟨Z2269,(R Z7297 u80 80),Z2269,Z2269⟩,Z3595,Z5283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5295,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1210 96),Z6222,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u76 Z2275 76),(R Z7308 u85 85),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3635⟩,⟨⟨Z296,Z5494,Z296,Z296⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6428,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u116 Z2599 116),Z7622,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3881⟩,⟨⟨Z599,(R Z5794 u109 109),Z599,Z599⟩,⟨(R u100 Z1750 100),Z6713,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2888,(R Z4636 u109 109)⟩,⟨⟨Z915,Z5988,Z915,Z915⟩,⟨(R u71 Z2021 71),(R Z6976 u85 85),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u64 (R u62 Z3278 62) 64),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),(R Z6276 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2390 126),Z7359,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3707⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1499 u85 85),Z6496,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2648 116),(R Z4148 u84 84)⟩,⟨⟨Z685,(R Z5820 u109 109),Z685,Z685⟩,⟨(R u100 Z1794 100),Z6842,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2954 121),Z4716⟩,⟨⟨Z971,Z6038,Z971,Z971⟩,⟨(R u121 Z2125 121),(R Z7073 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5383,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1337,(R Z6328 u80 80),Z1337,Z1337⟩,⟨Z2461,(R (R Z7480 u80 80) u104 104),Z2461,Z2461⟩,Z3776⟩,⟨⟨(R u76 Z477 76),Z5734,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6548,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z2766,Z4272⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z5845,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1871,Z6900,Z1871,Z1871⟩,(R u57 Z3020 57),Z4963⟩,⟨⟨Z1076,Z6114,Z1076,Z1076⟩,⟨Z2189,(R Z7195 u80 80),Z2189,Z2189⟩,Z3506,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5416 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1373,(R Z6382 u104 104),Z1373,Z1373⟩,⟨(R u121 Z2535 121),Z7561,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨(R u76 Z574 76),(R Z5766 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1695 65),Z6626,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2826,Z4412⟩,⟨⟨Z873,(R (R Z5868 u63 63) u127 127),Z873,Z873⟩,⟨Z1937,(R (R Z6934 u80 80) u85 85),Z1937,Z1937⟩,(R u116 Z3105 116),(R (R (R Z5035 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z1125 u85 85),Z6180,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z2236,Z7274,Z2236,Z2236⟩,Z3566,(R (R Z5207 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5300,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1228 96),(R Z6236 u80 80),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2280,(R Z7320 u85 85),Z2280,Z2280⟩,Z3645⟩,⟨⟨(R u71 Z321 71),(R (R Z5505 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1433 96),Z6436,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2629,(R (R Z7647 u85 85) u104 104),Z2629,Z2629⟩,Z4060⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5799,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1755,Z6737,Z1755,Z1755⟩,(R u57 Z2939 57),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5996,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z7023,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,Z3319,(R Z5081 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5337,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1288,(R Z6294 u80 80),Z1288,Z1288⟩,⟨(R Z2396 u109 109),(R Z7378 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3715⟩,⟨⟨(R u65 Z421 65),(R (R Z5576 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),Z6508,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u116 Z2693 116),(R Z4172 u84 84)⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1805,Z6887,Z1805,Z1805⟩,(R u121 Z2958 121),(R (R Z4726 u63 63) u127 127)⟩,⟨⟨Z976,Z6046,Z976,Z976⟩,⟨Z2151,Z7085,Z2151,Z2151⟩,Z3412,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5395 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1346,(R Z6338 u80 80),Z1346,Z1346⟩,⟨Z2472,Z7492,Z2472,Z2472⟩,Z3783⟩,⟨⟨(R u76 Z481 76),Z5741,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6570,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R Z2771 u85 85),Z4308⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),Z5850,(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨Z1898,Z6911,Z1898,Z1898⟩,(R u57 Z3033 57),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z1088,Z6126,Z1088,Z1088⟩,⟨Z2207,(R Z7201 u80 80),Z2207,Z2207⟩,Z3519,(R Z5181 u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z5463 u63 63) u127 127),Z267,Z267⟩,⟨Z1384,(R Z6402 u85 85),Z1384,Z1384⟩,⟨(R u121 Z2544 121),Z7588,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3839⟩,⟨⟨(R u76 Z581 76),Z5771,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1706,Z6638,Z1706,Z1706⟩,Z2852,Z4540⟩,⟨⟨Z882,Z5956,Z882,Z882⟩,⟨Z1959,(R Z6940 u80 80),Z1959,Z1959⟩,(R u126 Z3197 126),Z5040⟩,⟨⟨(R u71 Z1161 71),Z6192,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2240,(R Z7284 u104 104),Z2240,Z2240⟩,Z3572,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5309 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1242 57),Z6252,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z7332 u85 85),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3663⟩,⟨⟨(R u71 Z328 71),Z5540,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6450 u85 85),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),Z7737,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4092 u109 109)⟩,⟨⟨Z652,(R (R Z5806 u63 63) u127 127),Z652,Z652⟩,⟨Z1763,Z6795,Z1763,Z1763⟩,(R u57 Z2946 57),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z6008,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u57 Z2086 57),(R Z7056 u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3339,(R Z5086 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5370,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1312 u58 58),(R Z6306 u80 80),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2432,(R (R Z7399 u80 80) u85 85),Z2432,Z2432⟩,Z3735⟩,⟨⟨(R u65 Z431 65),(R (R Z5583 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1544 126),(R Z6516 u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u116 (R u100 Z2704 100) 116),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨Z703,(R Z5832 u109 109),Z703,Z703⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6891,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u121 Z2962 121),(R Z4906 u84 84)⟩,⟨⟨Z984,Z6068,Z984,Z984⟩,⟨Z2166,(R Z7158 u104 104),Z2166,Z2166⟩,Z3454,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5401,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1358,Z6352,Z1358,Z1358⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7503 u85 85),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3803⟩,⟨⟨Z491,Z5750,Z491,Z491⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6584 u104 104),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u126 Z2807 126),(R Z4340 u109 109)⟩,⟨⟨(R u1 Z823 1),Z5858,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,Z6919,Z1920,Z1920⟩,(R u121 Z3048 121),Z5012⟩,⟨⟨Z1113,Z6148,Z1113,Z1113⟩,⟨Z2222,Z7223,Z2222,Z2222⟩,Z3531,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z287,Z5474,Z287,Z287⟩,⟨Z1394,Z6410,Z1394,Z1394⟩,⟨(R u121 Z2551 121),(R Z7592 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3858⟩,⟨⟨(R u76 Z588 76),(R (R Z5778 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1734 u36 36),(R Z6654 u104 104),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2864,(R Z4560 u109 109)⟩,⟨⟨Z907,Z5968,Z907,Z907⟩,⟨(R Z1972 u104 104),Z6948,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z3205 126),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u71 Z1174 71),Z6202,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2248,(R Z7294 u80 80),Z2248,Z2248⟩,Z3587,Z5275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5317,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1268 121),Z6264,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7337 u85 85),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3690⟩,⟨⟨(R u71 Z363 71),(R (R Z5550 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1495 u85 85),(R Z6468 u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u116 Z2643 116),Z4116⟩,⟨⟨Z663,Z5814,Z663,Z663⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),Z6808,(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,(R u121 Z2950 121),Z4700⟩,⟨⟨(R Z966 u84 84),Z6026,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2112 121),(R Z7068 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3353,(R Z5093 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5375,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1322,(R Z6316 u80 80),Z1322,Z1322⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z7413 u80 80),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3741⟩,⟨⟨(R Z462 u12 12),(R (R Z5716 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u15 Z1565 15),Z6530,(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2719,Z4228⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5840,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u100 Z1859 100),Z6895,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z996 u52 52),Z6106,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2185,(R Z7176 u85 85),Z2185,Z2185⟩,Z3475,(R Z5159 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36),(R (R Z5407 u63 63) u127 127),(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36),(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36)⟩,⟨Z1364,Z6364,Z1364,Z1364⟩,⟨Z2507,(R Z7526 u104 104),Z2507,Z2507⟩,Z3821⟩,⟨⟨(R u76 Z523 76),Z5755,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u1 Z1672 1),Z6608,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2815 126),Z4364⟩,⟨⟨(R u65 Z851 65),(R (R Z5862 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z6923,Z1924,Z1924⟩,Z3071,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z1119,Z6172,Z1119,Z1119⟩,⟨Z2228,Z7266,Z2228,Z2228⟩,Z3550,Z5199⟩⟩,⟨⟨⟨Z291,(R (R (R Z5487 u63 63) u109 109) u127 127),Z291,Z291⟩,⟨Z1409,Z6420,Z1409,Z1409⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7598,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3864⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5786,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u100 Z1741 100),(R Z6674 u104 104),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2875 u127 127),Z4608⟩,⟨⟨(R Z911 u84 84),Z5976,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1976 u104 104),Z6961,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z3209 126),(R Z5063 u84 84)⟩,⟨⟨(R (R (R Z1203 u8 8) u23 23) u32 32),(R Z6214 u104 104),(R (R (R Z1203 u8 8) u23 23) u32 32),(R (R (R Z1203 u8 8) u23 23) u32 32)⟩,⟨(R u100 Z2270 100),(R Z7298 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3613,(R (R Z5284 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5296,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z1217 96),Z6224,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7309,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3641⟩,⟨⟨Z297,(R (R Z5498 u63 63) u127 127),Z297,Z297⟩,⟨(R u96 Z1427 96),(R Z6430 u104 104),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u116 Z2602 116),(R Z7633 u85 85),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3892⟩,⟨⟨(R u15 Z602 15),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u100 Z1752 100),(R Z6719 u85 85),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u116 Z2911 116),(R Z4640 u109 109)⟩,⟨⟨(R Z916 u84 84),Z5990,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u71 Z2022 71),Z6995,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R Z5077 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1277 121),Z6280,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),Z7370,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3708⟩,⟨⟨(R u1 Z392 1),Z5570,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6500,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u116 Z2649 116),(R (R Z4160 u84 84) u109 109)⟩,⟨⟨Z686,(R Z5821 u109 109),Z686,Z686⟩,⟨(R u100 Z1796 100),Z6884,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2955 121),(R (R Z4718 u63 63) u127 127)⟩,⟨⟨Z972,Z6040,Z972,Z972⟩,⟨(R Z2131 u109 109),(R Z7078 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3373,(R Z5113 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5384,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1339,(R (R Z6330 u80 80) u104 104),Z1339,Z1339⟩,⟨(R u64 Z2462 64),(R Z7489 u85 85),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3778⟩,⟨⟨(R u76 Z478 76),Z5735,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u96 Z1633 96),(R Z6550 u104 104),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R Z2767 u85 85),(R Z4284 u109 109)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R (R Z5846 u63 63) u127 127),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1879,Z6901,Z1879,Z1879⟩,(R u57 Z3021 57),Z4964⟩,⟨⟨Z1077,Z6116,Z1077,Z1077⟩,⟨Z2194,(R (R Z7197 u80 80) u104 104),Z2194,Z2194⟩,Z3509,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5417 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1375,Z6386,Z1375,Z1375⟩,⟨(R u121 Z2538 121),(R Z7568 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3833⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1698 65),Z6632,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2848 u23 23) u39 39),Z4416⟩,⟨⟨Z875,(R (R Z5870 u63 63) u127 127),Z875,Z875⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6936 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z3120 u128 128),Z5036⟩,⟨⟨(R Z1126 u85 85),Z6184,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z2237,(R Z7278 u104 104),Z2237,Z2237⟩,Z3568,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5301,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1231 u84 84),Z6240,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2281 76),Z7322,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3647⟩,⟨⟨(R u71 Z322 71),(R (R Z5507 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u76 Z1436 76),Z6438,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2632,(R Z7648 u85 85),Z2632,Z2632⟩,Z4064⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5800,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1756,(R Z6752 u85 85),Z1756,Z1756⟩,(R u57 Z2940 57),Z4660⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5998,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),Z7037,(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,Z3322,(R Z5082 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5338,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1302,(R Z6298 u80 80),Z1302,Z1302⟩,⟨Z2401,(R Z7383 u104 104),Z2401,Z2401⟩,Z3718⟩,⟨⟨(R u65 Z422 65),Z5577,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6510,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R u116 (R u100 Z2695 100) 116),(R Z4176 u84 84)⟩,⟨⟨(R Z700 u80 80),(R Z5828 u109 109),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1817,Z6888,Z1817,Z1817⟩,(R u121 Z2959 121),(R (R Z4728 u63 63) u127 127)⟩,⟨⟨Z978,(R Z6056 u85 85),Z978,Z978⟩,⟨(R (R Z2157 u46 46) u58 58),Z7087,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3413,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1347,(R Z6340 u80 80),Z1347,Z1347⟩,⟨(R u64 Z2473 64),Z7497,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3784⟩,⟨⟨(R u76 Z482 76),(R (R Z5742 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6572,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,(R u126 Z2800 126),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨Z811,(R (R Z5851 u63 63) u127 127),Z811,Z811⟩,⟨Z1900,(R Z6912 u104 104),Z1900,Z1900⟩,(R u57 Z3034 57),Z5005⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6136,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2212,(R Z7203 u85 85),Z2212,Z2212⟩,Z3521,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5466,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1390,(R Z6404 u85 85),Z1390,Z1390⟩,⟨(R u121 Z2547 121),Z7589,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3840⟩,⟨⟨(R u76 Z582 76),Z5772,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1712,Z6642,Z1712,Z1712⟩,Z2854,Z4548⟩,⟨⟨Z895,Z5958,Z895,Z895⟩,⟨Z1960,(R (R Z6941 u80 80) u104 104),Z1960,Z1960⟩,(R u126 Z3198 126),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u71 Z1163 71),Z6194,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,Z7287,Z2242,Z2242⟩,Z3574,(R (R Z5234 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5311 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1244 57),Z6256,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2287 76),(R Z7333 u85 85),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3665⟩,⟨⟨(R u71 Z332 71),(R (R Z5541 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6452 u85 85),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2637 u52 52),Z7738,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4096⟩,⟨⟨Z653,Z5809,Z653,Z653⟩,⟨Z1765,Z6796,Z1765,Z1765⟩,(R u57 Z2947 57),Z4680⟩,⟨⟨Z958,(R Z6010 u104 104),Z958,Z958⟩,⟨(R u57 Z2089 57),Z7058,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341,(R (R (R Z5087 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5371,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6308 u80 80),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z7401 u80 80),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3737⟩,⟨⟨Z440,(R (R Z5585 u63 63) u127 127),Z440,Z440⟩,⟨(R u126 Z1545 126),Z6518,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u116 (R u100 Z2706 100) 116),Z4196⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u100 Z1853 100),Z6892,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z2963 121),(R Z4914 u84 84)⟩,⟨⟨Z987,(R Z6082 u104 104),Z987,Z987⟩,⟨Z2171,Z7162,Z2171,Z2171⟩,Z3458,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5402 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1359,(R Z6354 u85 85),Z1359,Z1359⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z7512,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3805⟩,⟨⟨Z493,(R (R Z5751 u63 63) u127 127),Z493,Z493⟩,⟨Z1659,Z6588,Z1659,Z1659⟩,(R u126 Z2809 126),Z4344⟩,⟨⟨(R u65 Z840 65),(R (R Z5859 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1921 u109 109),(R Z6920 u85 85),(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u121 Z3058 121),Z5014⟩,⟨⟨Z1114,(R Z6150 u104 104),Z1114,Z1114⟩,⟨Z2223,(R Z7235 u85 85),Z2223,Z2223⟩,Z3534,(R (R (R Z5191 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z288,Z5475,Z288,Z288⟩,⟨Z1396,Z6412,Z1396,Z1396⟩,⟨Z2556,Z7593,Z2556,Z2556⟩,Z3859⟩,⟨⟨(R u76 Z592 76),(R (R Z5782 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1735 u36 36),(R Z6656 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2872 u127 127),Z4564⟩,⟨⟨Z908,(R Z5970 u80 80),Z908,Z908⟩,⟨(R Z1973 u104 104),Z6949,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z3206 126),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u71 Z1175 71),Z6204,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,(R (R Z7295 u80 80) u85 85),Z2254,Z2254⟩,Z3589,(R (R Z5276 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1270 121),Z6268,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7338 u85 85) u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3691⟩,⟨⟨(R u71 Z366 71),Z5552,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1496,(R (R Z6476 u85 85) u104 104),Z1496,Z1496⟩,(R u116 Z2644 116),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5815 u63 63) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6818 u85 85),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u121 Z2951 121),Z4704⟩,⟨⟨(R Z967 u84 84),Z6028,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),(R Z7069 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5379,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1328,(R Z6318 u80 80),Z1328,Z1328⟩,⟨Z2454,(R Z7462 u80 80),Z2454,Z2454⟩,Z3756⟩,⟨⟨(R u76 Z469 76),Z5723,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u96 Z1580 96),Z6536,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2732,Z4248⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5841,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6896 u104 104),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u126 (R u121 Z2997 121) 126),Z4945⟩,⟨⟨Z1032,Z6108,Z1032,Z1032⟩,⟨Z2186,(R Z7183 u104 104),Z2186,Z2186⟩,Z3498,(R Z5163 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),(R (R Z5411 u63 63) u127 127),(R (R (R Z164 u3 3) u8 8) u36 36),(R (R (R Z164 u3 3) u8 8) u36 36)⟩,⟨Z1365,Z6366,Z1365,Z1365⟩,⟨(R u57 Z2509 57),Z7527,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨(R u76 Z529 76),Z5758,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1689 65),(R Z6610 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2816 126),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z5863,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z6928,Z1925,Z1925⟩,(R u64 Z3077 64),Z5022⟩,⟨⟨Z1121,(R Z6174 u80 80),Z1121,Z1121⟩,⟨Z2232,(R Z7267 u104 104),Z2232,Z2232⟩,Z3551,Z5201⟩⟩,⟨⟨⟨Z293,Z5491,Z293,Z293⟩,⟨(R (R Z1417 u12 12) u32 32),Z6422,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7601,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3866⟩,⟨⟨(R u76 Z596 76),(R (R Z5787 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1743,(R Z6678 u104 104),Z1743,Z1743⟩,(R Z2876 u127 127),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R Z912 u84 84),Z5978,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u71 Z2016 71),Z6965,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u126 Z3210 126) u128 128),(R Z5066 u84 84)⟩,⟨⟨(R (R Z1205 u8 8) u23 23),(R Z6216 u104 104),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z2271,(R Z7303 u80 80),Z2271,Z2271⟩,Z3620,(R Z5290 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5297 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z1222 96),Z6232,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u76 Z2278 76),Z7310,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3642⟩,⟨⟨Z298,Z5501,Z298,Z298⟩,⟨(R u76 Z1430 76),(R Z6432 u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2611,(R Z7644 u85 85),Z2611,Z2611⟩,(R Z4052 u84 84)⟩,⟨⟨Z609,Z5796,Z609,Z609⟩,⟨(R u100 Z1753 100),Z6734,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u116 Z2917 116),(R Z4644 u109 109)⟩,⟨⟨Z917,Z5992,Z917,Z917⟩,⟨(R u71 Z2023 71),Z6998,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3317,(R Z5078 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5325,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1279 121),Z6284,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2393 126),(R Z7372 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3712⟩,⟨⟨(R u65 Z415 65),(R (R Z5571 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1533 126),Z6502,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2658,(R Z4164 u84 84)⟩,⟨⟨Z687,(R (R (R Z5822 u63 63) u109 109) u127 127),Z687,Z687⟩,⟨(R u100 Z1797 100),Z6885,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z2956 121),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨Z973,(R Z6042 u80 80),Z973,Z973⟩,⟨Z2138,Z7082,Z2138,Z2138⟩,Z3375,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5388,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1340,(R (R Z6332 u80 80) u104 104),Z1340,Z1340⟩,⟨Z2463,Z7490,Z2463,Z2463⟩,Z3780⟩,⟨⟨(R u76 Z479 76),Z5736,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u96 Z1637 96),Z6554,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R Z2769 u85 85),Z4288⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5847,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6909,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u57 Z3022 57),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z1079,Z6118,Z1079,Z1079⟩,⟨Z2196,(R Z7198 u80 80),Z2196,Z2196⟩,Z3512,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5425,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1376,Z6390,Z1376,Z1376⟩,⟨(R u121 Z2541 121),(R Z7577 u85 85),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3835⟩,⟨⟨(R u76 Z576 76),Z5768,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1703 65),(R Z6634 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2850 u23 23) u39 39) u63 63),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z877,(R (R Z5871 u63 63) u127 127),Z877,Z877⟩,⟨Z1955,(R Z6937 u80 80),Z1955,Z1955⟩,(R u126 (R u121 Z3155 121) 126),Z5037⟩,⟨⟨(R Z1127 u85 85),(R Z6188 u85 85),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2238,Z7279,Z2238,Z2238⟩,Z3569,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5302 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,Z6244,Z1235,Z1235⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7325,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3649⟩,⟨⟨(R u71 Z325 71),(R (R Z5508 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6440,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2633,(R Z7651 u85 85),Z2633,Z2633⟩,Z4080⟩,⟨⟨(R Z650 u109 109),(R (R Z5801 u63 63) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1757,(R (R Z6781 u80 80) u85 85),Z1757,Z1757⟩,(R u57 Z2941 57),Z4664⟩,⟨⟨(R Z941 u3 3),Z6002,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),Z7054,(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,Z3326,(R Z5084 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5339 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6300 u80 80),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2402,(R Z7388 u104 104),Z2402,Z2402⟩,Z3725⟩,⟨⟨(R u65 Z424 65),Z5578,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6512,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u116 (R u100 Z2698 100) 116),(R Z4180 u84 84)⟩,⟨⟨(R Z701 u80 80),(R Z5829 u109 109),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6889 u85 85),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u121 Z2960 121),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z981,Z6058,Z981,Z981⟩,⟨(R (R Z2159 u46 46) u58 58),Z7096,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3415,(R Z5148 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5397,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1349,(R Z6348 u80 80),Z1349,Z1349⟩,⟨(R u64 Z2474 64),(R Z7501 u85 85),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3786⟩,⟨⟨Z485,(R (R Z5746 u63 63) u127 127),Z485,Z485⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z6576,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,(R u126 Z2803 126),Z4328⟩,⟨⟨(R u1 Z814 1),(R (R Z5852 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z6914,Z1903,Z1903⟩,(R u121 Z3046 121),Z5007⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6138,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2217,Z7217,Z2217,Z2217⟩,Z3528,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5471,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1391,Z6406,Z1391,Z1391⟩,⟨(R u121 Z2548 121),Z7590,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3841⟩,⟨⟨(R u76 Z586 76),(R (R Z5773 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1729,Z6644,Z1729,Z1729⟩,Z2855,(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z897,Z5962,Z897,Z897⟩,⟨Z1968,(R Z6942 u80 80),Z1968,Z1968⟩,(R u126 Z3199 126),Z5045⟩,⟨⟨(R u71 Z1165 71),Z6196,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,Z7291,Z2243,Z2243⟩,Z3575,(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5312 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1248 57),Z6260,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z7334 u85 85),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3675⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5548,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6456 u85 85),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2640 116),Z7756,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4108⟩,⟨⟨Z654,(R (R Z5810 u63 63) u127 127),Z654,Z654⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z6797,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4688⟩,⟨⟨Z961,Z6014,Z961,Z961⟩,⟨(R u57 Z2093 57),Z7059,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3351,(R Z5091 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5372 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6310 u80 80),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z7408 u80 80),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3738⟩,⟨⟨Z459,(R (R Z5586 u63 63) u127 127),Z459,Z459⟩,⟨(R u126 Z1546 126),Z6522,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 (R u100 Z2709 100) 116),Z4216⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6893,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u121 Z2964 121),(R Z4919 u84 84)⟩,⟨⟨(R Z992 u52 52),Z6098,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2180,(R Z7173 u80 80),Z2180,Z2180⟩,Z3471,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z141,Z5405,Z141,Z141⟩,⟨Z1362,Z6358,Z1362,Z1362⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7513,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3806⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5752 u63 63) u127 127),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u1 Z1663 1),Z6592,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2812 126),Z4356⟩,⟨⟨(R u65 Z845 65),Z5860,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u109 109),Z6921,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u121 Z3059 121),Z5015⟩,⟨⟨Z1115,Z6154,Z1115,Z1115⟩,⟨Z2224,Z7245,Z2224,Z2224⟩,Z3545,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z289,Z5476,Z289,Z289⟩,⟨Z1398,Z6416,Z1398,Z1398⟩,⟨Z2560,Z7594,Z2560,Z2560⟩,Z3861⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5784,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u100 Z1739 100),Z6658,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2873 u127 127),Z4584⟩,⟨⟨Z909,(R Z5972 u80 80),Z909,Z909⟩,⟨(R Z1974 u104 104),Z6950,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z3207 126),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z1182,Z6206,Z1182,Z1182⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7296 u80 80),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3593,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5320,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1271 121),Z6272,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2386 126),Z7353,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3694⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5557,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1497 u85 85),(R Z6478 u85 85),(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u116 Z2645 116),(R Z4128 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5816 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1792 100),(R Z6820 u85 85),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2952 121),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R Z968 u84 84),Z6030,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2119 121),(R (R Z7070 u80 80) u85 85),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357,(R Z5099 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5380,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1331,(R Z6322 u80 80),Z1331,Z1331⟩,⟨Z2459,(R (R Z7463 u80 80) u104 104),Z2459,Z2459⟩,Z3763⟩,⟨⟨(R u76 Z470 76),(R (R Z5724 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1581 96),Z6538,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2735,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R Z5842 u63 63) u127 127),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6897,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u126 (R u121 Z2998 121) 126),Z4950⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z6110 u80 80),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2187,Z7185,Z2187,Z2187⟩,Z3501,(R (R (R Z5164 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36),Z5413,(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36),(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36)⟩,⟨Z1366,Z6370,Z1366,Z1366⟩,⟨(R u57 Z2512 57),Z7528,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩,⟨⟨Z535,Z5759,Z535,Z535⟩,⟨(R u65 Z1692 65),Z6614,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2818 126),Z4396⟩,⟨⟨(R Z859 u85 85),(R (R Z5865 u63 63) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1928,(R Z6932 u80 80),Z1928,Z1928⟩,(R u64 Z3090 64),Z5027⟩,⟨⟨(R Z1123 u85 85),(R Z6176 u80 80),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z2233,Z7268,Z2233,Z2233⟩,Z3563,Z5205⟩⟩,⟨⟨⟨Z294,Z5492,Z294,Z294⟩,⟨(R u96 Z1421 96),Z6424,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7602,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5788 u63 63) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1746,Z6690,Z1746,Z1746⟩,(R Z2877 u127 127),(R Z4624 u109 109)⟩,⟨⟨(R Z913 u84 84),(R Z5984 u85 85),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2018 71),Z6968,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 (R u62 Z3275 62) 64),(R Z5070 u84 84)⟩,⟨⟨(R (R (R Z1206 u8 8) u23 23) u32 32),Z6218,(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R (R Z1206 u8 8) u23 23) u32 32)⟩,⟨(R u76 Z2272 76),(R Z7304 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3632,(R (R (R Z5291 u63 63) u109 109) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23709 ok23709)
